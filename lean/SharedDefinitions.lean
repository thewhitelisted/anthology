import Lean

namespace SharedDefinitions

open Lean Meta Elab Command

structure Row where
  definitions : List Name
  describedBy : Name
  refutedBy : List Name
  covers : List Name := []

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)

def ours (env : Environment) (n : Name) : Bool :=
  (moduleOf env n).all (fun m => m != `SharedDefinitions && ![`Init, `Std, `Lean].contains m.getRoot)

partial def reach (env : Environment) (seen : NameSet) (n : Name) : NameSet :=
  if seen.contains n || !ours env n then seen
  else
    match env.find? n with
    | none | some (.thmInfo _) => seen
    | some info =>
      let value := (info.value? (allowOpaque := true)).map Expr.getUsedConstants
      let parts := match info with
        | .inductInfo i => i.ctors.toArray
        | _ => #[]
      (info.type.getUsedConstants ++ value.getD #[] ++ parts).foldl (reach env) (seen.insert n)

def reachAll (env : Environment) (stop : List Name) (names : Array Name) : NameSet :=
  let from_ := stop.foldl NameSet.insert {}
  (names.foldl (reach env) from_).filter (fun n => !stop.contains n)

def isWritten (n : Name) : MetaM Bool := do
  let env ← getEnv
  if env.isProjectionFn n || isAuxRecursor env n || isNoConfusion env n then return false
  return (← findDeclarationRanges? n).isSome

def isPlainType (value : Expr) : MetaM Bool :=
  lambdaTelescope value fun _ body => do
    let plain ← IO.mkRef true
    Meta.forEachExpr body fun e => do
      if let .app _ arg := e then
        unless (← isType arg) && !(← isProp arg) do plain.set false
    plain.get

def hasConditionInside (info : InductiveVal) : MetaM Bool := do
  if 0 < info.numIndices then return true
  info.ctors.anyM fun c => do
    forallTelescope (← getConstInfo c).type fun parts _ =>
      (parts.extract info.numParams parts.size).anyM (fun x => do isProp (← inferType x))

inductive Kind where
  | ignored
  | listed
  | conditionInside

def kindOf (n : Name) : MetaM Kind := do
  unless ← isWritten n do return .ignored
  let info ← getConstInfo n
  forallTelescopeReducing info.type fun _ result => do
    if result.isAppOf ``Decidable then return .ignored
    let isType := result.isSort && !result.isProp
    match info with
    | .defnInfo d =>
      if !isType then return .listed
      return if ← isPlainType d.value then .ignored else .conditionInside
    | .inductInfo i =>
      if !isType then return .listed
      return if ← hasConditionInside i then .conditionInside else .ignored
    | .opaqueInfo _ | .axiomInfo _ => return .listed
    | _ => return .ignored

def statementsIn (module : Name) : MetaM (List (Name × Expr)) := do
  let env ← getEnv
  let some i := env.getModuleIdx? module | throwError "{module} is not imported"
  env.header.moduleData[i.toNat]!.constants.toList.filterMapM fun info => do
    if info.isTheorem && (← isWritten info.name) then return some (info.name, info.type)
    return none

structure Shared where
  listed : List Name
  conditionInside : List Name

def shared (module : Name) (model : List Name := []) : MetaM Shared := do
  let env ← getEnv
  let statements ← statementsIn module
  if statements.isEmpty then throwError "{module} has no theorems"
  let mut said := #[]
  let mut modelled := model.toArray
  for (n, type) in statements do
    let some head := type.getAppFn.constName? | throwError "{n} is not a property of the model"
    unless ours env head && 0 < type.getAppNumArgs do throwError "{n} is not a property of the model"
    said := said.push head
    modelled := modelled ++ type.getAppArgs.flatMap Expr.getUsedConstants
  let inModel := reachAll env [] modelled
  let both := (reachAll env model said).toList.filter inModel.contains
  let mut found : Shared := ⟨[], []⟩
  for n in both.mergeSort (fun a b => a.toString ≤ b.toString) do
    match ← kindOf n with
    | .listed => found := { found with listed := found.listed ++ [n] }
    | .conditionInside => found := { found with conditionInside := found.conditionInside ++ [n] }
    | .ignored => pure ()
  return found

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def subject (arg : Expr) : Option Name := arg.eta.getLambdaBody.getAppFn.constName?

def provedType (n : Name) : MetaM (Except MessageData Expr) := do
  match (← getEnv).find? n with
  | some (.thmInfo t) =>
    let extra := (← collectAxioms n).filter (fun a => !allowedAxioms.contains a)
    return if extra.isEmpty then .ok t.type else .error m!"{n} is not proved: it uses {extra}"
  | some _ => return .error m!"{n} is not a theorem"
  | none => return .error m!"{n} does not exist"

def propertyIn (env : Environment) (type : Expr) : Option Name := do
  let property ← type.getAppFn.constName?
  guard (ours env property && 0 < type.getAppNumArgs)
  return property

def refutationProblems (row : Row) (property : Name) (args : Array Expr) :
    MetaM (Array MessageData) := do
  let mut found := #[]
  let mut refuted : List Name := []
  for wrong in row.refutedBy do
    match ← provedType wrong with
    | .error problem => found := found.push problem
    | .ok type =>
      let claim := type.not?.getD type
      if type.not?.isNone || claim.getAppFn.constName? != some property then
        found := found.push m!"{wrong} must say `¬ {property} wrongVersion`, without conditions"
      else
        let changed := (args.zip claim.getAppArgs).toList.filter (fun (a, b) => a != b)
        match row.definitions.filter (fun n => changed.all (fun (a, _) => subject a == some n)) with
        | [] => found := found.push m!"{wrong} must change only one of {row.definitions}"
        | ns => refuted := refuted ++ ns
  for n in row.definitions do
    unless refuted.contains n do
      found := found.push m!"no theorem shows that {property} is false for a wrong version of {n}"
  return found

def descriptionProblems (listed described : List Name) (row : Row) : MetaM (Array MessageData) := do
  let env ← getEnv
  match ← provedType row.describedBy with
  | .error problem => return #[problem]
  | .ok type =>
    let some property := propertyIn env type |
      return #[m!"{row.describedBy} must say `Property definition`, without conditions"]
    let args := type.getAppArgs
    let mut found := #[]
    for n in row.definitions do
      unless args.any (fun a => subject a == some n) do
        found := found.push m!"{row.describedBy} does not describe {n}"
    let others := args.filter (fun a => !(subject a).any row.definitions.contains)
    let uses := reachAll env described ((others.flatMap Expr.getUsedConstants).push property)
    for n in listed do
      if uses.contains n then
        found := found.push <|
          if row.definitions.contains n then m!"{row.describedBy} describes {n} with itself"
          else m!"{row.describedBy} describes {row.definitions} with {n}, which no earlier entry describes"
    return found ++ (← refutationProblems row property args)

def problems (module : Name) (rows : List Row) (model : List Name := []) :
    MetaM (Array MessageData) := do
  let env ← getEnv
  let both ← shared module model
  let mut found := #[]
  let mut described : List Name := []
  let mut covered : List Name := []
  if model.isEmpty then
    for (n, type) in ← statementsIn module do
      for arg in type.getAppArgs do
        unless (← whnf (← inferType arg)).isForall do
          found := found.push m!"{n} is about {arg}, which is not a function, so the check needs the names of the model's functions"
  for n in both.conditionInside do
    found := found.push m!"{n} is shared by the statements and the model, but is a type with a condition inside, which no entry can describe"
  for row in rows do
    let inside := reachAll env [] row.definitions.toArray
    for n in row.definitions ++ row.covers do
      if (env.find? n).isNone then found := found.push m!"{n} has an entry but does not exist"
      else if !both.listed.contains n then
        found := found.push m!"{n} has an entry but is not shared by the statements and the model"
      if described.contains n || covered.contains n then
        found := found.push m!"{n} has two entries"
    for n in row.covers do
      unless inside.contains n do
        found := found.push m!"{n} is not used by {row.definitions}, so {row.describedBy} cannot cover it"
    found := found ++ (← descriptionProblems both.listed described row)
    described := described ++ row.definitions
    covered := covered ++ row.covers
  for n in both.listed do
    unless described.contains n || covered.contains n do
      found := found.push <|
        if isPrivateName n then
          m!"{privateToUserName n} is shared by the statements and the model, but is private, so it cannot have an entry"
        else m!"{n} is shared by the statements and the model, but has no entry"
  return found

def check (module : Name) (rows : List Row) (model : List Name := []) : CommandElabM Unit := do
  for problem in ← liftTermElabM (problems module rows model) do logError problem

def refuses (module : Name) (rows : List Row) (problem : String) (model : List Name := []) :
    CommandElabM Unit :=
  liftTermElabM do
    let found ← (← problems module rows model).mapM (fun message => message.toString)
    unless found.contains problem do
      throwError "the check accepts a table that it must refuse: {problem}"

end SharedDefinitions
