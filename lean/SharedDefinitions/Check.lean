import Lean

namespace SharedDefinitions

open Lean Meta Elab Command

structure Row where
  definitions : List Name
  describedBy : Name
  refutedBy : List Name
  covers : List Name := []

structure Suite where
  theorems : Name
  model : List Name := []
  hasLemmas : Bool := false
  buildsOn : List Row := []
  usedByOthers : List Name := []

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)

def ours (env : Environment) (n : Name) : Bool :=
  (moduleOf env n).all (fun m => m != `SharedDefinitions.Check && ![`Init, `Std, `Lean].contains m.getRoot)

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

def propertyIn (env : Environment) (type : Expr) : Option Name := do
  let property ← type.getAppFn.constName?
  guard (ours env property && 0 < type.getAppNumArgs)
  return property

structure Statement where
  name : Name
  property : Name
  args : Array Expr

partial def conclusionOf (e : Expr) : Expr :=
  match e with
  | .forallE _ _ body _ => if body.hasLooseBVars then e else conclusionOf body
  | _ => e

def claimOf (info : ConstantInfo) : Option Expr :=
  match info with
  | .thmInfo t => some (conclusionOf t.type)
  | .defnInfo d => if d.type.isProp then some d.value else none
  | _ => none

def statementsIn (suite : Suite) : MetaM (List Statement) := do
  let env ← getEnv
  let some i := env.getModuleIdx? suite.theorems | throwError "{suite.theorems} is not imported"
  let found ← env.header.moduleData[i.toNat]!.constants.toList.filterMapM fun info => do
    let some claim := claimOf info | return none
    unless (← isWritten info.name) do return none
    match propertyIn env claim with
    | some property => return some ⟨info.name, property, claim.getAppArgs⟩
    | none =>
      unless suite.hasLemmas do throwError "{info.name} is not a property of the model"
      return none
  if found.isEmpty then throwError "{suite.theorems} has no statements"
  return found

def Statement.helpers (env : Environment) (s : Statement) : Array Name :=
  (Array.range s.args.size).flatMap fun i =>
    let others := (s.args.eraseIdx! i).flatMap Expr.getUsedConstants
    s.args[i]!.getUsedConstants.filter (reachAll env [] others).contains

structure Shared where
  said : Array Name
  modelled : Array Name
  listed : List Name
  conditionInside : List Name

def sharedBy (suite : Suite) : MetaM Shared := do
  let env ← getEnv
  let statements := (← statementsIn suite).toArray
  let said := statements.map (·.property) ++ statements.flatMap (·.helpers env)
  let modelled := suite.model.toArray ++
    statements.flatMap (fun s => s.args.flatMap Expr.getUsedConstants)
  let inModel := reachAll env [] modelled
  let both := (reachAll env suite.model said).toList.filter inModel.contains
  let mut found : Shared := ⟨said, modelled, [], []⟩
  for n in both.mergeSort (fun a b => a.toString ≤ b.toString) do
    match ← kindOf n with
    | .listed => found := { found with listed := found.listed ++ [n] }
    | .conditionInside => found := { found with conditionInside := found.conditionInside ++ [n] }
    | .ignored => pure ()
  return found

def takesSettings (n : Name) : MetaM Bool := do
  forallTelescopeReducing (← getConstInfo n).type fun args _ =>
    args.anyM (fun a => return (← inferType a).getAppFn.constName?.any (·.getString! == "Config"))

def modelProblems (suite : Suite) (both : Shared) : MetaM (Array MessageData) := do
  let env ← getEnv
  let mut found := #[]
  if suite.model.isEmpty then
    for s in ← statementsIn suite do
      for arg in s.args do
        unless (← whnf (← inferType arg)).isForall do
          found := found.push m!"{s.name} is about {arg}, which is not a function, so the check needs the names of the model's functions"
  let inModel := reachAll env [] both.modelled
  let missing ← (reachAll env suite.model both.said).toList.filterM fun n => do
    if inModel.contains n || both.said.contains n then return false
    if suite.model.any (reachAll env [] #[n]).contains then return false
    return (← isWritten n) && (← takesSettings n)
  for n in missing do
    unless missing.any (fun m => m != n && (reachAll env [] #[m]).contains n) do
      found := found.push m!"the statements use {n}, which takes settings, so it belongs in the list of the model's functions"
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

def descriptionProblems (known described : List Name) (row : Row) : MetaM (Array MessageData) := do
  let env ← getEnv
  match ← provedType row.describedBy with
  | .error problem => return #[problem]
  | .ok type =>
    let some property := propertyIn env type |
      return #[m!"{row.describedBy} must say `Property definition`, without conditions"]
    let args := type.getAppArgs
    let mut found := #[]
    for n in row.definitions do
      match (args.filter (fun a => subject a == some n)).size with
      | 0 => found := found.push m!"{row.describedBy} does not describe {n}"
      | 1 => pure ()
      | _ => found := found.push m!"{row.describedBy} describes {n} with itself"
    let (own, others) := args.partition (fun a => (subject a).any row.definitions.contains)
    let given := own.flatMap (fun a => a.eta.getLambdaBody.getAppArgs)
    if row.definitions.any (reachAll env described (given.flatMap Expr.getUsedConstants)).contains then
      found := found.push m!"{row.describedBy} describes {row.definitions} with itself"
    let uses := reachAll env described ((others.flatMap Expr.getUsedConstants).push property)
    for n in known do
      if uses.contains n then
        found := found.push <|
          if row.definitions.contains n then m!"{row.describedBy} describes {n} with itself"
          else m!"{row.describedBy} describes {row.definitions} with {n}, which no earlier entry describes"
    return found ++ (← refutationProblems row property args)

def problems (suite : Suite) (rows : List Row) : MetaM (Array MessageData) := do
  let env ← getEnv
  let both ← sharedBy suite
  let mut found ← modelProblems suite both
  let mut described : List Name := []
  let mut covered : List Name := []
  let entries := (suite.buildsOn ++ rows).flatMap (fun row => row.definitions ++ row.covers)
  let known := (both.listed ++ entries).eraseDups
  for n in both.conditionInside do
    found := found.push m!"{n} is shared by the statements and the model, but is a type with a condition inside, which no entry can describe"
  for (row, isOwn) in suite.buildsOn.map (·, false) ++ rows.map (·, true) do
    let inside := reachAll env [] row.definitions.toArray
    let elsewhere := reachAll env row.definitions (both.said ++ both.modelled)
    for n in row.definitions ++ row.covers do
      if (env.find? n).isNone then found := found.push m!"{n} has an entry but does not exist"
      else if isOwn && !both.listed.contains n && !suite.usedByOthers.contains n then
        found := found.push m!"{n} has an entry but is not shared by the statements and the model"
      if described.contains n || covered.contains n then
        found := found.push m!"{n} has two entries"
    for n in row.covers do
      if !inside.contains n then
        found := found.push m!"{n} is not used by {row.definitions}, so {row.describedBy} cannot cover it"
      else if elsewhere.contains n then
        found := found.push m!"{n} is also used without {row.definitions}, so {row.describedBy} cannot cover it"
    found := found ++ (← descriptionProblems known described row)
    described := described ++ row.definitions
    covered := covered ++ row.covers
  for n in both.listed do
    unless described.contains n || covered.contains n do
      found := found.push <|
        if isPrivateName n then
          m!"{privateToUserName n} is shared by the statements and the model, but is private, so it cannot have an entry"
        else m!"{n} is shared by the statements and the model, but has no entry"
  return found

def check (suite : Suite) (rows : List Row) : CommandElabM Unit := do
  for problem in ← liftTermElabM (problems suite rows) do logError problem

def refuses (suite : Suite) (rows : List Row) (problem : String) : CommandElabM Unit :=
  liftTermElabM do
    let found ← (← problems suite rows).mapM (fun message => message.toString)
    unless found.contains problem do
      throwError "the check accepts a table that it must refuse: {problem}"

end SharedDefinitions
