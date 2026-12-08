import Lean

namespace SharedDefinitions

open Lean Meta Elab Command

structure Row where
  definitions : List Name
  describedBy : Name
  covers : List Name := []

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)

def ours (env : Environment) (n : Name) : Bool :=
  (moduleOf env n).all (fun m => ![`Init, `Std, `Lean, `SharedDefinitions].contains m.getRoot)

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

def isWrittenDefinition (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some info := env.find? n | return false
  unless info.isDefinition || info matches .opaqueInfo _ do return false
  if n.isInternalDetail || env.isProjectionFn n || isAuxRecursor env n || isNoConfusion env n then
    return false
  if (← findDeclarationRanges? n).isNone then return false
  forallTelescopeReducing info.type fun _ result =>
    return !(result.isAppOf ``Decidable || (result.isSort && !result.isProp))

def statementsIn (module : Name) : MetaM (List (Name × Expr)) := do
  let env ← getEnv
  env.constants.map₁.toList.filterMapM fun (n, info) => do
    if moduleOf env n == some module && info.isTheorem && !n.isInternalDetail &&
        (← findDeclarationRanges? n).isSome then
      return some (n, info.type)
    return none

def shared (module : Name) : MetaM (List Name) := do
  let env ← getEnv
  let statements ← statementsIn module
  if statements.isEmpty then throwError "{module} has no theorems"
  let mut said := #[]
  let mut modelled := #[]
  for (n, type) in statements do
    let some head := type.getAppFn.constName? | throwError "{n} is not a property of the model"
    unless ours env head && 0 < type.getAppNumArgs do throwError "{n} is not a property of the model"
    said := said.push head
    modelled := modelled ++ type.getAppArgs.flatMap Expr.getUsedConstants
  let model := reachAll env [] modelled
  let both := (reachAll env [] said).toList.filter model.contains
  return (← both.filterM isWrittenDefinition).mergeSort (fun a b => a.toString ≤ b.toString)

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def problems (module : Name) (rows : List Row) : MetaM (Array MessageData) := do
  let env ← getEnv
  let listed ← shared module
  let mut found := #[]
  let mut described : List Name := []
  let mut covered : List Name := []
  for row in rows do
    for n in row.definitions ++ row.covers do
      if (env.find? n).isNone then found := found.push m!"{n} has an entry but does not exist"
      else if !listed.contains n then
        found := found.push m!"{n} has an entry but is not shared by the statements and the model"
      if described.contains n || covered.contains n then
        found := found.push m!"{n} has two entries"
    match env.find? row.describedBy with
    | some (.thmInfo fact) =>
      let extra := (← collectAxioms row.describedBy).filter (fun a => !allowedAxioms.contains a)
      unless extra.isEmpty do
        found := found.push m!"{row.describedBy} is not proved: it uses {extra}"
      let mentioned := fact.type.getUsedConstants
      for n in row.definitions do
        unless mentioned.contains n do
          found := found.push m!"{row.describedBy} does not mention {n}"
      let inside := reachAll env [] row.definitions.toArray
      for n in row.covers do
        unless inside.contains n do
          found := found.push m!"{n} is not used by {row.definitions}, so {row.describedBy} cannot cover it"
      let uses := reachAll env (row.definitions ++ described) mentioned
      for n in listed do
        if uses.contains n then
          found := found.push m!"{row.describedBy} describes {row.definitions} with {n}, which no earlier entry describes"
    | some _ => found := found.push m!"{row.describedBy} is not a theorem"
    | none => found := found.push m!"{row.describedBy} does not exist"
    described := described ++ row.definitions
    covered := covered ++ row.covers
  for n in listed do
    unless described.contains n || covered.contains n do
      found := found.push m!"{n} is shared by the statements and the model, but has no entry"
  return found

def check (module : Name) (rows : List Row) : CommandElabM Unit := do
  for problem in ← liftTermElabM (problems module rows) do logError problem

def refuses (module : Name) (rows : List Row) (problem : String) : CommandElabM Unit :=
  liftTermElabM do
    let found ← (← problems module rows).mapM (fun message => message.toString)
    unless found.contains problem do
      throwError "the check accepts a table that it must refuse: {problem}"

end SharedDefinitions
