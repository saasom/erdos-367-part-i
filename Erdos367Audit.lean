module

public import Lean
import all Erdos367Solution

/-!
# Proof audit

Check all local declarations, including private proofs. The separate sweep
can be run from a full Lean environment to traverse private dependency bodies.
-/

open Lean
namespace Erdos367.Audit

private meta def allowed := #[`propext, `Classical.choice, `Quot.sound]
private meta def endpoints := #[
    ``GeneralK.radical_consecutive_product_lower,
    ``GeneralK.radLB,
    ``Erdos367.powerful_part_product_effective_upper,
    ``Erdos367.erdos_367.parts.i]

private meta def checkLocal : MetaM Unit := do
  let env ← getEnv
  if (env.getModuleIdx? `Erdos367Challenge).isSome then throwError "imported challenge"
  let some idx := env.getModuleIdx? `Erdos367Solution | throwError "missing solution"
  let decls := env.header.moduleData[idx.toNat]!.constants
  let mut proofs : Nat := 0
  for c in decls do
    for ax in ← Lean.collectAxioms c.name do
      unless allowed.contains ax do throwError "{c.name} depends on {ax}"
    if let .thmInfo t := c then
      let .ok ty := Lean.Kernel.check env {} t.value | throwError "kernel rejected {t.name}"
      unless Lean.Kernel.isDefEqGuarded env {} ty t.type do throwError "type mismatch at {t.name}"
      proofs := proofs + 1
  for endpoint in endpoints do
    let axs ← Lean.collectAxioms endpoint
    unless axs == allowed do throwError "unexpected axioms {axs}"
    logInfo m!"{endpoint} axioms={axs}"
  logInfo m!"Checked {decls.size} declarations and {proofs} proofs."

run_meta checkLocal

/-- Independently walk the dependency graph, including recursor rules and constructors. -/
public meta def sweep : MetaM Unit := do
  checkLocal
  let env ← getEnv
  let mut todo := endpoints
  let mut seen : NameHashSet := {}
  let mut found : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError "missing dependency {n}"
    if let .axiomInfo _ := c then found := found.insert n
    todo := todo ++ c.type.getUsedConstants
    if let some v := c.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
    if let .inductInfo i := c then todo := todo ++ i.ctors.toArray
    if let .recInfo r := c then
      todo := todo ++ r.all.toArray
      for rule in r.rules do todo := todo ++ rule.rhs.getUsedConstants
  let axs := found.toArray.qsort Name.lt
  unless axs == allowed do throwError "unexpected primitive set {axs}"
  logInfo m!"Recursive traversal of {seen.size} declarations found {axs}"

end Erdos367.Audit
