module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W42

-- BOOK: begin w42-solve
open Lean Elab Tactic Meta

elab "reverse_proof " t:term : tactic => withMainContext do
  let h ← elabTerm t none
  let ty ← whnf (← inferType h)
  unless ty.isAppOf ``Eq do
    throwError "expected an equality, found {ty}"
  let e ← mkAppM ``Eq.symm #[h]
  let goal ← getMainTarget
  let got ← inferType e
  unless ← isDefEq got goal do
    throwError "reversal proves {got}, expected {goal}"
  closeMainGoal `reverse_proof e

theorem flipFirst {α : Type*} {a b c d : α}
    (h : a = b) (hcd : c = d) : b = a ∧ c = d := by
  constructor
  · fail_if_success reverse_proof True.intro
    reverse_proof h
  · fail_if_success reverse_proof h
    exact hcd
-- BOOK: end w42-solve

end Handbook.Workshop.W42
