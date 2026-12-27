module
/- English edition source: Handbook/C42_Meta/S03_Elab.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C42

open Lean Elab Tactic Meta

-- BOOK: begin elab-hello
-- Build a tactic with elab; this one only displays the goal
elab "show_goal" : tactic => withMainContext do
  let g ← getMainGoal
  logInfo m!"Current goal: {← g.getType}"

set_option linter.unusedTactic false in
example (a b : ℕ) (h : a = b) : a + 0 = b := by
  show_goal
  exact h
-- BOOK: end elab-hello

-- BOOK: begin elab-assumption
-- A tactic of one's own that tries the hypotheses and closes the goal
elab "my_assumption" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← g.getType
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      if ← isDefEq decl.type target then
        closeMainGoal `my_assumption decl.toExpr
        return
  throwError "my_assumption found no proof of {target}"

example (a b : ℕ) (h : a = b) : a + 0 = b := by
  my_assumption
-- BOOK: end elab-assumption

-- BOOK: begin attribute
-- Registering a lemma in the simp set with an attribute (Chapter 41)
@[local simp] theorem my_triple (n : ℕ) : 3 * n = n + n + n := by ring

example (n : ℕ) : 3 * n = n + n + n := by simp
-- BOOK: end attribute

-- BOOK: begin debug
-- set_option changes the behavior of the elaborator and the printer
set_option pp.numericTypes true in
#check (2 : ℤ) + 3

-- tracing what simp did
set_option trace.Meta.Tactic.simp true in
example (a : ℕ) : a + 0 = a := by simp
-- BOOK: end debug

-- BOOK: begin assumption-negative
example (a b : ℕ) (h : a = b) : 0 + a = b := by
  fail_if_success my_assumption
  rw [Nat.zero_add]
  my_assumption
-- BOOK: end assumption-negative

-- BOOK: begin three-simp-rules
example (x : ℝ) (hx : 0 ≤ x) : |x| + 1 = x + 1 := by
  simp only [abs_of_nonneg, hx]

example (x : ℝ) : (|x| = x) ↔ 0 ≤ x := by
  simp only [abs_eq_self]

example (a b : ℕ) : a + b = b + a := by
  simp only [Nat.add_comm]
-- BOOK: end three-simp-rules

end Handbook.C42
