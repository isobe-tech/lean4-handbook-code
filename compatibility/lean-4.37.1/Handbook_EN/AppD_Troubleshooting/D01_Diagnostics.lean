module
public import Mathlib

@[expose] public section

namespace Handbook.AppendixD

/--
error: Type mismatch
  h
has type
  n = 3
but is expected to have type
  ↑n = 3
-/
#guard_msgs in
-- BOOK: begin d-type-mismatch
example (n : ℕ) (h : n = 3) : (n : ℤ) = 3 := h
-- BOOK: end d-type-mismatch

/--
error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  a + b
in the target expression
  b + a = c

a b c : ℤ
h : a + b = c
⊢ b + a = c
-/
#guard_msgs in
-- BOOK: begin d-rewrite
example (a b c : ℤ) (h : a + b = c) : b + a = c := by
  rw [h]
-- BOOK: end d-rewrite

/--
error: failed to synthesize
  Field (ZMod 7)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
-- BOOK: begin d-class
#synth Field (ZMod 7)
-- BOOK: end d-class

/--
error: unsolved goals
case succ
n : ℕ
ih : n + 0 = n
⊢ n + 1 + 0 = n + 1
-/
#guard_msgs in
-- BOOK: begin d-goal
example (n : ℕ) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => skip
-- BOOK: end d-goal

-- BOOK: begin d-fix-type
example (n : ℕ) (h : n = 3) : (n : ℤ) = 3 := by
  exact_mod_cast h
-- BOOK: end d-fix-type

-- BOOK: begin d-fix-rewrite
example (a b c : ℤ) (h : a + b = c) : b + a = c := by
  rw [add_comm b a, h]
-- BOOK: end d-fix-rewrite

-- BOOK: begin d-fix-class
example : Field (ZMod 7) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact inferInstance
-- BOOK: end d-fix-class

-- BOOK: begin d-fix-goal
example (n : ℕ) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp
-- BOOK: end d-fix-goal

-- BOOK: begin d-audit
theorem impossible (x : ℕ) (h : x < x) : 2 + 2 = 5 := by
  exact (lt_irrefl x h).elim

#check impossible
#print axioms impossible
-- BOOK: end d-audit

end Handbook.AppendixD
