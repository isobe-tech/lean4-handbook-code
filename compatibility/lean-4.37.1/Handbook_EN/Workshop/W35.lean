module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W35

-- BOOK: begin w35-solve
theorem two_roots (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 :=
  sq_eq_one_iff

theorem extra_root :
    (4 : ZMod 15) ^ 2 = 1 ∧
      (4 : ZMod 15) ≠ 1 ∧ (4 : ZMod 15) ≠ -1 := by
  decide

theorem zero_divisors :
    (3 : ZMod 15) * 5 = 0 ∧
      (3 : ZMod 15) ≠ 0 ∧ (5 : ZMod 15) ≠ 0 := by
  decide
-- BOOK: end w35-solve

end Handbook.Workshop.W35
