module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W30

-- BOOK: begin w30-solve
theorem idempotents {R : Type*} [CommRing R]
    [IsDomain R] (e : R) (h : e ^ 2 = e) :
    e = 0 ∨ e = 1 := by
  have hz : e * (e - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_two, h, sub_self]
  exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp

theorem counterexample :
    (∀ e : ZMod 4, e ^ 2 = e → e = 0 ∨ e = 1) ∧
      (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ^ 2 = 0 := by
  decide
-- BOOK: end w30-solve

end Handbook.Workshop.W30
