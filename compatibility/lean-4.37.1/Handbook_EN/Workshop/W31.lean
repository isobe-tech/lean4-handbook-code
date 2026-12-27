module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W31

-- BOOK: begin w31-solve
theorem conjugatePair {K L : Type*} [Field K] [Field L]
    [Algebra K L] (σ : L ≃ₐ[K] L)
    (h : ∀ z, σ (σ z) = z) (x y : L) :
    σ (x + σ x) = x + σ x ∧
    σ (x * σ x) = x * σ x ∧
    (y ^ 2 - (x + σ x) * y + x * σ x = 0 ↔
      y = x ∨ y = σ x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, h, add_comm]
  · rw [map_mul, h, mul_comm]
  · have split : y ^ 2 - (x + σ x) * y + x * σ x =
        (y - x) * (y - σ x) := by ring
    rw [split, mul_eq_zero, sub_eq_zero, sub_eq_zero]
-- BOOK: end w31-solve

end Handbook.Workshop.W31
