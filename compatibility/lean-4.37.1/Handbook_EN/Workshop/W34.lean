module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W34

-- BOOK: begin w34-solve
theorem equal_diagonals {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    ‖u + v‖ = ‖u - v‖ ↔ inner ℝ u v = 0 := by
  have hadd := norm_add_sq_real u v
  have hsub := norm_sub_sq_real u v
  constructor
  · intro h
    rw [h] at hadd
    linarith
  · intro h
    have hsq : ‖u + v‖ ^ 2 = ‖u - v‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
-- BOOK: end w34-solve

end Handbook.Workshop.W34
