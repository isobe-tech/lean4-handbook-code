module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W10

-- BOOK: begin w10-solve
theorem signal (x : ℝ) :
    |3 * Real.sin x + 4 * Real.cos x| ≤ 5 := by
  have balance :
      (3 * Real.sin x + 4 * Real.cos x) ^ 2 +
      (4 * Real.sin x - 3 * Real.cos x) ^ 2 = 25 := by
    linear_combination 25 * Real.sin_sq_add_cos_sq x
  have h := sq_nonneg (4 * Real.sin x - 3 * Real.cos x)
  rw [abs_le]
  constructor <;> nlinarith
-- BOOK: end w10-solve

end Handbook.Workshop.W10
