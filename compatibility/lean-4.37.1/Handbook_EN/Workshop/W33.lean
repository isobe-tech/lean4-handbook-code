module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W33

-- BOOK: begin w33-solve
open MeasureTheory

theorem two_readings (a b c : ℝ) :
    (∫ x, (x - c) ^ 2 ∂(Measure.dirac a + Measure.dirac b)) =
      2 * (c - (a + b) / 2) ^ 2 + (a - b) ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x => (x - c) ^ 2
  have hi (z : ℝ) : Integrable f (Measure.dirac z) :=
    integrable_dirac (by simp)
  rw [integral_add_measure (hi a) (hi b), integral_dirac,
    integral_dirac]
  dsimp [f]
  ring
-- BOOK: end w33-solve

end Handbook.Workshop.W33
