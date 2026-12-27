module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W15

-- BOOK: begin w15-solve
open scoped Matrix

def cost (t : ℝ) : ℝ :=
  let r : Fin 2 → ℝ := ![4 - 2 * t, -1 - t]
  r ⬝ᵥ r

theorem nearest (t : ℝ) :
    36 / 5 ≤ cost t ∧ (cost t = 36 / 5 ↔ t = 7 / 5) := by
  have h : cost t = 36 / 5 + 5 * (t - 7 / 5) ^ 2 := by
    simp [cost, dotProduct, Fin.sum_univ_two]
    ring
  rw [h]
  constructor
  · nlinarith [sq_nonneg (t - 7 / 5)]
  · constructor <;> intro ht <;> nlinarith
-- BOOK: end w15-solve

end Handbook.Workshop.W15
