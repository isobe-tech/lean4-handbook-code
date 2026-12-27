module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W20

-- BOOK: begin w20-solve
open intervalIntegral

theorem onePeriod (f : ℝ → ℝ) (T x : ℝ)
    (hc : Continuous f) (hp : Function.Periodic f T) :
    (∫ t in x..x + T, f t) = ∫ t in (0 : ℝ)..T, f t := by
  have shift := integral_comp_add_right (a := 0) (b := x) f T
  rw [hp.funext, zero_add] at shift
  have split (c : ℝ) := integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (hc.intervalIntegrable 0 c)
    (hc.intervalIntegrable c (x + T))
  linarith [split T, split x]
-- BOOK: end w20-solve

end Handbook.Workshop.W20
