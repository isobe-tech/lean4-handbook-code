module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W17

-- BOOK: begin w17-solve
open Filter Topology

theorem mirrorLimit (u : ℕ → ℝ) (c L : ℝ)
    (step : ∀ n, u (n + 1) = 2 * c - u n)
    (h : Tendsto u atTop (𝓝 L)) : L = c := by
  have hs : Tendsto (fun n => u (n + 1)) atTop (𝓝 L) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun n => u (n + 1)) atTop
      (𝓝 (2 * c - L)) := by
    simp_rw [step]
    exact tendsto_const_nhds.sub h
  linarith [tendsto_nhds_unique hs hr]
-- BOOK: end w17-solve

end Handbook.Workshop.W17
