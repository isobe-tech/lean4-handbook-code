module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W36

-- BOOK: begin w36-solve
open scoped ContDiff Manifold

noncomputable def switch (x : ℝ) := (1 - x) / (1 + x)

theorem transition (x : ℝ) (hx : 1 + x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ switch x ∧
      switch (switch x) = x := by
  constructor
  · rw [contMDiffAt_iff_contDiffAt]
    exact (contDiffAt_const.sub contDiffAt_id).div
      (contDiffAt_const.add contDiffAt_id) hx
  · have h : 1 + switch x ≠ 0 := by
      intro he
      unfold switch at he
      field_simp at he
      linarith
    unfold switch at h ⊢
    field_simp
    ring
-- BOOK: end w36-solve

end Handbook.Workshop.W36
