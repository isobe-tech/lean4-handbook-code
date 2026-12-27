module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W26

-- BOOK: begin w26-solve
theorem intoDisk (z : ℂ) (hp : z + 1 ≠ 0) :
    ‖(z - 1) / (z + 1)‖ < 1 ↔ 0 < z.re := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hp)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re,
    Complex.add_im, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  constructor <;> intro h <;> linarith
-- BOOK: end w26-solve

theorem pole : ‖((-1 : ℂ) - 1) / (-1 + 1)‖ < 1 := by
  simp

end Handbook.Workshop.W26
