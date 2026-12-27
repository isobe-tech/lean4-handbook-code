module
/- Reading landmark proofs. These examples run with Mathlib alone. -/
public import Mathlib

@[expose] public section

namespace Handbook.Frontiers

-- BOOK: begin rh-check
#check RiemannHypothesis
#print RiemannHypothesis
-- BOOK: end rh-check

-- BOOK: begin rh-minus-two
theorem minusTwo : riemannZeta (-2) = 0 := by
  simpa using riemannZeta_neg_two_mul_nat_add_one 0

theorem tooStrong :
    ¬ (∀ s : ℂ, riemannZeta s = 0 → s.re = 1 / 2) := by
  intro h
  have hbad := h (-2) minusTwo
  norm_num at hbad
-- BOOK: end rh-minus-two

-- BOOK: begin rh-conditional
theorem offAxis (rh : RiemannHypothesis) (s : ℂ)
    (hz : riemannZeta s = 0) (hi : s.im ≠ 0) :
    s.re = 1 / 2 := by
  apply rh s hz
  · rintro ⟨n, rfl⟩
    simp at hi
  · rintro rfl
    simp at hi

#check offAxis
#print axioms offAxis
-- BOOK: end rh-conditional

-- BOOK: begin rh-reflect
theorem mirrorZero (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : riemannZeta s = 0) : riemannZeta (1 - s) = 0 := by
  have hs : s ≠ 0 := by
    intro he
    simp [he] at h0
  have ht : 1 - s ≠ 0 := by
    intro he
    have he' : s = 1 := (sub_eq_zero.mp he).symm
    simp [he'] at h1
  rw [riemannZeta_def_of_ne_zero hs] at hz
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos h0
  have hc := (div_eq_iff hg).mp hz
  rw [riemannZeta_def_of_ne_zero ht,
    completedRiemannZeta_one_sub, hc, zero_mul, zero_div]
-- BOOK: end rh-reflect

-- BOOK: begin rh-bound
theorem lineFromRight
    (bound : ∀ z : ℂ, 0 < z.re → z.re < 1 →
      riemannZeta z = 0 → z.re ≤ 1 / 2)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : riemannZeta s = 0) : s.re = 1 / 2 := by
  have hr : (1 - s).re = 1 - s.re := by simp
  have ht := mirrorZero s h0 h1 hz
  have hm := bound (1 - s) (by linarith) (by linarith) ht
  linarith [bound s h0 h1 hz]
-- BOOK: end rh-bound

-- BOOK: begin rh-scale
theorem scaleOnLine (s : ℂ) (hs : s.re = 1 / 2)
    (x : ℝ) (hx : 0 < x) :
    ‖Complex.exp (s * (Real.log x : ℂ))‖ = Real.sqrt x := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, hs]
  rw [show 1 / 2 * Real.log x = Real.log x / 2 by ring,
    Real.exp_half, Real.exp_log hx]
-- BOOK: end rh-scale

-- BOOK: begin ns-quantifiers
-- false stands for zero force. P means success.
theorem forceMatters :
    ¬ (∀ P : Bool → Prop, (∃ b, ¬ P b) → ¬ P false) := by
  intro h
  exact h (fun b => b = false) ⟨true, by decide⟩ rfl
-- BOOK: end ns-quantifiers

-- BOOK: begin ns-energy
-- Speed a on a cube of side r. Here n is a scale parameter.
theorem sameEnergy (n : ℝ) (hn : 0 < n) :
    (n ^ 3) ^ 2 * (1 / n ^ 2) ^ 3 = 1 := by
  field_simp
-- BOOK: end ns-energy

-- BOOK: begin ns-high
theorem highPeak (M : ℝ) (hM : 0 ≤ M) :
    ∃ a r : ℝ, M < a ∧ 0 < r ∧ a ^ 2 * r ^ 3 = 1 := by
  let n := M + 1
  have h : 1 ≤ n := by dsimp [n]; linarith
  have hn : 0 < n := by linarith
  refine ⟨n ^ 3, 1 / n ^ 2, ?_, by positivity, sameEnergy n hn⟩
  calc
    M < n := by dsimp [n]; linarith
    _ = 1 * n := (one_mul n).symm
    _ ≤ n ^ 2 * n :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ h) hn.le
    _ = n ^ 3 := by ring
-- BOOK: end ns-high

-- BOOK: begin ns-certificate
theorem finish {Data : Type} {Valid : Data → Prop}
    {B : Prop} (bridge : ∀ d, Valid d → B)
    (witness : ∃ d, Valid d) : B := by
  obtain ⟨d, hd⟩ := witness
  exact bridge d hd
-- BOOK: end ns-certificate

-- BOOK: begin rh-band
theorem band {b : ℝ}
    (bound : ∀ z : ℂ, 0 < z.re → z.re < 1 →
      riemannZeta z = 0 → z.re ≤ b)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : riemannZeta s = 0) : 1 - b ≤ s.re ∧ s.re ≤ b := by
  have hr : (1 - s).re = 1 - s.re := by simp
  have hm := bound (1 - s) (by linarith) (by linarith)
    (mirrorZero s h0 h1 hz)
  exact ⟨by linarith, bound s h0 h1 hz⟩
-- BOOK: end rh-band

-- BOOK: begin ns-area
theorem squareEnergy (n : ℝ) (hn : 0 < n) :
    (n ^ 2) ^ 2 * (1 / n ^ 2) ^ 2 = 1 := by
  field_simp
-- BOOK: end ns-area

#print axioms band
#print axioms squareEnergy
#print axioms tooStrong
#print axioms mirrorZero
#print axioms lineFromRight
#print axioms scaleOnLine
#print axioms forceMatters
#print axioms sameEnergy
#print axioms highPeak
#print axioms finish

end Handbook.Frontiers
