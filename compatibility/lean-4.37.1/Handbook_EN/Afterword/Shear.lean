module
/- Exact shear flow and an obstruction to continuous extension.
   Scalar lemmas for the field report. -/
public import Mathlib

@[expose] public section

namespace Handbook.Shear

-- BOOK: begin shear-time
noncomputable def speed (ν t y : ℝ) : ℝ :=
  Real.exp (-ν * t) * Real.sin y

theorem timeLaw (ν t y : ℝ) :
    HasDerivAt (fun s => speed ν s y) (-ν * speed ν t y) t := by
  have h := ((hasDerivAt_id' t).const_mul (-ν)).exp
  rw [show -ν * speed ν t y =
      Real.exp (-ν * t) * (-ν * 1) * Real.sin y by unfold speed; ring]
  exact h.mul_const (Real.sin y)
-- BOOK: end shear-time

-- BOOK: begin shear-space
theorem spaceLaw (ν t : ℝ) :
    deriv (speed ν t) = fun y => Real.exp (-ν * t) * Real.cos y := by
  funext y
  exact ((Real.hasDerivAt_sin y).const_mul (Real.exp (-ν * t))).deriv

theorem curvature (ν t y : ℝ) :
    HasDerivAt (deriv (speed ν t)) (-speed ν t y) y := by
  rw [spaceLaw]
  simpa [speed] using
    (Real.hasDerivAt_cos y).const_mul (Real.exp (-ν * t))
-- BOOK: end shear-space

-- BOOK: begin shear-pde
theorem heat (ν t y : ℝ) :
    deriv (fun s => speed ν s y) t =
      ν * deriv (deriv (speed ν t)) y := by
  rw [(timeLaw ν t y).deriv, (curvature ν t y).deriv]
  ring

theorem periodic (ν t y : ℝ) :
    speed ν t (y + 2 * Real.pi) = speed ν t y := by
  simp [speed, Real.sin_add_two_pi]
-- BOOK: end shear-pde

-- BOOK: begin shear-bound
theorem speedLimit (ν t y : ℝ) (hv : 0 ≤ ν) (ht : 0 ≤ t) :
    |speed ν t y| ≤ 1 := by
  have h : -ν * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hv) ht
  rw [speed, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ 1 * |Real.sin y| :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr h)
        (abs_nonneg _)
    _ ≤ 1 := by simpa only [one_mul] using Real.abs_sin_le_one y
-- BOOK: end shear-bound

-- BOOK: begin shear-extension
theorem noExtension {X : Type} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (f : X → ℝ)
    (peaks : ∀ M : ℝ, ∃ x ∈ K, M < f x) :
    ¬ ContinuousOn f K := by
  intro hc
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc
  obtain ⟨x, hx, h⟩ := peaks M
  exact (not_le_of_gt h) (hM ⟨x, hx, rfl⟩)
-- BOOK: end shear-extension

#print axioms timeLaw
#print axioms spaceLaw
#print axioms curvature
#print axioms heat
#print axioms periodic
#print axioms speedLimit
#print axioms noExtension

end Handbook.Shear
