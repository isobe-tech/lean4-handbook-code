module
/- Chapter 15: Vectors
   15.1 Vectors, norms, and the inner product -/
public import Mathlib

@[expose] public section

open scoped RealInnerProductSpace

namespace Handbook.C15

-- BOOK: begin vec-ops
-- Sums and scalar multiples act componentwise.
-- Homogeneity of the norm and the triangle inequality.
example (x : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    ‖c • x‖ = |c| * ‖x‖ :=
  norm_smul c x

example (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_add_le x y
-- BOOK: end vec-ops

-- BOOK: begin vec-unit
-- Normalizing: dividing by the norm gives a unit vector
example (x : EuclideanSpace ℝ (Fin 2)) (hx : x ≠ 0) :
    ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 :=
  norm_smul_inv_norm hx
-- BOOK: end vec-unit

-- BOOK: begin vec-parallelogram
-- The parallelogram law: the sum of the squares of the diagonals is
-- twice the sum of the squares of the sides
example (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ x y
  rw [pow_two, pow_two, pow_two, pow_two]
  linarith [h]
-- BOOK: end vec-parallelogram

-- BOOK: begin vec-inner
-- The inner product is symmetric
example (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = ⟪y, x⟫ :=
  real_inner_comm y x

-- the Cauchy--Schwarz inequality
example (x y : EuclideanSpace ℝ (Fin 2)) :
    |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ :=
  abs_real_inner_le_norm x y
-- BOOK: end vec-inner

-- BOOK: begin vec-perp
-- Perpendicular (inner product 0) gives the Pythagorean theorem
example (x y : EuclideanSpace ℝ (Fin 2)) (h : ⟪x, y⟫ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, h]
  ring
-- BOOK: end vec-perp

-- BOOK: begin vec-cos-bound
example (x y : EuclideanSpace ℝ (Fin 2)) (hx : x ≠ 0) (hy : y ≠ 0) :
    |⟪x, y⟫ / (‖x‖ * ‖y‖)| ≤ 1 := by
  have h : 0 < ‖x‖ * ‖y‖ :=
    mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
  exact abs_real_inner_le_norm x y
-- BOOK: end vec-cos-bound

-- BOOK: begin vec-zero
example (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪(0 : EuclideanSpace ℝ (Fin 2)), y⟫ = 0 := by simp

example : ‖(‖(0 : EuclideanSpace ℝ (Fin 2))‖⁻¹ : ℝ) •
    (0 : EuclideanSpace ℝ (Fin 2))‖ ≠ 1 := by simp
-- BOOK: end vec-zero

end Handbook.C15
