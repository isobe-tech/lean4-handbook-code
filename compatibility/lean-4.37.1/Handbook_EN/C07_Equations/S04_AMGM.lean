module
/- Chapter 7: Equations and inequalities
   7.4 AM--GM and inequalities -/
public import Mathlib

@[expose] public section

namespace Handbook.C07

-- BOOK: begin amgm-two
-- No sign assumptions are needed for the polynomial inequality.
theorem amgmSquared (a b : ℝ) :
    a * b ≤ ((a + b) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]
-- BOOK: end amgm-two

-- BOOK: begin amgm-root
theorem amgmRoot (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  have hmean : 0 ≤ (a + b) / 2 := by positivity
  exact Real.sqrt_le_iff.mpr ⟨hmean, amgmSquared a b⟩

example : ¬ Real.sqrt ((-1) * (-1)) ≤ ((-1) + (-1)) / 2 := by
  norm_num
-- BOOK: end amgm-root

-- BOOK: begin amgm-three-sq
-- Three auxiliary squares bring down a symmetric inequality
example (a b c : ℝ) :
    a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
-- BOOK: end amgm-three-sq

-- BOOK: begin amgm-cauchy
-- Cauchy--Schwarz in two dimensions, by the same move
example (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]
-- BOOK: end amgm-cauchy

-- BOOK: begin harmonic-root
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
  apply (div_le_iff₀ (add_pos ha hb)).mpr
  have ht : 2 * Real.sqrt (a * b) ≤ a + b := by
    linarith [amgmRoot a b ha.le hb.le]
  calc
    2 * a * b = 2 * Real.sqrt (a * b) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg ha.le hb.le)]
      ring
    _ = Real.sqrt (a * b) * (2 * Real.sqrt (a * b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)
-- BOOK: end harmonic-root

-- BOOK: begin amgm-harmonic
-- Harmonic ≤ arithmetic; the difference is (a - b)^2 / (2(a + b))
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * a * b / (a + b) ≤ (a + b) / 2 := by
  have hab : 0 < a + b := by linarith
  have hdiff : (a + b) / 2 - 2 * a * b / (a + b)
      = (a - b) ^ 2 / (2 * (a + b)) := by
    field_simp
    ring
  have hpos : 0 ≤ (a - b) ^ 2 / (2 * (a + b)) := by positivity
  linarith
-- BOOK: end amgm-harmonic

-- BOOK: begin positivity
-- positivity reads the sign off the shape of the expression
example (x : ℝ) (hx : 0 < x) : 0 < x ^ 3 + x := by positivity

example (a b : ℝ) : 0 ≤ a ^ 2 + b ^ 2 := by positivity
-- BOOK: end positivity

-- BOOK: begin amgm-maxprod
-- With a fixed sum the product is largest when the two are equal
example (x y : ℝ) (h : x + y = 10) : x * y ≤ 25 := by
  nlinarith [sq_nonneg (x - y)]
-- BOOK: end amgm-maxprod

end Handbook.C07
