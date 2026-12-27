module
/- Chapter 9: Plane figures and elementary geometry
   9.7 Ceva and Menelaus -/
public import Mathlib

@[expose] public section

namespace Handbook.C09

-- BOOK: begin ceva-identity
-- After deriving the ratios from areas, we can cancel them.
-- This step alone carries no geometric hypotheses.
example (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (x / y) * (y / z) * (z / x) = 1 := by
  field_simp
-- BOOK: end ceva-identity

-- BOOK: begin menelaus-sign
-- Check the sign if exactly one ratio is negated.
-- Geometry must supply the directed ratios separately.
example (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (x / y) * (y / z) * (-(z / x)) = -1 := by
  field_simp
-- BOOK: end menelaus-sign

-- BOOK: begin ceva-centroid
-- The centroid is the meeting point of the three medians;
-- in coordinates it is the average of the vertices
example (a b c : ℝ × ℝ) :
    ((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3)
      = (1 / 3 : ℝ) • (a.1 + b.1 + c.1, a.2 + b.2 + c.2) := by
  simp [Prod.smul_mk]
  constructor <;> ring
-- BOOK: end ceva-centroid

-- BOOK: begin ceva-median
noncomputable def center (a b c : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 3 : ℝ) • (a + b + c)

noncomputable def alongMedian (a b c : ℝ × ℝ) : ℝ × ℝ :=
  a + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (b + c) - a)

example (a b c : ℝ × ℝ) :
    center a b c = alongMedian a b c ∧
    center a b c = alongMedian b c a ∧
    center a b c = alongMedian c a b := by
  unfold center alongMedian
  refine ⟨?_, ?_, ?_⟩ <;> module
-- BOOK: end ceva-median

end Handbook.C09
