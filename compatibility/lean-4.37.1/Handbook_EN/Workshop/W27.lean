module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W27

-- BOOK: begin w27-solve
open MeasureTheory

theorem overlap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : Set Ω) (hb : MeasurableSet B)
    (ha : 3 / 4 ≤ μ.real A) (hk : 2 / 3 ≤ μ.real B) :
    5 / 12 ≤ μ.real (A ∩ B) := by
  have h := measureReal_union_add_inter
    (μ := μ) (s := A) hb
  have hu : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
  linarith
-- BOOK: end w27-solve

end Handbook.Workshop.W27
