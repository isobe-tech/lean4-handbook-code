module
/- Using the dictionary. Check the type before applying a name. -/
public import Mathlib

@[expose] public section

namespace Handbook.AppB

-- BOOK: begin b-find
#check @add_nonneg

example (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x + y := add_nonneg hx hy
-- BOOK: end b-find

-- BOOK: begin b-two-limits
#check @Filter.Tendsto
#check @CategoryTheory.Limits.HasLimit
#check @tendsto_atTop_ciSup
#check @MeasureTheory.lintegral_iSup
-- BOOK: end b-two-limits

end Handbook.AppB
