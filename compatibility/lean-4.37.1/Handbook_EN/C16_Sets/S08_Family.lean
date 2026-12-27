module
/- English edition source: Handbook/C16_Sets/S08_Family.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C16

-- BOOK: begin family-def
-- An indexed union, written ⋃ i, A i
example (A : ℕ → Set ℕ) (x : ℕ) :
    x ∈ ⋃ i, A i ↔ ∃ i, x ∈ A i := Set.mem_iUnion

-- Every A i is contained in the union
example (A : ℕ → Set ℕ) (i : ℕ) : A i ⊆ ⋃ j, A j :=
  Set.subset_iUnion A i
-- BOOK: end family-def

-- BOOK: begin family-demorgan
-- The family-of-sets version of De Morgan’s law; it also holds for
-- infinite families
example (A : ℕ → Set ℕ) : (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ :=
  Set.compl_iUnion A
-- BOOK: end family-demorgan

-- BOOK: begin family-component
-- An intersection is contained in each of its components.
#check @Set.iInter_subset
-- BOOK: end family-component

-- BOOK: begin family-distrib
-- Distributivity: interchange the order of union and intersection
#check @Set.iUnion_inter
-- BOOK: end family-distrib

end Handbook.C16
