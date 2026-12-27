module
/- English edition source: Handbook/C40_Mathlib/S02_Search.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C40

-- BOOK: begin search-exact
-- exact? searches for a lemma closing the current goal
example (a b : ℕ) (h : a ≤ b) : a ≤ b + 1 := by
  exact?
-- BOOK: end search-exact

-- BOOK: begin search-apply
-- One explicit proof can replace the search, whatever it suggests.
example (a b : ℕ) (h : a ≤ b) : a ≤ b + 1 :=
  Nat.le_succ_of_le h

-- If it is already a hypothesis use assumption;
-- if simp lemmas close it, use simp
example (a b : ℕ) (h : a ≤ b) : a ≤ b := by assumption
example (a : ℕ) : a ∈ {x : ℕ | x = a} := by simp
-- BOOK: end search-apply

-- BOOK: begin search-check
-- #check confirms a name and displays its type
#check @Nat.le_succ_of_le
#check @Nat.succ_le_of_lt
#check @Nat.lt_succ_iff
-- BOOK: end search-check

-- BOOK: begin compact-image
#check @IsCompact.image

example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {f : X → Y} (hs : IsCompact s) (hf : Continuous f) :
    IsCompact (f '' s) :=
  hs.image hf
-- BOOK: end compact-image

end Handbook.C40
