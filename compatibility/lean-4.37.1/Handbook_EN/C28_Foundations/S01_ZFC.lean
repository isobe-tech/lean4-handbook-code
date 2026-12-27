module
/- English edition source: Handbook/C28_Foundations/S01_ZFC.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C28

-- BOOK: begin zfc
#check ZFSet     -- Sets represented within type theory
#check Ordinal   -- Order types of well-orders
#check Cardinal  -- Sizes up to bijection
-- BOOK: end zfc

-- BOOK: begin zfc-axioms
-- In ZFSet, extensionality holds as a theorem: sets with the same
-- elements are equal.
example (x y : ZFSet) (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y :=
  ZFSet.ext h

-- nothing belongs to the empty set
example (z : ZFSet) : z ∉ (∅ : ZFSet) := ZFSet.notMem_empty z
-- BOOK: end zfc-axioms

-- BOOK: begin transfinite
-- Transfinite induction advances to an ordinal from the hypothesis that
-- the claim holds for every smaller ordinal.
-- (The general form holds for any well-founded order; the ordinals
-- are the representative example.)
example {p : Ordinal → Prop} (i : Ordinal)
    (h : ∀ j, (∀ k < j, p k) → p j) : p i :=
  WellFoundedLT.induction i h
-- BOOK: end transfinite

-- BOOK: begin cantor
example (a : Cardinal) : a < 2 ^ a := Cardinal.cantor a
-- BOOK: end cantor

-- BOOK: begin continuum
-- The cardinality of the reals is the continuum c = 2^ℵ₀,
-- strictly larger than that of ℕ
example : Cardinal.mk ℝ = 2 ^ Cardinal.aleph0 := by
  rw [Cardinal.mk_real, Cardinal.continuum]

-- hence the reals are uncountable (unlike ℕ)
example : ¬ (Set.univ : Set ℝ).Countable :=
  Cardinal.not_countable_real
-- BOOK: end continuum

-- BOOK: begin diaconescu
#check @Classical.em
#print axioms Classical.em

example (p : Prop) : p ∨ ¬ p := Classical.em p
-- BOOK: end diaconescu

-- BOOK: begin infinite-product
example (κ : Cardinal) (h : Cardinal.aleph0 ≤ κ) : κ * κ = κ :=
  Cardinal.mul_eq_self h
-- BOOK: end infinite-product

-- BOOK: begin choice-selector
theorem emOfSelector
    (pick : {s : Set Bool // s.Nonempty} → Bool)
    (mem : ∀ s, pick s ∈ s.val) (p : Prop) : p ∨ ¬ p := by
  let U : {s : Set Bool // s.Nonempty} :=
    ⟨{b | b = false ∨ p}, false, Or.inl rfl⟩
  let V : {s : Set Bool // s.Nonempty} :=
    ⟨{b | b = true ∨ p}, true, Or.inl rfl⟩
  have hu : pick U = false ∨ p := mem U
  have hv : pick V = true ∨ p := mem V
  by_cases h : pick U = pick V
  · left
    rcases hu with hu | hp
    · rcases hv with hv | hp
      · rw [hu, hv] at h
        cases h
      · exact hp
    · exact hp
  · right
    intro hp
    apply h
    apply congrArg pick
    apply Subtype.ext
    apply Set.ext
    intro b
    exact ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
-- BOOK: end choice-selector

-- BOOK: begin choice-install
theorem emViaChoice (p : Prop) : p ∨ ¬ p :=
  emOfSelector (fun s => Classical.choose s.property)
    (fun s => Classical.choose_spec s.property) p

#print axioms emOfSelector
#print axioms emViaChoice
-- BOOK: end choice-install

end Handbook.C28
