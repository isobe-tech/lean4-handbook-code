module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W38

-- BOOK: begin w38-solve
open CategoryTheory

def compareSplittings {C : Type*} [Category C] {X A B : C}
    (s : X ⟶ A) (i : A ⟶ X) (t : X ⟶ B) (j : B ⟶ X)
    (ha : i ≫ s = 𝟙 A) (hb : j ≫ t = 𝟙 B)
    (h : s ≫ i = t ≫ j) : A ≅ B where
  hom := i ≫ t
  inv := j ≫ s
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc t, ← h]
    simp only [Category.assoc, ha, Category.comp_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc s, h]
    simp only [Category.assoc, hb, Category.comp_id]
-- BOOK: end w38-solve

theorem projection {C : Type*} [Category C] {X A : C}
    (s : X ⟶ A) (i : A ⟶ X) (ha : i ≫ s = 𝟙 A) :
    (s ≫ i) ≫ (s ≫ i) = s ≫ i := by
  rw [Category.assoc, ← Category.assoc i, ha, Category.id_comp]

end Handbook.Workshop.W38
