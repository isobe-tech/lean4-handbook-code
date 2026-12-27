module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W40

-- BOOK: begin w40-solve
theorem all_probes {X Y : Type*} (f : X → Y) :
    Function.Surjective f ↔
      Function.Injective (fun g : Y → Prop => g ∘ f) := by
  constructor
  · intro hf
    exact hf.injective_comp_right
  · intro hinj y
    let seen : Y → Prop := fun z => ∃ x, f x = z
    have h : seen ∘ f = (fun _ => True) ∘ f := by
      funext x
      exact propext ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
    have e : seen y = True := congrFun (hinj h) y
    exact e.mpr trivial
-- BOOK: end w40-solve

#check @Function.Surjective.injective_comp_right

end Handbook.Workshop.W40
