import Canon.RingTheory.ZPlusRing.Examples


universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem MonoidalCategory.invertibleObjects_of_iso {X X' : C} (e : X ≅ X')
    (h : invertibleObjects C X) : invertibleObjects C X' := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := h
  exact ⟨Y, ⟨whiskerRightIso e.symm Y ≪≫ e₁⟩, ⟨whiskerLeftIso Y e.symm ≪≫ e₂⟩⟩

end CategoryTheory
