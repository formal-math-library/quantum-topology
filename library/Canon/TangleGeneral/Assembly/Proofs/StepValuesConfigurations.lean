import Canon.TangleGeneral.DimensionOne.Proofs.Step

/-!
# Chosen pairs from conditions on configurations

Let families out of a part, with parameters over the labels `T` of the caps, read their members
from the configurations which the sections of pairs prescribe.  A set of components of capped
configurations chooses the maps with all their configurations in it.  These have all their lifts
in chosen classes as soon as the configurations over the set do, and contain all maps with such
lifts as soon as the set contains the components all of whose lifts are so chosen.

## Main results

* `TangleGeneral.preimage_sectionClasses_subset_sectionsThrough`
* `TangleGeneral.iInter_sectionsThrough_subset_preimage_sectionClasses`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open Canon (mapSpace)
open TangleGeneral.Glued (sectionSpace)
open TangleGeneral.DimensionOne

noncomputable section

namespace TangleGeneral

variable {J : Type} [SmallCategory J] {Z V A : J ⥤ SSet.{0}} {X T Q : SSet.{0}} {π : Q ⟶ T}
  (q : X ⟶ sectionSpace π) (γ : mapSpace V Z ⟶ X) (P : Set (SSet.π₀ Q))

/-- **Maps with configurations in `P` have their lifts in `E`** when the configurations over `P`
are in `E`. -/
theorem preimage_sectionClasses_subset_sectionsThrough {S : SSet.{0}} (f : S ⟶ T)
    {E : Set (SSet.π₀ (pullback f π : SSet.{0}))}
    (h : SSet.mapπ₀ (pullback.snd f π) ⁻¹' P ⊆ E) :
    SSet.mapπ₀ γ ⁻¹' (SSet.mapπ₀ q ⁻¹' sectionClasses π P) ⊆
      Values.sectionsThrough (signedFamily f q γ) E := by
  rw [← iInter_preimage_sectionFamily]
  intro c hc
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  simp only [Values.sectionsThrough, Set.mem_iInter, Set.mem_preimage, SSet.mapπ₀_mk,
    lift_const_app] at hc ⊢
  intro s
  refine h ?_
  rw [Set.mem_preimage, SSet.mapπ₀_mk, snd_app_configuration (pullback.lift_snd _ _ _)]
  exact hc _

/-- **Maps with all lifts of all families in their classes have configurations in `P`** when `P`
contains the components all of whose lifts to the parameters are in these classes. -/
theorem iInter_sectionsThrough_subset_preimage_sectionClasses [SSet.KanComplex Q] {ι : Sort*}
    {S : ι → SSet.{0}} (f : ∀ i, S i ⟶ T) [∀ i, Fibration (f i)]
    {E : ∀ i, Set (SSet.π₀ (pullback (f i) π : SSet.{0}))}
    (h : ⋂ i, classesBelow (pullback.snd (f i) π) (E i) ⊆ P) :
    ⋂ i, Values.sectionsThrough (signedFamily (f i) q γ) (E i) ⊆
      SSet.mapπ₀ γ ⁻¹' (SSet.mapπ₀ q ⁻¹' sectionClasses π P) := by
  intro c hc
  rw [← iInter_preimage_sectionFamily, Set.mem_preimage, Set.mem_iInter]
  refine fun t ↦ h (Set.mem_iInter.2 fun i ↦ ?_)
  have hi := Set.mem_iInter.1 hc i
  rw [sectionsThrough_eq_preimage (sectionFamily_comp q) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)] at hi
  exact Set.mem_iInter.1 hi t

end TangleGeneral

end
