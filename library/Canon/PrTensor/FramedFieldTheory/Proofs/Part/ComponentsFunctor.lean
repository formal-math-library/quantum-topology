/-
Natural unions of components of a diagram of spaces over Segal's category.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Component

/-!
# Unions of components of a space over Segal's category

Sets of vertices of the values of a functor from Segal's category to spaces which are made of
whole components and stable under the maps span a subfunctor of component inclusions. It is
special when the functor is and the sets are tested at the Segal maps.

* `BraidedDualizability.FramedPart.componentsFunctor`, `componentsFunctorι`.
* `isWeakEquivalence_componentsFunctor`: the Segal condition.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismLow.DualLink

noncomputable section

namespace BraidedDualizability.FramedPart

variable (F : SegalGamma ⥤ SSet.{u}) (P : ∀ m, Set ((F.obj m) _⦋0⦌))
  (hmap : ∀ {m m' : SegalGamma} (g : m ⟶ m') z, z ∈ P m → (F.map g).app (op ⦋0⦌) z ∈ P m')

include hmap in
theorem range_fullSubcomplex_map_le {m m' : SegalGamma} (g : m ⟶ m') :
    SSet.Subcomplex.range ((InfinityCat.fullSubcomplex _ (P m)).ι ≫ F.map g) ≤
      InfinityCat.fullSubcomplex _ (P m') := by
  rintro Δ _ ⟨⟨s, hs⟩, rfl⟩ v
  have h := hmap g _ (hs v)
  rwa [NatTrans.naturality_apply] at h

/-- The subfunctor on the components of the given vertices. -/
def componentsFunctor : SegalGamma ⥤ SSet.{u} where
  obj m := (InfinityCat.fullSubcomplex _ (P m) : SSet.{u})
  map g := SSet.Subcomplex.lift _ (range_fullSubcomplex_map_le F P hmap g)
  map_id m := by
    rw [← cancel_mono (InfinityCat.fullSubcomplex _ (P m)).ι, SSet.Subcomplex.lift_ι, F.map_id,
      Category.comp_id, Category.id_comp]
  map_comp g g' := by
    rw [← cancel_mono (InfinityCat.fullSubcomplex _ (P _)).ι, SSet.Subcomplex.lift_ι,
      Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι, F.map_comp,
      Category.assoc]

/-- Its inclusion. -/
def componentsFunctorι : componentsFunctor F P hmap ⟶ F where
  app m := (InfinityCat.fullSubcomplex _ (P m)).ι
  naturality _ _ g := SSet.Subcomplex.lift_ι _ (range_fullSubcomplex_map_le F P hmap g)

variable {F P} (hP : ∀ m x y, SSet.π₀.mk x = SSet.π₀.mk y → x ∈ P m → y ∈ P m)

include hP in
theorem isComponentInclusion_componentsFunctorι (m : SegalGamma) :
    IsComponentInclusion ((componentsFunctorι F P hmap).app m) :=
  isComponentInclusion_fullSubcomplex _ (hP m)

theorem mem_range_componentsFunctorι {m : SegalGamma} {x : (F.obj m) _⦋0⦌} :
    x ∈ Set.range (((componentsFunctorι F P hmap).app m).app (op ⦋0⦌)) ↔ x ∈ P m := by
  have e : ∀ v : ⦋0⦌ ⟶ ⦋0⦌, (F.obj m).map v.op x = x := fun v => by
    rw [show v = 𝟙 _ from Subsingleton.elim _ _]
    simp
  refine ⟨?_, fun h => ⟨⟨x, fun v => (e v).symm ▸ h⟩, rfl⟩⟩
  rintro ⟨⟨y, hy⟩, rfl⟩
  have := hy (𝟙 ⦋0⦌)
  rwa [op_id, CategoryTheory.Functor.map_id] at this

/-- A vertex of the part, from one of the functor in the set. -/
def componentsVertex {m : SegalGamma} (x : (F.obj m) _⦋0⦌) (hx : x ∈ P m) :
    ((componentsFunctor F P hmap).obj m) _⦋0⦌ :=
  ((mem_range_componentsFunctorι hmap).2 hx).choose

theorem componentsFunctorι_componentsVertex {m : SegalGamma} (x : (F.obj m) _⦋0⦌) (hx : x ∈ P m) :
    ((componentsFunctorι F P hmap).app m).app (op ⦋0⦌) (componentsVertex hmap x hx) = x :=
  ((mem_range_componentsFunctorι hmap).2 hx).choose_spec

include hP in
theorem kanComplex_componentsFunctor (m : SegalGamma) [SSet.KanComplex (F.obj m)] :
    SSet.KanComplex ((componentsFunctor F P hmap).obj m) :=
  (isComponentInclusion_componentsFunctorι hmap hP m).kanComplex

include hP in
/-- Sets tested at the Segal maps give a special functor. -/
theorem isWeakEquivalence_componentsFunctor (kF : ∀ m, SSet.KanComplex (F.obj m))
    (hsegal : ∀ (m : ℕ) z,
      (∀ β, (F.map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌) z ∈ P (1 : ℕ)) → z ∈ P m)
    (hF : ∀ m : ℕ, IsWeakEquivalence
      (Pi.lift fun β : Fin m => F.map (SegalGamma.segalMorphism m β))) (m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (componentsFunctor F P hmap).map (SegalGamma.segalMorphism m β)) := by
  have := kF (m : ℕ)
  have : ∀ _ : Fin m, SSet.KanComplex (F.obj (1 : ℕ)) := fun _ => kF _
  exact IsComponentInclusion.isWeakEquivalence_pi_lift
    (isComponentInclusion_componentsFunctorι hmap hP _)
    (fun _ => isComponentInclusion_componentsFunctorι hmap hP _)
    (fun β => (componentsFunctorι F P hmap).naturality (SegalGamma.segalMorphism m β))
    (fun z hz => (mem_range_componentsFunctorι hmap).2
      (hsegal m z fun β => (mem_range_componentsFunctorι hmap).1 (hz β))) (hF m)

end BraidedDualizability.FramedPart

end
