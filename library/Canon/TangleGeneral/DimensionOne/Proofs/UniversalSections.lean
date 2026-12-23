import Canon.TangleGeneral.Glued.Proofs.SectionsPullback

/-!
# Sections through chosen components

The sections of a chosen union of components of a family over `T` are the union of the components
of sections of the family whose values at all points of `T` are chosen.  So the theories whose
boundary configurations carry universal caps at every label of an extremum are components of all
theories with caps.

## Main definitions

* `TangleGeneral.DimensionOne.sectionClasses π P`: the components of sections through `P`.

## Main results

* `TangleGeneral.DimensionOne.exists_iso_sectionSpace_components`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open Canon (componentsSubcomplex componentsLift)
open TangleGeneral.Glued (sectionSpace sectionSpaceι sectionSpaceMap sectionSpaceMap_ι)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {T Q : SSet.{0}}

/-- The value of a section at a vertex of `T`. -/
abbrev sectionValue (π : Q ⟶ T) (t : T _⦋0⦌) : sectionSpace π ⟶ Q :=
  lift (SSet.const t) (sectionSpaceι π) ≫ MonoidalClosed.uncurry (𝟙 ((ihom T).obj Q))

/-- The components of the sections all of whose values are in `P`. -/
def sectionClasses (π : Q ⟶ T) (P : Set (SSet.π₀ Q)) : Set (SSet.π₀ (sectionSpace π)) :=
  ⋂ t : T _⦋0⦌, SSet.mapπ₀ (sectionValue π t) ⁻¹' P

/-- The value at a vertex, on vertices. -/
theorem sectionValue_app (π : Q ⟶ T) (t : T _⦋0⦌) (y : (sectionSpace π) _⦋0⦌) :
    (sectionValue π t).app (op ⦋0⦌) y = (MonoidalClosed.uncurry (𝟙 ((ihom T).obj Q))).app
      (op ⦋0⦌) (t, (sectionSpaceι π).app (op ⦋0⦌) y) := by
  rw [sectionValue, NatTrans.comp_app_apply]
  refine congrArg _ (Prod.ext ?_ rfl)
  change T.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t = t
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i; fin_cases i; rfl,
    op_id, Functor.map_id_apply]

/-- A carried section takes at each vertex the carried value. -/
theorem sectionSpaceMap_sectionValue {W Y : SSet.{0}} {π : W ⟶ T} {ρ : Y ⟶ T} (a : W ⟶ Y)
    (ha : a ≫ ρ = π) (t : T _⦋0⦌) :
    sectionSpaceMap a ha ≫ sectionValue ρ t = sectionValue π t ≫ a := by
  simp only [sectionValue, ← Category.assoc, comp_lift, SSet.comp_const, sectionSpaceMap_ι]
  simp only [Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.id_comp]
  rw [← Category.comp_id ((ihom T).map a), MonoidalClosed.uncurry_natural_left, Category.comp_id,
    ← Category.assoc, lift_whiskerLeft]

/-- Universal sections pulled back along a map of configurations over the labels are the sections
through the pulled back components. -/
theorem preimage_sectionClasses {Q' : SSet.{0}} {π : Q ⟶ T}
    {π' : Q' ⟶ T} (a : Q' ⟶ Q) (ha : a ≫ π = π')
    (P : Set (SSet.π₀ Q)) :
    SSet.mapπ₀ (sectionSpaceMap a ha) ⁻¹' sectionClasses π P =
      sectionClasses π' (SSet.mapπ₀ a ⁻¹' P) := by
  ext c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  simp only [sectionClasses, Set.mem_preimage, Set.mem_iInter, SSet.mapπ₀_mk]
  refine forall_congr' fun t ↦ ?_
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, sectionSpaceMap_sectionValue]

/-- **Sections of chosen components** are the components of the sections through them. -/
theorem exists_iso_sectionSpace_components (π : Q ⟶ T) (P : Set (SSet.π₀ Q)) :
    ∃ e : (componentsSubcomplex (sectionSpace π) (sectionClasses π P) : SSet.{0}) ≅
        sectionSpace ((componentsSubcomplex Q P).ι ≫ π),
      e.hom ≫ sectionSpaceMap (componentsSubcomplex Q P).ι rfl =
        (componentsSubcomplex (sectionSpace π) (sectionClasses π P)).ι := by
  let S := sectionClasses π P
  let w := (componentsSubcomplex Q P).ι
  let s := (componentsSubcomplex (sectionSpace π) S).ι
  let u := componentsLift P (MonoidalClosed.uncurry (s ≫ sectionSpaceι π)) fun z ↦ by
    have h := Set.mem_iInter.1 (Canon.π₀_mk_mem_of_componentsSubcomplex S z.2) z.1
    rw [Set.mem_preimage, SSet.mapπ₀_mk, sectionValue_app] at h
    rw [← Category.comp_id (s ≫ sectionSpaceι π), MonoidalClosed.uncurry_natural_left]
    exact h
  have hu : MonoidalClosed.curry u ≫ (ihom T).map w = s ≫ sectionSpaceι π := by
    rw [← MonoidalClosed.curry_natural_right, Canon.componentsLift_ι, MonoidalClosed.curry_uncurry]
  let hom : (componentsSubcomplex (sectionSpace π) S : SSet.{0}) ⟶ sectionSpace (w ≫ π) :=
    pullback.lift (MonoidalClosed.curry u) (s ≫ pullback.snd _ _) (by
      rw [Functor.map_comp, ← Category.assoc, hu, Category.assoc, Category.assoc]
      exact congrArg (s ≫ ·) pullback.condition)
  have hhom : hom ≫ sectionSpaceMap w rfl = s := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc]
      refine (congrArg (hom ≫ ·) (sectionSpaceMap_ι w rfl)).trans ?_
      rw [← Category.assoc, show hom ≫ sectionSpaceι (w ≫ π) = MonoidalClosed.curry u from
        pullback.lift_fst _ _ _, hu]
    · simp [hom, sectionSpaceMap, pullback.lift_snd]
  let inv := componentsLift S (sectionSpaceMap (π := w ≫ π) (ρ := π) w rfl) fun y ↦ by
    refine Set.mem_iInter.2 fun t ↦ ?_
    rw [Set.mem_preimage, SSet.mapπ₀_mk, sectionValue_app, ← NatTrans.comp_app_apply,
      sectionSpaceMap_ι]
    have h : T ◁ (sectionSpaceι (w ≫ π) ≫ (ihom T).map w) ≫ MonoidalClosed.uncurry (𝟙 _) =
        MonoidalClosed.uncurry (sectionSpaceι (w ≫ π)) ≫ w := by
      rw [← MonoidalClosed.uncurry_natural_left, Category.comp_id,
        MonoidalClosed.uncurry_natural_right]
    exact (congrArg (fun x ↦ SSet.π₀.mk x ∈ P) (ConcreteCategory.congr_hom
      (NatTrans.congr_app h (op ⦋0⦌))
        (show (T ⊗ sectionSpace (w ≫ π)) _⦋0⦌ from (t, y)))).mpr
      (Canon.π₀_mk_mem_of_componentsSubcomplex P _)
  have : Mono ((ihom T).map w) := inferInstance
  have : Mono (sectionSpaceMap (π := w ≫ π) (ρ := π) w rfl) := ⟨fun a b hab ↦ by
    refine pullback.hom_ext ((cancel_mono ((ihom T).map w)).1 ?_) ?_
    · have := congrArg (· ≫ sectionSpaceι π) hab
      simp only [Category.assoc, sectionSpaceMap_ι] at this
      simpa only [Category.assoc, sectionSpaceι] using this
    · have := congrArg (· ≫ pullback.snd _ _) hab
      simpa only [Category.assoc, sectionSpaceMap, pullback.lift_snd] using this⟩
  refine ⟨⟨hom, inv, (cancel_mono s).1 ?_,
    (cancel_mono (sectionSpaceMap (π := w ≫ π) (ρ := π) w rfl)).1 ?_⟩, hhom⟩
  · rw [Category.assoc, show inv ≫ s = _ from Canon.componentsLift_ι _ _ _, hhom, Category.id_comp]
  · rw [Category.assoc, hhom, show inv ≫ s = _ from Canon.componentsLift_ι _ _ _, Category.id_comp]

end TangleGeneral.DimensionOne
