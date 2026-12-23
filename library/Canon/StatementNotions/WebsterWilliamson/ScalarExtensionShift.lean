import Canon.StatementNotions.WebsterWilliamson.ScalarExtension
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.CategoryTheory.Shift.Induced

/-!
# The shift of an extension of scalars

If a linear category has a shift, then so have its extension of scalars and the idempotent
completion of the extension.
-/

open CategoryTheory Idempotents

noncomputable section

universe u₁ u₂ v u

namespace WebsterWilliamson

namespace ScalarExtension

variable {R : Type u₁} {A : Type u₂} {C : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [Category.{v} C] [Preadditive C] [Linear R C]

section

variable {D : Type*} [Category* D] [Preadditive D]

instance [Linear A D] (F : C ⥤ D) [F.Additive]
    (hF : ∀ ⦃X Y : C⦄ (r : R) (f : X ⟶ Y), F.map (r • f) = algebraMap R A r • F.map f) :
    (lift F hF).Additive where
  map_add := map_add (TensorProduct.liftAddHom _ _) _ _

instance [Linear A D] (F : C ⥤ D) [F.Additive]
    (hF : ∀ ⦃X Y : C⦄ (r : R) (f : X ⟶ Y), F.map (r • f) = algebraMap R A r • F.map f) :
    (lift F hF).Linear A where
  map_smul f a := by
    induction f using hom_induction with
    | add f g hf hg => rw [smul_add, Functor.map_add, Functor.map_add, hf, hg, smul_add]
    | homMk b f => exact mul_smul a b (F.map f)

variable [Linear R D] (F : C ⥤ D) [F.Additive] [F.Linear R]

instance : (map R A F).Additive where
  map_add := map_add (LinearMap.lTensor A (F.mapLinearMap R)) _ _

instance : (map R A F).Linear A where
  map_smul f a := map_smul (LinearMap.baseChange A (F.mapLinearMap R)) a f

variable {F} {G : C ⥤ D} [G.Additive] [G.Linear R]

/-- The extension of a natural transformation is natural. -/
theorem map_naturality (α : F ⟶ G) {X Y : ScalarExtension R A C} (f : X ⟶ Y) :
    (map R A F).map f ≫ (of R A D).map (α.app Y.obj) =
      (of R A D).map (α.app X.obj) ≫ (map R A G).map f := by
  induction f using hom_induction with
  | add f g hf hg =>
    rw [Functor.map_add, Functor.map_add, Preadditive.add_comp, hf, hg, Preadditive.comp_add]
  | homMk a f => exact congr(homMk $((mul_one a).trans (one_mul a).symm) $(α.naturality f))

theorem map_id_map {X Y : ScalarExtension R A C} (f : X ⟶ Y) : (map R A (𝟭 C)).map f = f :=
  LinearMap.lTensor_id_apply _ _ f

theorem map_comp_map {E : Type*} [Category* E] [Preadditive E] [Linear R E] (G : D ⥤ E)
    [G.Additive] [G.Linear R] {X Y : ScalarExtension R A C} (f : X ⟶ Y) :
    (map R A (F ⋙ G)).map f = (map R A F ⋙ map R A G).map f := by
  induction f using hom_induction with
  | add f g hf hg =>
    exact (Functor.map_add _).trans (congr($hf + $hg).trans (Functor.map_add _).symm)
  | homMk a f => rfl

end

section Shift

variable {M : Type*} [AddMonoid M] [HasShift C M]

section

variable (R A C)

theorem of_map_shiftFunctorAdd_assoc (m₁ m₂ m₃ : M) (X : C) :
    (of R A C).map ((shiftFunctorAdd C (m₁ + m₂) m₃).hom.app X) ≫
        (of R A C).map ((shiftFunctor C m₃).map ((shiftFunctorAdd C m₁ m₂).hom.app X)) =
      eqToHom (by rw [add_assoc]) ≫ (of R A C).map ((shiftFunctorAdd C m₁ (m₂ + m₃)).hom.app X) ≫
        (of R A C).map ((shiftFunctorAdd C m₂ m₃).hom.app (X⟦m₁⟧)) := by
  have h := (of R A C).congr_map (shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ X)
  rwa [shiftFunctorAdd', Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
    Category.assoc, Functor.map_comp, Functor.map_comp, Functor.map_comp, eqToHom_map] at h

theorem of_map_shiftFunctorAdd_zero_add (n : M) (X : C) :
    (of R A C).map ((shiftFunctorAdd C 0 n).hom.app X) =
      eqToHom (by rw [zero_add]; rfl) ≫
        (of R A C).map ((shiftFunctor C n).map ((shiftFunctorZero C M).inv.app X)) := by
  rw [shiftFunctorAdd_zero_add_hom_app, Functor.map_comp, eqToHom_map]

theorem of_map_shiftFunctorAdd_add_zero (n : M) (X : C) :
    (of R A C).map ((shiftFunctorAdd C n 0).hom.app X) =
      eqToHom (by rw [add_zero]; rfl) ≫ (of R A C).map ((shiftFunctorZero C M).inv.app (X⟦n⟧)) := by
  rw [shiftFunctorAdd_add_zero_hom_app, Functor.map_comp, eqToHom_map]

end

variable [∀ n : M, (shiftFunctor C n).Additive] [∀ n : M, (shiftFunctor C n).Linear R]

instance : HasShift (ScalarExtension R A C) M :=
  hasShiftMk _ _
    { F n := map R A (shiftFunctor C n)
      zero := NatIso.ofComponents (fun X ↦ (of R A C).mapIso ((shiftFunctorZero C M).app X.obj))
        fun f ↦ (map_naturality _ f).trans congr(_ ≫ $(map_id_map f))
      add m n := NatIso.ofComponents (fun X ↦ (of R A C).mapIso ((shiftFunctorAdd C m n).app X.obj))
        fun f ↦ (map_naturality _ f).trans congr(_ ≫ $(map_comp_map _ f))
      assoc_hom_app := of_map_shiftFunctorAdd_assoc R A C
      zero_add_hom_app := of_map_shiftFunctorAdd_zero_add R A C
      add_zero_hom_app := of_map_shiftFunctorAdd_add_zero R A C }

instance (n : M) : (shiftFunctor (ScalarExtension R A C) n).Additive :=
  inferInstanceAs (map R A (shiftFunctor C n)).Additive

instance (n : M) : (shiftFunctor (ScalarExtension R A C) n).Linear A :=
  inferInstanceAs ((map R A (shiftFunctor C n)).Linear A)

theorem refl_eq_isoAdd (a b : M) : (Iso.refl _ : shiftFunctor C (a + b) ⋙ of R A C ≅
    of R A C ⋙ shiftFunctor (ScalarExtension R A C) (a + b)) =
      Functor.CommShift.isoAdd (F := of R A C) (a := a) (b := b) (Iso.refl _) (Iso.refl _) := by
  ext X
  let i (n : M) : shiftFunctor C n ⋙ of R A C ≅ of R A C ⋙ shiftFunctor _ n := .refl _
  refine .trans ?_ (Functor.CommShift.isoAdd_hom_app (i a) (i b) X).symm
  refine .trans ?_ (congrArg _ (Category.id_comp _).symm)
  refine .trans ?_ (congrArg (_ ≫ · ≫ _)
    ((shiftFunctor (ScalarExtension R A C) b).map_id ((shiftFunctor C a).obj X)).symm)
  refine .trans ?_ (congrArg _ (Category.id_comp _).symm)
  exact (((of R A C).mapIso ((shiftFunctorAdd C a b).app X)).hom_inv_id).symm

instance : (of R A C).CommShift M where
  commShiftIso _ := .refl _
  commShiftIso_zero := by
    ext X
    exact (((of R A C).mapIso ((shiftFunctorZero C M).app X)).hom_inv_id).symm.trans
      (Functor.CommShift.isoZero_hom_app (of R A C) M X).symm
  commShiftIso_add := refl_eq_isoAdd

end Shift

section Karoubi

instance : Linear A (Karoubi (ScalarExtension R A C)) where
  homModule P Q := fast_instance%
    let _ : SMul A (P ⟶ Q) := ⟨fun a f ↦ ⟨a • f.f, by
      rw [Linear.smul_comp, Linear.comp_smul]
      exact congrArg (a • ·) f.comm⟩⟩
    Function.Injective.module A ⟨⟨fun f ↦ f.f, rfl⟩, fun _ _ ↦ rfl⟩
      (fun _ _ ↦ Karoubi.hom_ext _ _) fun _ _ ↦ rfl
  smul_comp _ _ _ _ _ _ := Karoubi.hom_ext _ _ (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Karoubi.hom_ext _ _ (Linear.comp_smul ..)

instance : (toKaroubi (ScalarExtension R A C)).Linear A where

variable {M : Type*} [AddMonoid M] [HasShift C M] [∀ n : M, (shiftFunctor C n).Additive]
  [∀ n : M, (shiftFunctor C n).Linear R]

instance : HasShift (Karoubi (ScalarExtension R A C)) M :=
  .induced (toKaroubi _) M (fun n ↦ (functorExtension₂ _ _).obj (shiftFunctor _ n))
    fun n ↦ (functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app (shiftFunctor _ n)

instance : (toKaroubi (ScalarExtension R A C)).CommShift M := .ofInduced _ _ _ _

variable (n : M)

instance : (shiftFunctor (Karoubi (ScalarExtension R A C)) n).Additive where
  map_add := Karoubi.hom_ext _ _ (shiftFunctor (ScalarExtension R A C) n).map_add

instance : (shiftFunctor (Karoubi (ScalarExtension R A C)) n).Linear A where
  map_smul f a := Karoubi.hom_ext _ _ ((shiftFunctor (ScalarExtension R A C) n).map_smul a f.f)

end Karoubi

end ScalarExtension

end WebsterWilliamson
