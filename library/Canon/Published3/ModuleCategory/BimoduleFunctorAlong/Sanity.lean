import Canon.Lemmas.Links3.ModuleCategory.SignBimodule
import Canon.Published3.ModuleCategory.BimoduleFunctorAlong
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Tests for bimodule functors along monoidal functors

* A monoidal functor is a bimodule functor along itself between the regular bimodule categories, and
  these compose as monoidal functors do.
* Along identity functors the notion and its composition are the library's bimodule functors.
* Between categories with one object and signs as morphisms, the laws of the middle associators and
  of the associators of the left actions exclude some pairs of bimodule categories.
-/

namespace Published3.BimoduleFunctorAlong

universe w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxMonoidal

section Regular

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {C' : Type u₂} [Category.{v₂} C'] [MonoidalCategory C']
  {C'' : Type u₃} [Category.{v₃} C''] [MonoidalCategory C'']

/-- A monoidal functor `Φ` as a bimodule functor along itself, between the regular bimodule
categories: `Φ (c ⊗ m) ≅ Φ c ⊗ Φ m`. -/
def ofMonoidal (Φ : C ⥤ C') [Φ.Monoidal] : BimoduleFunctorAlong Φ Φ C C' where
  functor := Φ
  leftIso c m := (Functor.Monoidal.μIso Φ c m).symm
  rightIso m d := (Functor.Monoidal.μIso Φ m d).symm
  left_naturality f g := (δ_natural Φ f g).symm
  right_naturality f g := (δ_natural Φ f g).symm
  left_assoc c c' m := (associativity Φ c c' m).symm
  right_assoc m d d' := (associativity_inv Φ m d d').symm
  left_unit m := left_unitality_hom Φ m
  right_unit m := right_unitality_hom Φ m
  middle c m d := (associativity Φ c m d).symm

/-- The composite of two monoidal functors, as bimodule functors, is the composite functor. -/
theorem ofMonoidal_comp (Φ : C ⥤ C') [Φ.Monoidal] (Φ' : C' ⥤ C'') [Φ'.Monoidal] :
    (ofMonoidal Φ).comp (ofMonoidal Φ') = ofMonoidal (Φ ⋙ Φ') := by
  rfl

end Regular

section Identity

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

variable {k : Type w} [Field k]
  {C D : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Category.{v₁} D] [MonoidalCategory D]
  {M N P : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [TensorCat.BimoduleCategory C D M]
  [Category.{v₁} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [TensorCat.BimoduleCategory C D N]
  [Category.{v₁} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction D P] [TensorCat.BimoduleCategory C D P]

/-- A bimodule functor between `C`–`D`-bimodule categories as one along the identities. -/
def ofBimoduleFunctor (G : TensorCat.BimoduleFunctor k C D M N) :
    BimoduleFunctorAlong (𝟭 C) (𝟭 D) M N where
  functor := G.toFunctor
  leftIso c m := (Functor.LeftLinear.μₗIso G.toFunctor c m).symm
  rightIso m d := (Functor.RightLinear.μᵣIso G.toFunctor m d).symm
  left_naturality f g := by
    simp [MonoidalLeftAction.actionHom_def]
  right_naturality f g := by
    simp [MonoidalRightAction.actionHom_def]
  left_assoc c c' m := by
    simp
  right_assoc m d d' := by
    simp
  left_unit m := by
    simp
  right_unit m := by
    simp
  middle := G.middle

/-- Every right exact linear bimodule functor along the identities is a bimodule functor. -/
theorem exists_ofBimoduleFunctor (F : BimoduleFunctorAlong (𝟭 C) (𝟭 D) M N)
    (hF : TensorCat.IsRightExactLinear k F.functor) :
    ∃ G : TensorCat.BimoduleFunctor k C D M N, ofBimoduleFunctor G = F :=
  ⟨{ toFunctor := F.functor
     leftLinear := TensorCat.leftLinearOfLineator F.functor F.leftIso
       (fun f m => F.leftIso_naturality_left f m) (fun c _ _ g => F.leftIso_naturality_right c g)
       (fun c c' m => by simpa using (F.left_assoc c c' m).symm)
       (fun m => by simpa using F.left_unit m)
     rightLinear := TensorCat.rightLinearOfLineator F.functor F.rightIso
       (fun m _ _ h => F.rightIso_naturality_right m h)
       (fun g d => F.rightIso_naturality_left g d)
       (fun m d d' => by simpa using (F.right_assoc m d d').symm)
       (fun m => by simpa using F.right_unit m)
     isRightExactLinear := hF
     middle := F.middle }, rfl⟩

/-- Along identities the composite commutes with the left actions as the library's composite of
bimodule functors does. -/
theorem comp_leftIso_ofBimoduleFunctor (G : TensorCat.BimoduleFunctor k C D M N)
    (H : TensorCat.BimoduleFunctor k C D N P) (c : C) (m : M) :
    ((ofBimoduleFunctor G).comp (ofBimoduleFunctor H)).leftIso c m =
      (ofBimoduleFunctor (G.comp H)).leftIso c m := by
  ext
  rfl

/-- Along identities the composite commutes with the right actions as the library's composite of
bimodule functors does. -/
theorem comp_rightIso_ofBimoduleFunctor (G : TensorCat.BimoduleFunctor k C D M N)
    (H : TensorCat.BimoduleFunctor k C D N P) (m : M) (d : D) :
    ((ofBimoduleFunctor G).comp (ofBimoduleFunctor H)).rightIso m d =
      (ofBimoduleFunctor (G.comp H)).rightIso m d := by
  ext
  rfl

end Identity

section Signs

open SignBimodule

/-- No bimodule functor along identities goes from the point with trivial constraints to the
point whose middle associator is the pairing of signs. -/
theorem isEmpty_middle :
    IsEmpty (BimoduleFunctorAlong (𝟭 (Discrete ℤˣ)) (𝟭 (Discrete ℤˣ)) (Point false false)
      (Point false true)) :=
  ⟨fun F => by
    let x : Point false false := SingleObj.star ℤˣ
    let l : ℤˣ := (F.leftIso ⟨-1⟩ x).hom
    let r : ℤˣ := (F.rightIso x ⟨-1⟩).hom
    have h := F.middle ⟨-1⟩ x ⟨-1⟩
    have h₁ : F.functor.map
        (TensorCat.BimoduleCategory.middleAssocIso (⟨-1⟩ : Discrete ℤˣ) x (⟨-1⟩ : Discrete ℤˣ)).hom =
          𝟙 _ := F.functor.map_id x
    rw [h₁, Category.id_comp] at h
    have h₂ : r * l = pairing true (-1) (-1) * l * r := h
    revert h₂
    generalize l = a, r = b
    revert a b
    decide⟩

/-- No bimodule functor along identities goes from the point with trivial constraints to the
point whose left action has the pairing of signs as associator. -/
theorem isEmpty_left :
    IsEmpty (BimoduleFunctorAlong (𝟭 (Discrete ℤˣ)) (𝟭 (Discrete ℤˣ)) (Point false false)
      (Point true false)) :=
  ⟨fun F => by
    let x : Point false false := SingleObj.star ℤˣ
    let l : ℤˣ := (F.leftIso ⟨-1⟩ x).hom
    let l' : ℤˣ := (F.leftIso ⟨1⟩ x).hom
    have h := F.left_assoc ⟨-1⟩ ⟨-1⟩ x
    have h' := F.left_unit x
    have h₁ : F.functor.map (MonoidalLeftActionStruct.actionAssocIso (⟨-1⟩ : Discrete ℤˣ)
        (⟨-1⟩ : Discrete ℤˣ) x).hom = 𝟙 _ := F.functor.map_id x
    have h₁' : F.functor.map (MonoidalLeftActionStruct.actionUnitIso (C := Discrete ℤˣ) x).hom =
      𝟙 _ := F.functor.map_id x
    rw [h₁, Category.id_comp] at h
    rw [h₁'] at h'
    have h₂ : l * l = (pairing true (-1) (-1) * 1) * l' := h
    have h₂' : (1 * 1) * l' = 1 := h'
    revert h₂ h₂'
    generalize l = a, l' = b
    revert a b
    decide⟩

end Signs

end Published3.BimoduleFunctorAlong
