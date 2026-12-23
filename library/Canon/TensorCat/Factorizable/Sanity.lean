import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.PointedFactorizable
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.TrivialTwist
import Canon.TensorCat.DeligneTensor.Sanity
import Canon.TensorCat.Factorizable

/-!
# Tests for factorizability

* Values: `(X, Y) ↦ (X ⊗ Y, σ)` with `σ_W = (c_{X,W} ⊗ Y) ∘ (X ⊗ c_{W,Y}⁻¹)`.
* Properties: a functor `G` on `C ⊠ C^rev` is an equivalence exactly when the functor of two
  variables is itself a Deligne tensor product, so factorizability does not depend on the
  presentation.
* Examples: finite-dimensional vector spaces, the toric code over `ℂ` (braiding not symmetric);
  more generally graded vector spaces exactly when `c(g, h) c(h, g)` is non-degenerate.
  Non-example: super vector spaces, whose functor of two variables takes isomorphic values at
  `(1, 1)` and `(o, o)` for the odd line `o`.
-/



namespace TensorCat

namespace FactorizableSanity

open CategoryTheory MonoidalCategory Limits

universe w v u

section Values

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Value. The underlying object is `X ⊗ Y`. -/
theorem forget_factorizationBifunctor_obj (X Y : C) :
    (DrinfeldCenter.forget C).obj (((factorizationBifunctor C).obj X).obj Y) = X ⊗ Y :=
  rfl

/-- Value. The underlying morphism of the image of `(f, g)` is `f ⊗ g`, one variable at a
time. -/
theorem forget_factorizationBifunctor_map {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (DrinfeldCenter.forget C).map (((factorizationBifunctor C).map f).app Y) = f ▷ Y ∧
      (DrinfeldCenter.forget C).map (((factorizationBifunctor C).obj X).map g) = X ◁ g :=
  ⟨rfl, rfl⟩

/-- Value. The half-braiding is `σ_W = (c_{X,W} ⊗ Y) ∘ (X ⊗ c_{W,Y}⁻¹)`. -/
theorem halfBraiding_factorizationBifunctor (X Y W : C) :
    (DrinfeldCenter.halfBraiding (((factorizationBifunctor C).obj X).obj Y) W).hom =
      (α_ X Y W).hom ≫ X ◁ (β_ W Y).inv ≫ (α_ X W Y).inv ≫ (β_ X W).hom ▷ Y ≫
        (α_ W X Y).hom := by
  change ((Center.tensorObj (⟨X, _⟩ : Center C) (⟨Y, _⟩ : Center C)).2.β W).hom = _
  simp [Center.tensorObj]

/-- Value. Where the double braidings with `Y` are trivial the value at `(X, Y)` is
`X ⊗ Y` with its braiding. -/
theorem nonempty_iso_ofBraided_of_symmetric (X Y : C)
    (hY : ∀ W : C, (β_ W Y).inv = (β_ Y W).hom) :
    Nonempty (((factorizationBifunctor C).obj X).obj Y ≅
      (DrinfeldCenter.ofBraided C).obj (X ⊗ Y)) := by
  let A : Center C := ((factorizationBifunctor C).obj X).obj Y
  let B : Center C := (Center.ofBraided C).obj (X ⊗ Y)
  have hf : IsIso (𝟙 (X ⊗ Y)) := inferInstance
  have comm : ∀ U : C, 𝟙 (X ⊗ Y) ▷ U ≫ (B.2.β U).hom = (A.2.β U).hom ≫ U ◁ 𝟙 (X ⊗ Y) := by
    intro U
    have e : (β_ (X ⊗ Y) U).hom =
        (DrinfeldCenter.halfBraiding (((factorizationBifunctor C).obj X).obj Y) U).hom := by
      rw [halfBraiding_factorizationBifunctor, hY, BraidedCategory.braiding_tensor_left_hom]
    exact ((congrArg (· ≫ (B.2.β U).hom) (id_whiskerRight (X ⊗ Y) U)).trans
      (Category.id_comp _)).trans (e.trans
        ((Category.comp_id _).symm.trans (congrArg ((A.2.β U).hom ≫ ·)
          (MonoidalCategory.whiskerLeft_id U (X ⊗ Y)).symm)))
  exact ⟨@Center.isoMk _ _ _ A B ⟨𝟙 (X ⊗ Y), comm⟩ hf⟩

end Values

section Presentations

variable {k : Type w} [Field k] {C : Type (max u v)} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C]

/-- Property. The functor `G` is an equivalence exactly when `(X, Y) ↦ (X ⊗ Y, σ)` is itself a
Deligne tensor product. -/
theorem isEquivalence_iff_isDeligneTensorProduct {P : Type (max u v)} [Category.{v} P]
    [Preadditive P] [Linear k P] {T : C ⥤ C ⥤ P} {G : P ⥤ DrinfeldCenter C}
    (h : IsFactorizationFunctor k T G) :
    G.IsEquivalence ↔ IsDeligneTensorProduct k (factorizationBifunctor C) := by
  have hG : IsRightExactLinear k G := ⟨h.additive, h.linear, h.preservesFiniteColimits⟩
  obtain ⟨e⟩ := h.nonempty_iso
  rw [← DeligneTensorSanity.postcomp_iff_isEquivalence h.isDeligneTensorProduct G hG]
  exact ⟨fun h' => h'.of_iso e, fun h' => h'.of_iso e.symm⟩

/-- Property. `C` is factorizable exactly when `(X, Y) ↦ (X ⊗ Y, σ)` is a Deligne tensor
product. -/
theorem isFactorizable_iff_isDeligneTensorProduct :
    IsFactorizable k C ↔ IsDeligneTensorProduct k (factorizationBifunctor C) := by
  constructor
  · rintro ⟨P, _, _, _, T, G, h, hG⟩
    exact (isEquivalence_iff_isDeligneTensorProduct h).1 hG
  · intro h
    exact ⟨DrinfeldCenter C, _, _, _, factorizationBifunctor C, 𝟭 _,
      ⟨h, inferInstance, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩, inferInstance⟩

/-- Property. Factorizability does not depend on the presentation of `C ⊠ C^rev`. -/
theorem isEquivalence_iff_isFactorizable {P : Type (max u v)} [Category.{v} P]
    [Preadditive P] [Linear k P] {T : C ⥤ C ⥤ P} {G : P ⥤ DrinfeldCenter C}
    (h : IsFactorizationFunctor k T G) : G.IsEquivalence ↔ IsFactorizable k C :=
  (isEquivalence_iff_isDeligneTensorProduct h).trans
    isFactorizable_iff_isDeligneTensorProduct.symm

end Presentations

section Vect

variable (k : Type w) [Field k]

/-- Example. For finite-dimensional vector spaces, `X ↦ X` with its braiding is the functor
`Vect ⊠ Vect^rev ⥤ Z(Vect)`. -/
theorem isFactorizationFunctor_fgModuleCat :
    IsFactorizationFunctor k (Functor.curry.obj (tensor (FGModuleCat.{w} k)))
      (DrinfeldCenter.ofBraided (FGModuleCat.{w} k)) := by
  have : (DrinfeldCenter.ofBraided (FGModuleCat.{w} k)).IsEquivalence :=
    isEquivalence_ofBraided (unitDetects_fgModuleCat k)
  refine ⟨DeligneTensorSanity.isDeligneTensorProduct_tensor_fgModuleCat k,
    ⟨fun {_ _ f g} => rfl⟩, ⟨fun {_ _} f r => rfl⟩,
    PreservesFiniteColimits.mk fun J _ _ => inferInstance, ?_⟩
  have comm : ∀ (A B : Center (FGModuleCat.{w} k)) (f : A.1 ⟶ B.1) (U : FGModuleCat.{w} k),
      f ▷ U ≫ (B.2.β U).hom = (A.2.β U).hom ≫ U ◁ f := fun A B f U => by
    rw [halfBraiding_hom_eq_braiding (unitDetects_fgModuleCat k),
      halfBraiding_hom_eq_braiding (unitDetects_fgModuleCat k)]
    exact BraidedCategory.braiding_naturality_left f U
  let mk : ∀ (A B : Center (FGModuleCat.{w} k)), (A.1 = B.1) → (A ≅ B) := fun A B h =>
    @Center.isoMk _ _ _ A B ⟨eqToHom h, comm A B _⟩ (inferInstanceAs (IsIso (eqToHom h)))
  refine ⟨NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => mk _ _ rfl) ?_) ?_⟩
  · intro Y Y' g
    apply Center.Hom.ext
    change X ◁ g ≫ 𝟙 _ = 𝟙 _ ≫ X ◁ g
    simp
  · intro X X' f
    ext Y
    apply Center.Hom.ext
    change f ▷ Y ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ Y
    simp

/-- Example. Finite-dimensional vector spaces are factorizable. -/
theorem isFactorizable_fgModuleCat : IsFactorizable k (FGModuleCat.{w} k) :=
  ⟨FGModuleCat.{w} k, _, _, _, _, _, isFactorizationFunctor_fgModuleCat k,
    isEquivalence_ofBraided (unitDetects_fgModuleCat k)⟩

/-- Property. For rational vector spaces every functor `Vect ⊠ Vect^rev ⥤ Z(Vect)` with the
prescribed values is an equivalence. -/
theorem isEquivalence_of_isFactorizationFunctor_rat
    (G : FGModuleCat.{0} ℚ ⥤ DrinfeldCenter (FGModuleCat.{0} ℚ))
    (h : IsFactorizationFunctor ℚ (curriedTensor (FGModuleCat.{0} ℚ)) G) :
    G.IsEquivalence :=
  (isEquivalence_iff_isFactorizable h).2 (isFactorizable_fgModuleCat ℚ)

end Vect

section ToricCode

open VecG groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

/-- Value (toric code, where the double braidings are not trivial). The half-braiding of the
value at `(X, Y)` is `σ`. -/
theorem halfBraiding_factorizationBifunctor_toric (X Y W : VecG ℚ (toCocycle (toricCocycle ℚ))) :
    (DrinfeldCenter.halfBraiding
        (((factorizationBifunctor (VecG ℚ (toCocycle (toricCocycle ℚ)))).obj X).obj Y) W).hom =
      (α_ X Y W).hom ≫ X ◁ (β_ W Y).inv ≫ (α_ X W Y).inv ≫ (β_ X W).hom ▷ Y ≫
        (α_ W X Y).hom :=
  halfBraiding_factorizationBifunctor X Y W

end ToricCode

section Pointed

open VecG groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

/-- Example. The toric code over `ℂ`, whose braiding is not symmetric, is factorizable. -/
theorem isFactorizable_toric : IsFactorizable ℂ (VecG ℂ (toCocycle (toricCocycle ℂ))) :=
  VecG.isFactorizable_toric

/-- Value. Graded vector spaces over an algebraically closed field are factorizable exactly when
the pairing `c(g, h) c(h, g)` is non-degenerate. -/
theorem isFactorizable_pointed_iff {k : Type} [Field k] [IsAlgClosed k] {G : Type} [CommGroup G]
    [Finite G] (ζ : mulAbelianCocycles₃ G kˣ) :
    IsFactorizable k (VecG k (toCocycle ζ)) ↔
      ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 :=
  VecG.isFactorizable_iff_nondegenerate ζ

/-- Non-example. Super vector spaces over `ℂ` are not factorizable, as the odd line pairs trivially
with every line. -/
theorem not_isFactorizable_sVec_complex :
    ¬ IsFactorizable ℂ (VecG ℂ (toCocycle (sVecCocycle ℂ))) := fun h =>
  absurd ((VecG.isFactorizable_iff_nondegenerate _).1 h (Multiplicative.ofAdd 1)
    fun g => sVecCocycle_pairing _ g) (by decide)

/-- Example. In the toric code `(X, Y) ↦ (X ⊗ Y, σ)` is itself a presentation of `C ⊠ C^rev`, on
which the functor to the centre is the identity. -/
theorem isFactorizationFunctor_toric :
    IsFactorizationFunctor ℂ (factorizationBifunctor (VecG ℂ (toCocycle (toricCocycle ℂ))))
      (𝟭 (DrinfeldCenter (VecG ℂ (toCocycle (toricCocycle ℂ))))) :=
  ⟨isFactorizable_iff_isDeligneTensorProduct.1 VecG.isFactorizable_toric, inferInstance,
    inferInstance, inferInstance, ⟨Iso.refl _⟩⟩

/-- Non-example. In the toric code the identity is not the functor for the presentation with
the two variables exchanged. -/
theorem not_isFactorizationFunctor_toric_flip :
    ¬ IsFactorizationFunctor ℂ
      (factorizationBifunctor (VecG ℂ (toCocycle (toricCocycle ℂ)))).flip
      (𝟭 (DrinfeldCenter (VecG ℂ (toCocycle (toricCocycle ℂ))))) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_iso
  exact VecG.not_nonempty_iso_toric (g := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
    (by decide) ⟨((e.app (𝟙_ _)).app (single ℂ _ _))⟩

end Pointed

section SuperVectorSpaces

open VecG groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

/-- The functor that forgets the degrees. -/
def forgetDegrees : VecG ℚ (toCocycle (sVecCocycle ℚ)) ⥤ VecG ℚ (toCocycle (sVecCocycle ℚ)) where
  obj X := Obj.of ℚ _ X.ι fun _ => 1
  map {X Y} f := ofMat (X := Obj.of ℚ _ X.ι fun _ => 1) (Y := Obj.of ℚ _ Y.ι fun _ => 1)
    (Matrix.of fun i j => mat f i j) (fun _ _ h => absurd rfl h)
  map_id _ := hom_ext fun _ _ => rfl
  map_comp f g := by
    apply hom_ext
    intro i j
    rw [mat_comp_apply]
    exact mat_comp_apply f g i j

instance : forgetDegrees.Additive where
  map_add {_ _ _ _} := hom_ext fun _ _ => rfl

instance : forgetDegrees.Linear ℚ where
  map_smul _ _ := hom_ext fun _ _ => rfl

/-- Non-example. Super vector spaces are not factorizable: `(X, Y) ↦ X ⊗ Y`, with the degrees
of `Y` forgotten, is bilinear and separates `(o, o)` from `(1, 1)`, which the functor to the
centre does not. -/
theorem not_isFactorizable_sVec : ¬ IsFactorizable ℚ (VecG ℚ (toCocycle (sVecCocycle ℚ))) := by
  intro hfac
  have h := isFactorizable_iff_isDeligneTensorProduct.1 hfac
  let e := single ℚ (toCocycle (sVecCocycle ℚ)) 1
  let o := single ℚ (toCocycle (sVecCocycle ℚ)) (Multiplicative.ofAdd 1)
  have hD : IsRightExactLinear ℚ forgetDegrees :=
    ⟨inferInstance, inferInstance,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℚ forgetDegrees⟩
  let H := curriedTensor (VecG ℚ (toCocycle (sVecCocycle ℚ))) ⋙
    (Functor.whiskeringLeft _ _ _).obj forgetDegrees
  have hT := isRightExactBilinear_curriedTensor_of_rigid ℚ (VecG ℚ (toCocycle (sVecCocycle ℚ)))
    ⟨inferInstance⟩
  have hH : IsRightExactBilinear ℚ H :=
    ⟨fun X => hD.comp (hT.1 X), fun Y => hT.2 (forgetDegrees.obj Y)⟩
  let : Abelian (VecG ℚ (toCocycle (sVecCocycle ℚ))) := IsLocallyFinite.toAbelian ℚ _
  obtain ⟨G, -, ⟨i⟩⟩ := DeligneTensorSanity.exists_factorization h H hH
  have hsym : ∀ Y W : VecG ℚ (toCocycle (sVecCocycle ℚ)), (β_ W Y).inv = (β_ Y W).hom :=
    fun Y W => by
    rw [← cancel_epi (β_ W Y).hom, Iso.hom_inv_id,
      double_braiding_eq_id _ (fun g h => sVecCocycle_pairing g h)]
  obtain ⟨a⟩ := nonempty_iso_ofBraided_of_symmetric o o (hsym o)
  obtain ⟨b⟩ := nonempty_iso_ofBraided_of_symmetric e e (hsym e)
  let m : o ⊗ o ≅ e ⊗ e :=
    monoIso (X := o ⊗ o) (Y := e ⊗ e) (Equiv.refl _)
      (fun _ => show (1 * 1 : Multiplicative (ZMod 2)) =
        Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 by decide) (fun _ => 1)
  let z := a ≪≫ (DrinfeldCenter.ofBraided (VecG ℚ (mulAbelianCocycles₃.toCocycle
      (sVecCocycle ℚ)))).mapIso m ≪≫ b.symm
  let w : (H.obj o).obj o ≅ (H.obj e).obj e :=
    ((i.app o).app o).symm ≪≫ G.mapIso z ≪≫ (i.app e).app e
  obtain ⟨x, hx⟩ := exists_deg_eq_of_iso w ((PUnit.unit, PUnit.unit) : PUnit × PUnit)
  change (Multiplicative.ofAdd 1 * 1 : Multiplicative (ZMod 2)) = 1 * 1 at hx
  exact absurd hx (by decide)

end SuperVectorSpaces

end FactorizableSanity

end TensorCat
