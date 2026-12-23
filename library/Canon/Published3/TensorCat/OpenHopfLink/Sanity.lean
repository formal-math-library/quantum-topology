/-
Tests for the open Hopf link and its scalar.
-/
import Canon.Lemmas.ModifiedTrace.Encircle
import Canon.Lemmas.ModifiedTrace.VecValues
import Canon.Lemmas.Pivotal.LeftLoop
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.RelativeModular.Pointed
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Published3.TensorCat.OpenHopfLink
import Canon.TensorCat.Modular

/-!
# Tests for the open Hopf link

The open Hopf link is natural in the strand, multiplicative in the circle, has the entry of the
S-matrix as trace and the dimension of the circle as value on the unit object. Its scalar is the
quotient of the S-matrix entry by the dimension. The values are computed for vector spaces and for
the pointed braided category of the bicharacter `2 ^ (x y)` on `ℤ/3`.
-/

namespace Published3.OpenHopfLink.Sanity

open CategoryTheory MonoidalCategory TensorCat

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- Property. The open Hopf link is an endomorphism of the identity functor. -/
theorem openHopfLink_naturality (θ : 𝟭 C ≅ 𝟭 C) (Y : C) {V W : C} (f : V ⟶ W) :
    f ≫ openHopfLink θ Y W = openHopfLink θ Y V ≫ f := by
  have h := ModifiedTrace.comp_rightPartialTrace_braiding_hom θ Y f (𝟙 Y)
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  exact h

/-- Property. A circle coloured `Y ⊗ Z` is a circle coloured `Z` followed by a circle
coloured `Y`. -/
theorem openHopfLink_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (Y Z X : C) :
    openHopfLink θ (Y ⊗ Z) X = openHopfLink θ Z X ≫ openHopfLink θ Y X :=
  encircle_tensor_twistedPairing hθ Y Z X

/-- Property. The trace of the open Hopf link is the entry of the S-matrix. -/
theorem ribbonTrace_openHopfLink {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (Y X : C) :
    ribbonTrace θ (openHopfLink θ Y X) = sPairing θ X Y :=
  (sPairing_eq_ribbonTrace_encircle hθ X Y).symm

/-- Value. On the unit object the circle is the dimension of its colour. -/
theorem openHopfLink_tensorUnit (θ : 𝟭 C ≅ 𝟭 C) (Y : C) :
    openHopfLink θ Y (𝟙_ C) = ribbonDim θ Y := by
  let _ := twistedPairing θ Y
  have h1 : Pivotal.monodromy (𝟙_ C) Y = 𝟙 (𝟙_ C ⊗ Y) := by simp [Pivotal.monodromy]
  have h2 := Pivotal.encircle_of_monodromy_eq_id Y Yᘁ h1
  rw [ribbonDim, ribbonTrace_eq_rightTrace]
  refine Eq.trans h2 ?_
  simp [← unitors_equal, ← unitors_inv_equal]

end General

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Property. On a simple object `X` the function `h_X` is multiplicative. -/
theorem openHopfScalar_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (Y Z : C) {X : C} (h0 : 𝟙 X ≠ 0)
    (hX : ModifiedTrace.IsSimple k X) :
    openHopfScalar k θ (Y ⊗ Z) X = openHopfScalar k θ Y X * openHopfScalar k θ Z X := by
  obtain ⟨a, ha⟩ := hX.2 (openHopfLink θ Y X)
  obtain ⟨b, hb⟩ := hX.2 (openHopfLink θ Z X)
  dsimp only at ha hb
  rw [openHopfScalar, openHopfScalar, openHopfScalar, openHopfLink_tensor hθ, ← ha, ← hb,
    Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, endScalar_smul_id k h0,
    endScalar_smul_id k h0, endScalar_smul_id k h0, mul_comm]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Characterisation. On a simple object `X` the dimension of `X` times `h_X(Y)` is the entry
`s_{X,Y}` of the S-matrix. -/
theorem openHopfScalar_smul_ribbonDim {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (Y : C) {X : C}
    (hX : ModifiedTrace.IsSimple k X) :
    openHopfScalar k θ Y X • ribbonDim θ X = sPairing θ X Y := by
  rw [← ribbonTrace_openHopfLink hθ Y X, ribbonDim, ← ribbonTrace_smul, openHopfScalar,
    endScalar_smul_self k (hX.2 _)]

end Linear

section VectorSpaces

variable {K : Type u} [Field K]

/-- Value. In vector spaces, a circle coloured `Y` acts on every space by the dimension
of `Y`. -/
theorem openHopfLink_vect (Y X : FGModuleCat.{u} K) :
    openHopfLink (Iso.refl (𝟭 (FGModuleCat.{u} K))) Y X = (Module.finrank K Y : K) • 𝟙 X := by
  have h := ModifiedTrace.fgModuleCat_rightPartialTrace_tensorHom K (𝟙 X) (𝟙 Y)
  rw [ModifiedTrace.fgModuleCatTrace_id, id_tensorHom_id] at h
  rw [← h, ← SymmetricCategory.symmetry X Y]
  rfl

/-- Value. In vector spaces `h_X(Y)` is the dimension of `Y` for every `X ≠ 0`. -/
theorem openHopfScalar_vect (Y : FGModuleCat.{u} K) {X : FGModuleCat.{u} K} (hX : 𝟙 X ≠ 0) :
    openHopfScalar K (Iso.refl (𝟭 (FGModuleCat.{u} K))) Y X = (Module.finrank K Y : K) := by
  rw [openHopfScalar, openHopfLink_vect, endScalar_smul_id K hX]

/-- Value. A circle coloured by the plane acts on a space of dimension `3` by `2`. -/
theorem openHopfScalar_plane :
    openHopfScalar ℚ (Iso.refl (𝟭 (FGModuleCat ℚ))) (FGModuleCat.of ℚ (Fin 2 → ℚ))
      (FGModuleCat.of ℚ (Fin 3 → ℚ)) = 2 := by
  rw [openHopfScalar_vect]
  · simp
  · intro h
    have h' := congrArg (fun f => f.hom.hom (fun _ => 1) 0) h
    exact one_ne_zero h'

end VectorSpaces

section Pointed

/-- Value. In a pointed braided category with the twist of its quadratic form, the circle `y`
around the strand `x` is the square of the braiding, `b(x, y) b(y, x)`. -/
theorem scalar_openHopfLink {A : Type u} {R : Type v} [AddCommGroup A] [CommRing R]
    {b : Bicharacter A R} (y x : Pointed b) :
    Pointed.scalar (openHopfLink (Pointed.quadraticTwist b) y x) =
      b.toFun x.deg y.deg * b.toFun y.deg x.deg := by
  refine (Pointed.scalar_rightPartialTrace_quadraticTwist y _).trans ?_
  simp

/-- Value. For the bicharacter `2 ^ (x y)` on `ℤ/3`, with values in `ℤ/7`, the circle of degree
`1` acts on the strand of degree `1` by `4`. -/
theorem scalar_openHopfLink_one :
    Pointed.scalar (openHopfLink (Pointed.quadraticTwist Pointed.bicharThree) ⟨1⟩ ⟨1⟩) = 4 := by
  rw [scalar_openHopfLink]
  decide

end Pointed

end Published3.OpenHopfLink.Sanity
