/-
Points of tensor categories in a labelled monoidal category.
-/
import Canon.BraidedDualizability.Base.Proofs.ExternalProduct
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Fixed
import Canon.Lemmas.PrTensor.ExternalProductRegular
import Canon.Lemmas.PrTensor.RigidTensClosure

/-!
# Points of tensor categories

In a monoidal category labelled by tensor categories and bimodule categories, the point of a
tensor category is the label of its regular bimodule category restricted to vector spaces. An
isomorphism of labels that keeps points is the label of a bimodule category equivalent to the
regular one on carriers. Products keep points once a fixed scalar is moved into the comparison.

* `BraidedDualizability.TensBridge.LabelData.point`: the point.
* `BraidedDualizability.TensBridge.LabelData.exists_rigid_of_point`: labels that keep points.
* `BraidedDualizability.TensBridge.LabelData.pointedProduct`: the normalised comparison of a
  product, which keeps points (`point_comp_pointedProduct`).
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k] {H : Type v} [Category.{v} H] [MonoidalCategory H]

/-- A scalar of a monoidal category acting on an object from the left. -/
def scalarAction (s : 𝟙_ H ≅ 𝟙_ H) (y : H) : y ≅ y :=
  (λ_ y).symm ≪≫ whiskerRightIso s y ≪≫ λ_ y

/-- Scalars commute with all morphisms. -/
theorem scalarAction_natural (s : 𝟙_ H ≅ 𝟙_ H) {y y' : H} (f : y ⟶ y') :
    f ≫ (scalarAction s y').hom = (scalarAction s y).hom ≫ f := by
  simp only [scalarAction, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- A scalar acting on a point precedes it. -/
theorem point_comp_scalarAction (s : 𝟙_ H ≅ 𝟙_ H) {y : H} (p : 𝟙_ H ⟶ y) :
    p ≫ (scalarAction s y).hom = s.hom ≫ p :=
  point_scalar s.hom p

/-- A scalar acts on the unit as itself. -/
theorem scalarAction_unit (s : 𝟙_ H ≅ 𝟙_ H) : (scalarAction s (𝟙_ H)).hom = s.hom := by
  simpa using point_comp_scalarAction s (𝟙 (𝟙_ H))

namespace LabelData

variable (L : LabelData k H)

/-- A chosen monoidal functor from vector spaces to a tensor category. -/
def vectFunctor (C : TensCat k) : (BrTensCat.vect k).toTensCat.carrier ⥤ C.carrier :=
  (exists_monoidal_vectFunctor C).choose

/-- The chosen functor from vector spaces is monoidal. -/
instance vectFunctorMonoidal (C : TensCat k) : (vectFunctor C).Monoidal :=
  (exists_monoidal_vectFunctor C).choose_spec.choose

theorem isCocontinuousLinear_vectFunctor (C : TensCat k) :
    IsCocontinuousLinear k (vectFunctor C) :=
  (exists_monoidal_vectFunctor C).choose_spec.choose_spec

/-- The point of a tensor category. -/
def point (C : TensCat k) : 𝟙_ H ⟶ L.obj C :=
  L.unitIso.hom ≫ L.functorHom (vectFunctor C) (isCocontinuousLinear_vectFunctor C)

/-- Every monoidal functor from vector spaces gives the point. -/
theorem unitIso_comp_functorHom {C : TensCat k}
    (G : (BrTensCat.vect k).toTensCat.carrier ⥤ C.carrier) [G.Monoidal]
    (hG : IsCocontinuousLinear k G) : L.unitIso.hom ≫ L.functorHom G hG = L.point C := by
  let mG : @Functor.Monoidal (ModuleCat.{u} k) (ModuleCat.moduleCategory k)
      ModuleCat.monoidalCategory C.carrier _ _ G := ‹G.Monoidal›
  let mu : @Functor.Monoidal (ModuleCat.{u} k) (ModuleCat.moduleCategory k)
      ModuleCat.monoidalCategory C.carrier _ _ (vectFunctor C) := vectFunctorMonoidal C
  obtain ⟨φ, hφ⟩ := @exists_iso_isMonoidal_of_vect k _ C G (vectFunctor C) mG mu hG
    (isCocontinuousLinear_vectFunctor C)
  let ψ : G ≅ vectFunctor C := φ
  have : NatTrans.IsMonoidal ψ.hom := hφ
  exact congrArg _ ((L.hom_eq_iff _ _).2 (nonempty_equivalence_restrictLeft
    (M := BimodCatB.regular C) (N := BimodCatB.regular C) (F := G) (F' := vectFunctor C)
    (hF := hG) (hF' := isCocontinuousLinear_vectFunctor C) ψ ⟨Bicategory.Equivalence.id _⟩))

/-- The point of the vector spaces is the identification with the unit. -/
theorem point_vect : L.point (BrTensCat.vect k).toTensCat = L.unitIso.hom := by
  rw [← L.unitIso_comp_functorHom (𝟭 (BrTensCat.vect k).toTensCat.carrier)
    (isCocontinuousLinear_id k), functorHom, L.hom_restrictLeft_id, L.hom_regular,
    Category.comp_id]

/-- A morphism of labels between cp-rigid tensor categories that keeps points is the label of a
bimodule category with enough compact projectives. -/
theorem exists_rigid_of_point {C D : TensCat k} (hC : IsCpRigid k C.carrier)
    (hD : IsCpRigid k D.carrier) {d : L.obj C ⟶ L.obj D} (h : L.point C ≫ d = L.point D) :
    ∃ N : BimodCatB C D, IsRigidTensOneCell N ∧ L.hom N = d := by
  obtain ⟨N, rfl⟩ := L.hom_surjective d
  refine ⟨N, ⟨hC, hD, ?_⟩, rfl⟩
  obtain ⟨c⟩ := nonempty_composite_restrictLeft_regular (F := vectFunctor C)
    (hF := isCocontinuousLinear_vectFunctor C) N
  rw [point, point, Category.assoc, cancel_epi, functorHom, ← L.hom_composite c,
    eq_comm, L.hom_eq_iff] at h
  obtain ⟨e⟩ := h
  exact hasEnoughCompactProjectives_of_equivalence
    (M := restrictLeft (vectFunctor D) (isCocontinuousLinear_vectFunctor D) (BimodCatB.regular D))
    (N := restrictLeft (vectFunctor C) (isCocontinuousLinear_vectFunctor C) N)
    e hD.hasEnoughCompactProjectives

/-- The product of two points. -/
def tensorPoint {x y : H} (p : 𝟙_ H ⟶ x) (q : 𝟙_ H ⟶ y) : 𝟙_ H ⟶ x ⊗ y :=
  (λ_ (𝟙_ H)).inv ≫ (p ⊗ₘ q)

/-- A chosen product of the vector spaces with themselves. -/
def vectProduct : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
    (BrTensCat.vect k).toTensCat :=
  (exists_leftUnitProduct (BrTensCat.vect k).toTensCat).choose

/-- The scalar between the comparison of vector spaces and the unitor. -/
def unitScalar : 𝟙_ H ≅ 𝟙_ H :=
  (λ_ (𝟙_ H)).symm ≪≫ tensorIso L.unitIso L.unitIso ≪≫ L.prodIso vectProduct ≪≫ L.unitIso.symm

/-- The product of points is the point of the product, up to the scalar. -/
theorem tensorPoint_comp_prodIso {C D E : TensCat k} (P : TensCat.Product C D E) :
    tensorPoint (L.point C) (L.point D) ≫ (L.prodIso P).hom = L.unitScalar.hom ≫ L.point E := by
  obtain ⟨G, _, i, hG, _⟩ := exists_productFunctor vectProduct P (vectFunctor C)
    (isCocontinuousLinear_vectFunctor C) (vectFunctor D) (isCocontinuousLinear_vectFunctor D)
  obtain ⟨e⟩ := nonempty_externalProduct_restrictLeft (BimodCatB.ExternalProduct.regular P)
    vectProduct (F₁ := vectFunctor C) (isCocontinuousLinear_vectFunctor C) (F₂ := vectFunctor D)
    (isCocontinuousLinear_vectFunctor D) hG i
  rw [← L.unitIso_comp_functorHom G hG, tensorPoint, point, point,
    ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
  erw [L.prodIso_natural e]
  simp [unitScalar]

/-- The comparison of a product, changed by the scalar so that it keeps points. -/
def pointedProduct {C D E : TensCat k} (P : TensCat.Product C D E) :
    L.obj E ≅ L.obj C ⊗ L.obj D :=
  scalarAction L.unitScalar (L.obj E) ≪≫ (L.prodIso P).symm

/-- The normalised comparison keeps points. -/
theorem point_comp_pointedProduct {C D E : TensCat k} (P : TensCat.Product C D E) :
    L.point E ≫ (L.pointedProduct P).hom = tensorPoint (L.point C) (L.point D) := by
  rw [pointedProduct, Iso.trans_hom, ← Category.assoc, point_comp_scalarAction,
    ← L.tensorPoint_comp_prodIso P]
  simp

/-- The normalised comparisons are natural in external products. -/
theorem pointedProduct_natural {A₁ A₂ A B₁ B₂ B : TensCat k} {M : BimodCatB A₁ B₁}
    {N : BimodCatB A₂ B₂} {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B}
    {Q : BimodCatB A B} (e : BimodCatB.ExternalProduct M N TA TB Q) :
    (L.pointedProduct TA).hom ≫ (L.hom M ⊗ₘ L.hom N) = L.hom Q ≫ (L.pointedProduct TB).hom := by
  have h : (L.prodIso TA).inv ≫ (L.hom M ⊗ₘ L.hom N) = L.hom Q ≫ (L.prodIso TB).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← L.prodIso_natural e]
    simp
  simp only [pointedProduct, Iso.trans_hom, Iso.symm_hom, Category.assoc, h]
  rw [← reassoc_of% scalarAction_natural L.unitScalar (L.hom Q)]

end LabelData

end BraidedDualizability.TensBridge

end
