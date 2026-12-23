import Canon.Bordism.BordismBicatCells
import Canon.Bordism.SignatureGluing.Sanity
import Canon.CategoryTheory.Bicategory.Linear.ClosedValue.Sanity
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory.Sanity
import Canon.Lemmas.Bordism.StrictMaps.Homomorphism
import Canon.Lemmas.FurtherTheory.SignatureCircle.CircleExists
import Canon.Lemmas.FurtherTheory.SignatureGluing.Existence
import Canon.Lemmas.Links3.Bordism.ClosedTwoBordism
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.SphereNeg
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.VectorSpaces
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.ReshetikhinTuraev.ExtendedTheory.Sanity
import Canon.ReshetikhinTuraev.ExtendedTheory.Signature
import Canon.ReshetikhinTuraev.PairInvariant

/-!
# Tests for the extended Reshetikhin–Turaev theory on manifolds with bounding manifolds

* The twist of the category of the circle is balanced, and the theory determines the category up
  to ribbon equivalence.
* The semion category has the two roots `√2` and `-√2`; the category of fermions has none.
* The vectors of a sphere form a line, those of a torus have as dimension the number of simple
  objects, whatever the bounding 3-manifolds.
* The number of a closed 3-manifold with a bounding 4-manifold is the invariant of the pair.  The
  signature of the bounding 4-manifold can be any integer, so a theory which forgets the bounding
  manifolds has `Δ = D`; that of the semion does not forget them.
* If the circle exists, the constant theory is the theory of the category of vector spaces.
* After the homomorphism which forgets the bounding manifolds, the oriented theory of a category
  without anomaly has the values of the extended theory on closed surfaces and 3-manifolds.
-/

namespace ReshetikhinTuraev.SignatureTheorySanity

open CategoryTheory Bicategory MonoidalCategory BordismB IsSignatureExtendedTheory
open scoped Manifold ContDiff

universe w₂ v₂ u₂ w₁ v₁ u₁ w v u v' u'

/-- The closed 3-manifolds with bounding 4-manifolds. -/
abbrev ClosedPair (B : Bordism.ComponentwiseSignatureBordismBicategory) :=
  CSig.TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
    (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))

/-- The 2-cell of a closed 3-manifold with a bounding 4-manifold. -/
abbrev ClosedPair.cell {B : Bordism.ComponentwiseSignatureBordismBicategory} (W : ClosedPair B) :
    𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit :=
  B.hom₂.symm (CSig.TwoClass.mk W)

/-- `F` is the strict homomorphism which forgets the bounding manifolds. -/
def IsForget {B : Bordism.ComponentwiseSignatureBordismBicategory}
    (F : SymmetricMonoidalHomomorphism B.toSymMonBicat (BordismBicat 1)) : Prop :=
  F.IsStrict ∧ F.toPrelaxFunctorStruct =
    { obj := fun a => (B.obj a).manifold
      map := fun f => (B.hom f).bordism
      map₂ := fun η => (B.hom₂ η).bordismClass }

/-- The homomorphism which forgets the bounding manifolds exists. -/
theorem exists_isForget (B : Bordism.ComponentwiseSignatureBordismBicategory) :
    ∃ F : SymmetricMonoidalHomomorphism B.toSymMonBicat (BordismBicat 1), IsForget F :=
  StrictMaps.exists_isStrict B.cells

theorem IsForget.map₂_eq {B : Bordism.ComponentwiseSignatureBordismBicategory}
    {F : SymmetricMonoidalHomomorphism B.toSymMonBicat (BordismBicat 1)} (hF : IsForget F)
    {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} {η η' : f ⟶ g}
    (h : (B.hom₂ η).bordismClass = (B.hom₂ η').bordismClass) : F.map₂ η = F.map₂ η' := by
  have key : ∀ P : PrelaxFunctorStruct _ _, F.toPrelaxFunctorStruct = P →
      P.map₂ η = P.map₂ η' → F.map₂ η = F.map₂ η' := by
    rintro _ rfl h
    exact h
  exact key _ hF.2 h

section

variable {k : Type w} [Field k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v', u'} k}
  {B : Bordism.ComponentwiseSignatureBordismBicategory}
  {Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat}
  {A : Type u'} [Category.{v'} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] {θ : 𝟭 A ≅ 𝟭 A} {D : k}

/-! ### The circle -/

/-- The twist of the theory is balanced. -/
theorem twist_tensor (h : IsSignatureExtendedTheory A θ D Z) (X Y : A) :
    θ.hom.app (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) := by
  obtain ⟨P, hP⟩ := h.2.1.1
  exact FinSemisimpleLinCat.PseudomonoidCategorySanity.app_tensor_of_isBalancedCategoryOfImage V
    (h.2.1.2 P hP) X Y

omit [RightRigidCategory A] in
/-- Multiplication by a scalar other than one is not the twist of the circle category. -/
theorem not_circleClause_smulAut [MonoidalPreadditive A] [MonoidalLinear k A]
    (h1 : 𝟙 (𝟙_ A) ≠ 0) {u : kˣ} (hu : u ≠ 1) :
    ¬ CircleClause A (TensorCat.smulAut k A u) Z := fun ⟨⟨P, hP⟩, h⟩ =>
  FinSemisimpleLinCat.PseudomonoidCategorySanity.not_isBalancedCategoryOfImage_smulAut V h1 hu
    (h P hP)

/-- Two categories with the same theory are ribbon equivalent. -/
theorem isRibbonEquivalent {A' : Type u'} [Category.{v'} A'] [Preadditive A'] [Linear k A']
    [MonoidalCategory A'] [BraidedCategory A'] [RightRigidCategory A'] {θ' : 𝟭 A' ≅ 𝟭 A'}
    {D' : k} (h : IsSignatureExtendedTheory A θ D Z) (h' : IsSignatureExtendedTheory A' θ' D' Z) :
    TensorCat.IsRibbonEquivalent k θ' θ := by
  obtain ⟨P, hP⟩ := h.2.1.1
  exact
    FinSemisimpleLinCat.PseudomonoidCategorySanity.isRibbonEquivalent_of_isBalancedCategoryOfImage
      V h'.1.1.1.2 (h.2.1.2 P hP) (h'.2.1.2 P hP)

/-! ### Surfaces -/

section Surfaces

variable {f : B.toSymMonBicat.monoidal.tensorUnit.unit ⟶
  B.toSymMonBicat.monoidal.tensorUnit.unit}

/-- The theory gives a sphere a line, whatever the bounding 3-manifold. -/
theorem finrank_sphere (h : IsSignatureExtendedTheory A θ D Z)
    (hf : Surface.IsOfType (B.hom f).bordism.carrier 0 0 0) :
    Module.finrank k (emptyGenerator Z ⟶ surfaceImage Z f) = 1 := by
  obtain ⟨_, _, hs⟩ := h.2.2.1
  have := h.1.1.1.1
  obtain ⟨e⟩ := hs f 0 hf
  rw [e.finrank_eq, finrank_stateSpace_zero]

/-- The theory gives a torus a space whose dimension is the number of simple objects of `A`. -/
theorem finrank_torus [IsAlgClosed k] (h : IsSignatureExtendedTheory A θ D Z)
    (hf : Surface.IsOfType (B.hom f).bordism.carrier 1 0 0) :
    Module.finrank k (emptyGenerator Z ⟶ surfaceImage Z f) = TensorCat.rank A := by
  obtain ⟨_, _, hs⟩ := h.2.2.1
  have := h.1.1.1.1
  obtain ⟨e⟩ := hs f 1 hf
  rw [e.finrank_eq, finrank_stateSpace_one]

end Surfaces

/-! ### Closed 3-manifolds -/

section Closed

variable {W : ClosedPair B} {s : ℤ}

/-- The number of the 3-sphere is `D⁻¹` if it bounds a 4-manifold of signature zero, and
`(D / Δ) ^ s * D⁻¹` if `s` is the signature with the opposite orientation. -/
theorem isClosedValue_sphere [IsAlgClosed k] [Fintype (TensorCat.SimpleClass A)]
    (h : IsSignatureExtendedTheory A θ D Z)
    (hW : Published3.IsClosedTwoBordism W.bordism (Manifold.sphereOrientation 3))
    (hs : Manifold.IsSignature 1 (-W.bounding.orientation) s) :
    FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor W.cell
      (signatureWeight k θ (fun a : TensorCat.SimpleClass A => a.out) D s * D⁻¹) := by
  have := h.1.1.1.1
  have := connectedSpace_sphere_three
  obtain ⟨-, -, ψ, hψ⟩ := hW
  have : ConnectedSpace W.bordism.carrier := ψ.symm.surjective.connectedSpace ψ.symm.continuous
  exact h.2.2.2 _ _ W s (B.hom₂.apply_symm_apply _).symm this hs _
    (((isInvariant_sphere k θ D h.1.1 isSimpleObject_of_simple_of_isAlgClosed
      h.1.2).of_diffeomorphic (Manifold.Orientation.diffeomorphic_neg_sphere (by norm_num) _)
        (by simp)).of_diffeomorphic
          ⟨ψ.symm, Manifold.Orientation.preserves_neg_neg_iff.2 hψ.diffeomorph_symm⟩ (by simp))

/-- The number of a connected closed 3-manifold with a bounding 4-manifold is the invariant of the
pair of the two, both with the opposite orientation. -/
theorem isClosedValue_of_isPairInvariant (h : IsSignatureExtendedTheory A θ D Z)
    [ConnectedSpace W.bordism.carrier] {j : W.bordism.carrier → W.bounding.carrier} {z : k}
    (hz : IsPairInvariant k θ D (-W.bordism.orientation) j (-W.bounding.orientation) z) :
    FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor W.cell z := by
  obtain ⟨-, s, τ, i, hs, hτ, rfl⟩ := hz
  exact h.2.2.2 i _ W s (B.hom₂.apply_symm_apply _).symm inferInstance hs τ hτ

/-! ### The anomaly -/

/-- **The weights.**  A bounding 4-manifold of a closed 3-manifold can have any signature. -/
theorem exists_isSignature (x : ClosedPair B) [Nonempty x.bordism.carrier] (n : ℤ) :
    ∃ y : ClosedPair B,
      y.bordism = x.bordism ∧ Manifold.IsSignature 1 y.bounding.orientation n := by
  obtain ⟨W, h, hn⟩ := FurtherTheory.SignatureGluing.exists_isSignature x
    (x.inclBordism (Classical.arbitrary _)) n
  let y : ClosedPair B := { x with bounding := W, componentwise := h }
  refine ⟨y, rfl, ?_⟩
  have hs := y.isSignature_weight ⊤
  have ht : y.bounding.partOver y.componentwise ⊤ = ⊤ :=
    y.bounding.eq_of_collar_mem_iff y.componentwise (y.bounding.isClosed_partOver y.componentwise ⊤)
      isClosed_univ fun p => iff_of_true
        ((y.bounding.collar_mem_partOver_iff y.componentwise ⊤ p).2 trivial) trivial
  rw [ht, show y.weight ⊤ = n from hn] at hs
  exact (BordismB.SignatureGluingSanity.isSignature_restrictOpens_top_iff _ n).1 hs

/-- **The anomaly.**  If the theory of `A` forgets the bounding manifolds, then the Gauss sum
`Δ = ∑ θ_i⁻¹ (dim V_i)²` is the root `D`. -/
theorem gaussSum_eq_of_comp [IsAlgClosed k]
    {F : SymmetricMonoidalHomomorphism B.toSymMonBicat (BordismBicat 1)} (hF : IsForget F)
    {Y : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    (h : SurgeryClause θ D (F.comp Y)) [ConnectedSpace W.bordism.carrier] {z : k} (hz₀ : z ≠ 0)
    (hz : IsInvariant k θ D W.bordism.carrier (-W.bordism.orientation) z)
    (hA : TensorCat.IsModular k θ) : TensorCat.gaussSum k θ (-1) = D := by
  have := hA.2.1
  have hfin := Fintype.ofFinite (TensorCat.SimpleClass A)
  have hg : TensorCat.gaussSum k θ (-1) ≠ 0 :=
    right_ne_zero_of_mul (hA.gaussSum_mul_gaussSum k ▸ hA.premodularDim_ne_zero k)
  have key (n : ℤ) : FinSemisimpleLinCat.IsClosedValue (F.comp Y).toPseudofunctor W.cell
      (signatureWeight k θ (fun a : TensorCat.SimpleClass A => a.out) D n * z) := by
    obtain ⟨y, hy, hn⟩ := exists_isSignature W (-n)
    have : ConnectedSpace y.bordism.carrier := by rwa [hy]
    have hz' : ∀ T : TwoBordism _ _, T = W.bordism →
        IsInvariant k θ D T.carrier (-T.orientation) z := by
      rintro _ rfl
      exact hz
    have h1 := h hfin y.cell y n (B.hom₂.apply_symm_apply _).symm this
      (neg_neg n ▸ hn.neg_orientation) z (hz' _ hy)
    have h2 : F.map₂ W.cell = F.map₂ y.cell := (hF.map₂_eq (by
      simp only [ClosedPair.cell, Equiv.apply_symm_apply]
      exact congrArg TwoBordism.Class.mk hy)).symm
    have h3 : (F.comp Y).map₂ W.cell = (F.comp Y).map₂ y.cell := congrArg (fun c => Y.map₂ c) h2
    unfold FinSemisimpleLinCat.IsClosedValue
    rw [h3]
    exact h1
  have h0 := (FinSemisimpleLinCat.existsUnique_isClosedValue_unit V (F.comp Y) _).unique (key 1)
    (key 0)
  have hΔ : braidClosureValue.gaussSumInv k θ (fun a : TensorCat.SimpleClass A => a.out) =
      TensorCat.gaussSum k θ (-1) := by
    rw [hA.1.gaussSum_eq_sum k]
    simp [braidClosureValue.gaussSumInv]
  rw [signatureWeight, signatureWeight, hΔ, zpow_one, zpow_zero] at h0
  exact ((mul_inv_eq_one₀ hg).1 (mul_right_cancel₀ hz₀ h0)).symm

end Closed

end

/-! ### The root of the dimension -/

open TensorCat (VecG) in
/-- The semion category, of dimension `2`, has the roots `√2` and `-√2`. -/
theorem rootClause_semion_iff (D : ℂ) :
    RootClause ℂ (VecG.twist VecG.semion) D ↔ D ^ 2 = 2 := by
  rw [RootClause, VecG.premodularDim_twist, and_iff_right VecG.isModular_semion]
  simp

open TensorCat (VecG) in
/-- The fermions form a category that is not modular, so they have no theory. -/
theorem not_rootClause_fermion (D : ℂ) : ¬ RootClause ℂ (VecG.twist VecG.fermion) D :=
  fun h => VecG.not_isModular_fermion h.1

/-! ### The semion, a category with an anomaly -/

open TensorCat (VecG) in
/-- **Non-example.**  The theory of the semion category does not forget the bounding manifolds, for
neither square root of its dimension. -/
theorem not_surgeryClause_semion {V : FinSemisimpleLinCat.DeligneSymMonBicat ℂ}
    {B : Bordism.ComponentwiseSignatureBordismBicategory}
    {F : SymmetricMonoidalHomomorphism B.toSymMonBicat (BordismBicat 1)} (hF : IsForget F)
    {Y : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    {W : ClosedPair B}
    (hW : Published3.IsClosedTwoBordism W.bordism (Manifold.sphereOrientation 3)) {D : ℂ}
    (hD : D ^ 2 = TensorCat.premodularDim ℂ (VecG.twist VecG.semion)) :
    ¬ SurgeryClause (VecG.twist VecG.semion) D (F.comp Y) := fun h => by
  have := connectedSpace_sphere_three
  obtain ⟨-, -, ψ, hψ⟩ := hW
  have : ConnectedSpace W.bordism.carrier := ψ.symm.surjective.connectedSpace ψ.symm.continuous
  have h2 : D ^ 2 = 2 := by
    rw [hD, VecG.premodularDim_twist]
    simp
  have h0 : D ≠ 0 := fun h0 => by simp [h0] at h2
  have := VecG.isModular_semion.1.1
  have h1 := gaussSum_eq_of_comp hF h (inv_ne_zero h0)
    (((isInvariant_sphere ℂ (VecG.twist VecG.semion) D VecG.isModular_semion
      isSimpleObject_of_simple_of_isAlgClosed hD).of_diffeomorphic
        (Manifold.Orientation.diffeomorphic_neg_sphere (by norm_num) _) (by simp)).of_diffeomorphic
          ⟨ψ.symm, Manifold.Orientation.preserves_neg_neg_iff.2 hψ.diffeomorph_symm⟩ (by simp))
    VecG.isModular_semion
  rw [ExtendedTheorySanity.gaussSum_semion.2] at h1
  rw [← h1] at h2
  have h3 := congrArg Complex.im h2
  simp [sq] at h3

/-! ### The constant theory, with the values of the category of vector spaces -/

section Constant

open ShortProofs.TuraevViroConstant
open BordismPresentation.DeligneUnit (one smul_id_one_bijective sumStructure)

variable (k : Type) [Field k] [IsAlgClosed k] {B : Bordism.ComponentwiseSignatureBordismBicategory}

/-- **Example.**  If the circle exists, the constant theory is the Reshetikhin–Turaev theory of the
category of finite-dimensional vector spaces, with the trivial twist and the root `1`. -/
theorem isSignatureExtendedTheory_constHom
    (hP : ∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P) :
    IsSignatureExtendedTheory (V := sumStructure.{0, 1} k) (FGModuleCat.{0} k) (Iso.refl _) 1
      (constHom k B.toSymMonBicat) := by
  have : TensorCat.IsFusion k (FGModuleCat.{0} k) := TensorCat.fgModuleCat_isFusion
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts k (FGModuleCat.{0} k)
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k (FGModuleCat.{0} k)
  refine ⟨⟨isModular_fgModuleCat_refl k, by rw [premodularDim_fgModuleCat_refl, one_pow]⟩,
    ⟨hP, fun P _ => isBalancedCategoryOfImage_constHom k P⟩,
    ⟨inferInstance, inferInstance, fun f g _ => ?_⟩, fun _ η _ s _ _ _ z hz => ?_⟩
  · obtain ⟨e⟩ := ExtendedTheorySanity.nonempty_equiv_stateSpace k g
    exact ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (one.{0, 1} k)))
      (smul_id_one_bijective.{0, 1} k)).symm.trans e⟩
  · have hΔ : braidClosureValue.gaussSumInv k (Iso.refl (𝟭 (FGModuleCat.{0} k)))
        (fun a : TensorCat.SimpleClass (FGModuleCat.{0} k) => a.out) = 1 := by
      rw [← TensorCat.fgModuleCat_gaussSum_refl k (-1),
        (isModular_fgModuleCat_refl k).1.gaussSum_eq_sum k]
      simp [braidClosureValue.gaussSumInv]
    rw [((isInvariant_fgModuleCat_one_iff k).1 hz).1, signatureWeight, hΔ, inv_one, one_mul,
      one_zpow, one_mul]
    exact fun x => (one_smul k (𝟙 _)).symm

/-- The circle exists where every closed oriented 3-manifold bounds and the signature determines
closed oriented 4-manifolds up to bordism, two classical theorems. -/
theorem isSignatureExtendedTheory_constHom_of_bordismGroups
    (h₃ : ∀ M : ClosedOrientedManifold 3, BordismGroup.mk M = 0)
    (h₄ : Function.Injective BordismPresentation.Signature.signatureHom) :
    IsSignatureExtendedTheory (V := sumStructure.{0, 1} k) (FGModuleCat.{0} k) (Iso.refl _) 1
      (constHom k B.toSymMonBicat) :=
  isSignatureExtendedTheory_constHom k
    (FurtherTheory.SignatureCircle.exists_isCirclePseudomonoid B h₃ h₄)

end Constant

/-! ### The oriented theory -/

section Oriented

variable {k : Type w} [Field k] {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v', u'} k}
  {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}
  {Z : SymmetricMonoidalHomomorphism N V.toSymMonBicat}

/-- The vectors of a closed surface at another copy of the empty manifold. -/
theorem nonempty_vectors_of_eq {e : N.carrier} (h : N.monoidal.tensorUnit.unit = e)
    {m : N.monoidal.tensorUnit.unit ⟶ e} (hm : m = eqToHom h) (f : e ⟶ e)
    (E : V.imageObj Z N.monoidal.tensorUnit.unit ⟶ V.imageObj Z e) (hE : E = Z.map m)
    (S : V.imageObj Z e ⟶ V.imageObj Z e) (hS : S = Z.map f) :
    ∃ f' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit, HEq f' f ∧
      Nonempty ((E.functor.obj (emptyGenerator Z) ⟶
        S.functor.obj (E.functor.obj (emptyGenerator Z))) ≃ₗ[k]
          (emptyGenerator Z ⟶ surfaceImage Z f')) := by
  subst h hm
  obtain rfl : S = surfaceFunctor Z f := hS
  let i : E ≅ 𝟙 (V.imageObj Z N.monoidal.tensorUnit.unit) :=
    eqToIso hE ≪≫ Z.mapId N.monoidal.tensorUnit.unit
  let j : E.functor.obj (emptyGenerator Z) ≅ emptyGenerator Z :=
    ⟨NatTrans.app i.hom _, NatTrans.app i.inv _, congrArg (NatTrans.app · _) i.hom_inv_id,
      congrArg (NatTrans.app · _) i.inv_hom_id⟩
  exact ⟨f, HEq.rfl, ⟨Linear.homCongr k j ((surfaceFunctor Z f).functor.mapIso j)⟩⟩

variable {F : SymmetricMonoidalHomomorphism M N}

/-- The vectors of a closed surface, for a homomorphism after a strict one. -/
theorem nonempty_vectors_comp (hF : F.IsStrict)
    (f : M.monoidal.tensorUnit.unit ⟶ M.monoidal.tensorUnit.unit) :
    ∃ f' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit, HEq f' (F.map f) ∧
      Nonempty ((emptyGenerator (F.comp Z) ⟶ surfaceImage (F.comp Z) f) ≃ₗ[k]
        (emptyGenerator Z ⟶ surfaceImage Z f')) :=
  nonempty_vectors_of_eq hF.unit_obj hF.ι_hom (F.map f) _ rfl _ rfl

/-- The number of a closed manifold, for a homomorphism after a strict one. -/
theorem isClosedValue_comp (hF : F.IsStrict)
    (η : 𝟙 M.monoidal.tensorUnit.unit ⟶ 𝟙 M.monoidal.tensorUnit.unit) :
    ∃ η' : 𝟙 N.monoidal.tensorUnit.unit ⟶ 𝟙 N.monoidal.tensorUnit.unit, HEq η' (F.map₂ η) ∧
      ∀ z : k, FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor η' z →
        FinSemisimpleLinCat.IsClosedValue (F.comp Z).toPseudofunctor η z := by
  have key : ∀ {e : N.carrier} (_ : N.monoidal.tensorUnit.unit = e) {i : e ⟶ e} (_ : i = 𝟙 e)
      (c : i ⟶ i) (S : V.imageObj Z e ⟶ V.imageObj Z e) (hS : S = Z.map i) (s : S ⟶ S)
      (hs : HEq s (Z.map₂ c)),
      ∃ η' : 𝟙 N.monoidal.tensorUnit.unit ⟶ 𝟙 N.monoidal.tensorUnit.unit, HEq η' c ∧
        ∀ z : k, FinSemisimpleLinCat.IsClosedValue Z.toPseudofunctor η' z →
          ∀ x, NatTrans.app s x = z • 𝟙 (S.functor.obj x) := by
    rintro _ rfl _ rfl c S rfl s hs
    obtain rfl := eq_of_heq hs
    exact ⟨c, HEq.rfl, fun z h => h⟩
  obtain ⟨h, -⟩ := hF.mapId_eq M.monoidal.tensorUnit.unit
  exact key hF.unit_obj h (F.map₂ η) _ rfl _ HEq.rfl

variable {A : Type u'} [Category.{v'} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] {θ : 𝟭 A ≅ 𝟭 A} {D : k}
  {B : Bordism.ComponentwiseSignatureBordismBicategory}

/-- The type of a surface between two copies of the empty 1-manifold. -/
theorem isOfType_of_heq {X Y : ClosedOrientedManifold 1} (h : X = Y) {f : BordismB X X}
    {f' : BordismB Y Y} (hf : HEq f f') {g : ℕ} (h' : Surface.IsOfType f'.carrier g 0 0) :
    Surface.IsOfType f.carrier g 0 0 := by
  subst h
  rwa [eq_of_heq hf]

/-- The number of a closed 3-manifold, a 2-cell at another copy of the empty surface. -/
theorem isClosedValue_of_heq {Y : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    (h : HasSurgeryValues θ D Y) {X : ClosedOrientedManifold 1}
    (hX : ClosedOrientedManifold.empty 1 = X) {i : BordismB X X} (hi : i = cylinder X)
    (W : TwoBordism i i) (hW : ConnectedSpace W.carrier) {z : k}
    (hz : IsInvariant k θ D W.carrier (-W.orientation) z)
    {η : 𝟙 (BordismBicat 1).monoidal.tensorUnit.unit ⟶
      𝟙 (BordismBicat 1).monoidal.tensorUnit.unit} (hη : HEq η (TwoBordism.Class.mk W)) :
    FinSemisimpleLinCat.IsClosedValue Y.toPseudofunctor η z := by
  subst hX hi
  exact h η W (eq_of_heq hη).symm hW z hz

/-- **The oriented theory.**  After the homomorphism which forgets the bounding manifolds, the
oriented theory of a category without anomaly has the values of the extended theory on closed
surfaces and on closed 3-manifolds. -/
theorem clauses_comp_of_isForget [IsAlgClosed k]
    {F : SymmetricMonoidalHomomorphism B.toSymMonBicat (BordismBicat 1)} (h : IsForget F)
    {Y : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    (hY : IsExtendedTheory A θ D Y) :
    IsSignatureExtendedTheory.SurfaceClause A (F.comp Y) ∧
      IsSignatureExtendedTheory.SurgeryClause θ D (F.comp Y) := by
  obtain ⟨hF, e⟩ := h
  have hobj : F.obj B.toSymMonBicat.monoidal.tensorUnit.unit =
      (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).manifold :=
    congrArg (fun P : PrelaxFunctorStruct _ _ => P.obj _) e
  have hmap (f : B.toSymMonBicat.monoidal.tensorUnit.unit ⟶
      B.toSymMonBicat.monoidal.tensorUnit.unit) :
      HEq (F.map f) (B.hom f).bordism := by
    have key : ∀ P : PrelaxFunctorStruct _ _, F.toPrelaxFunctorStruct = P →
        HEq (F.map f) (P.map f) := by
      rintro _ rfl
      rfl
    exact key _ e
  constructor
  · obtain ⟨_, _, h⟩ := hY.2.2.1
    refine ⟨inferInstance, inferInstance, fun f g hf => ?_⟩
    obtain ⟨f', hf', ⟨i⟩⟩ := nonempty_vectors_comp (Z := Y) hF f
    obtain ⟨j⟩ := h f' g (isOfType_of_heq (hF.unit_obj.trans hobj) (hf'.trans (hmap f)) hf)
    exact ⟨i.trans j⟩
  · intro _ η W s hη hW hs z hz
    obtain ⟨η', hη', h⟩ := isClosedValue_comp (Z := Y) hF η
    have key : ∀ P : PrelaxFunctorStruct _ _, F.toPrelaxFunctorStruct = P →
        HEq (F.map₂ η) (P.map₂ η) := by
      rintro _ rfl
      rfl
    have hη₁ : HEq η' (TwoBordism.Class.mk W.bordism) := by
      refine (hη'.trans (key _ e)).trans ?_
      dsimp only
      rw [← hη]
      rfl
    have hid : (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)).bordism = cylinder _ := by
      obtain ⟨h1, -⟩ := hF.mapId_eq B.toSymMonBicat.monoidal.tensorUnit.unit
      have h2 : ∀ {X X' : (BordismBicat 1).carrier} (_ : X = X'), HEq (𝟙 X) (𝟙 X') := by
        rintro _ _ rfl
        rfl
      exact eq_of_heq ((hmap _).symm.trans ((heq_of_eq h1).trans (h2 hobj)))
    have h1 := isClosedValue_of_heq hY.2.2.2 (hF.unit_obj.trans hobj) hid W.bordism hW hz hη₁
    have hD : D ≠ 0 := fun h0 => hY.1.1.premodularDim_ne_zero k (by
      rw [← hY.1.2.1, h0, zero_pow two_ne_zero])
    have hΔ : braidClosureValue.gaussSumInv k θ (fun a : TensorCat.SimpleClass A => a.out) = D := by
      rw [← hY.1.2.2 (-1), hY.1.1.1.gaussSum_eq_sum k]
      simp [braidClosureValue.gaussSumInv]
    rw [signatureWeight, hΔ, mul_inv_cancel₀ hD, one_zpow, one_mul]
    exact h z h1

end Oriented

end ReshetikhinTuraev.SignatureTheorySanity
