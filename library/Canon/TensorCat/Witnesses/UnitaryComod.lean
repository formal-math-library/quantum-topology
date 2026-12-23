/-
Unitary comodules of a complex bialgebra with a conjugate-linear ring endomorphism.
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.InnerCoeff
import Canon.TensorCat.CStarPositive
import Canon.TensorCat.Witnesses.UnitaryRepSqrt

/-!
# Unitary comodules

Let `A` be a complex bialgebra and `θ` a conjugate-linear ring endomorphism of `A` (for the
coordinate ring of a matrix group: the conjugate transpose of the coordinates).  A *unitary
comodule* is a finite-dimensional Hilbert space `X` with a coaction `ρ : X → X ⊗ A` whose matrix
of coefficients `c(v, w) = (⟪v, ·⟫ ⊗ id) (ρ w)` is carried to its transpose by `θ`.  For the
coordinate ring of a compact matrix group these are its unitary representations.

## Main definitions

* `TensorCat.ConjRingEnd`: a conjugate-linear ring endomorphism of a complex algebra.
* `TensorCat.UnitaryComod`: the unitary comodules, with the maps of comodules as morphisms.
* `TensorCat.UnitaryComod.forget`: the functor to the comodules that forgets the inner products;
  it is full, faithful, linear and monoidal.
* `TensorCat.UnitaryComod.adjoint`: the Hilbert space adjoint of a map of unitary comodules is a
  map of comodules; it makes the unitary comodules a dagger category.

## Main results

* `TensorCat.UnitaryComod.eq_zero_of_adjoint_comp_self`,
  `TensorCat.UnitaryComod.exists_comp_adjoint_eq`: the adjoint is positive and C*-positive.
* `TensorCat.UnitaryComod.adjoint_tensorHom`, `TensorCat.UnitaryComod.adjoint_associator_hom`,
  `TensorCat.UnitaryComod.adjoint_leftUnitor_hom`,
  `TensorCat.UnitaryComod.adjoint_rightUnitor_hom`: the adjoint is monoidal and the structure
  isomorphisms are unitary.
* `TensorCat.UnitaryComod.exists_toFDComod_eq`: a comodule that embeds in a finite sum of
  unitary comodules is the comodule of a unitary comodule.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct ComplexConjugate

universe v

namespace TensorCat

section
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (A : Type*) [Ring A] [Algebra ℂ A]

/-- The coefficient of a product of two tensors against a pure tensor is the product of the
coefficients. -/
theorem innerCoeff_mulTensor (v : X) (v' : Y) (s : X ⊗[ℂ] A) (s' : Y ⊗[ℂ] A) :
    innerCoeff A (v ⊗ₜ[ℂ] v') (FDComod.mulTensor ℂ X Y A (s ⊗ₜ[ℂ] s')) =
      innerCoeff A v s * innerCoeff A v' s' := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x a =>
    induction s' using TensorProduct.induction_on with
    | zero => simp
    | tmul y b =>
      rw [FDComod.mulTensor_tmul, innerCoeff_tmul, innerCoeff_tmul, innerCoeff_tmul,
        TensorProduct.inner_tmul, smul_mul_smul_comm]
    | add t t' ht ht' => rw [TensorProduct.tmul_add, map_add, map_add, ht, ht', map_add, mul_add]
  | add t t' ht ht' => rw [TensorProduct.add_tmul, map_add, map_add, ht, ht', map_add, add_mul]
end

/-- A conjugate-linear ring endomorphism of a complex algebra. -/
structure ConjRingEnd (A : Type v) [Ring A] [Algebra ℂ A] where
  /-- The ring endomorphism. -/
  toRingHom : A →+* A
  /-- It is conjugate-linear. -/
  map_smul' : ∀ (c : ℂ) (a : A), toRingHom (c • a) = conj c • toRingHom a

/-- A unitary comodule of the complex bialgebra `A` with respect to the conjugate-linear ring
endomorphism `θ`: a finite-dimensional Hilbert space `X` with a coaction `ρ : X → X ⊗ A` whose
matrix coefficients `c(v, w) = (⟪v, ·⟫ ⊗ id) (ρ w)` satisfy `c(v, w) = θ (c(w, v))`. -/
structure UnitaryComod (A : Type v) [Ring A] [Bialgebra ℂ A] (θ : ConjRingEnd A) where
  /-- The Hilbert space. -/
  X : FdHilb
  /-- The coaction. -/
  coact : X →ₗ[ℂ] X ⊗[ℂ] A
  /-- Coassociativity. -/
  coassoc : (TensorProduct.assoc ℂ X A A).toLinearMap ∘ₗ coact.rTensor A ∘ₗ coact =
    (Coalgebra.comul (R := ℂ) (A := A)).lTensor X ∘ₗ coact
  /-- Counitality. -/
  counit : (Coalgebra.counit (R := ℂ) (A := A)).lTensor X ∘ₗ coact =
    (TensorProduct.mk ℂ X ℂ).flip 1
  /-- Unitarity: the matrix of coefficients is carried to its transpose by `θ`. -/
  unitary : ∀ v w : X, innerCoeff A v (coact w) = θ.toRingHom (innerCoeff A w (coact v))

namespace UnitaryComod

variable {A : Type v} [Ring A] [Bialgebra ℂ A] {θ : ConjRingEnd A}

/-- The comodule of a unitary comodule. -/
@[reducible]
def toFDComod (U : UnitaryComod A θ) : FDComod ℂ A where
  carrier := U.X
  coact := U.coact
  coassoc := U.coassoc
  counit := U.counit

/-- The morphisms of unitary comodules are the morphisms of comodules. -/
instance : Category (UnitaryComod A θ) where
  Hom U V := U.toFDComod ⟶ V.toFDComod
  id U := 𝟙 U.toFDComod
  comp f g := CategoryStruct.comp (obj := FDComod ℂ A) f g

instance : Preadditive (UnitaryComod A θ) where
  homGroup U V := inferInstanceAs (AddCommGroup (U.toFDComod ⟶ V.toFDComod))
  add_comp _ _ _ f f' g := Preadditive.add_comp (C := FDComod ℂ A) _ _ _ f f' g
  comp_add _ _ _ f g g' := Preadditive.comp_add (C := FDComod ℂ A) _ _ _ f g g'

instance : Linear ℂ (UnitaryComod A θ) where
  homModule U V := inferInstanceAs (Module ℂ (U.toFDComod ⟶ V.toFDComod))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := FDComod ℂ A) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := FDComod ℂ A) _ _ _ f r g

variable (A θ) in
/-- The functor that forgets the inner products. -/
def forget : UnitaryComod A θ ⥤ FDComod ℂ A where
  obj U := U.toFDComod
  map f := f

instance : (forget A θ).Faithful where
  map_injective h := h

instance : (forget A θ).Full where
  map_surjective f := ⟨f, rfl⟩

instance : (forget A θ).Additive where

instance : (forget A θ).Linear ℂ where

/-- The adjoint of a map of unitary comodules is a map of comodules. -/
theorem adjoint_mem {U V : UnitaryComod A θ} (f : U ⟶ V) :
    LinearMap.adjoint (FDComod.Hom.toLinearMap (M := U.toFDComod) (N := V.toFDComod) f) ∈
      FDComod.homSubmodule V.toFDComod U.toFDComod := by
  set f' : U.X →ₗ[ℂ] V.X := FDComod.Hom.toLinearMap (M := U.toFDComod) (N := V.toFDComod) f
    with hf'
  have hf : ∀ v : U.X, V.coact (f' v) = f'.rTensor A (U.coact v) :=
    fun v => FDComod.Hom.comm_apply (M := U.toFDComod) (N := V.toFDComod) f v
  rw [FDComod.mem_homSubmodule]
  refine LinearMap.ext fun w => ?_
  change U.coact (LinearMap.adjoint f' w) = (LinearMap.adjoint f').rTensor A (V.coact w)
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_innerCoeff A fun v => ?_
  rw [map_sub, sub_eq_zero, innerCoeff_rTensor, LinearMap.adjoint_adjoint, U.unitary,
    ← innerCoeff_rTensor, ← hf, ← V.unitary]

/-- The tensor product of the coactions of two unitary comodules is unitary for the inner product
of the tensor product of the two Hilbert spaces. -/
theorem unitary_tensor (U V : UnitaryComod A θ) (v w : U.X ⊗[ℂ] V.X) :
    innerCoeff A v (FDComod.tensorCoact U.toFDComod V.toFDComod w) =
      θ.toRingHom (innerCoeff A w (FDComod.tensorCoact U.toFDComod V.toFDComod v)) := by
  induction v using TensorProduct.induction_on with
  | zero => simp [innerCoeff_zero_left]
  | tmul x y =>
    induction w using TensorProduct.induction_on with
    | zero => simp [innerCoeff_zero_left]
    | tmul x' y' =>
      have h1 := innerCoeff_mulTensor A x y (U.coact x') (V.coact y')
      have h2 := innerCoeff_mulTensor A x' y' (U.coact x) (V.coact y)
      rw [FDComod.tensorCoact_tmul, FDComod.tensorCoact_tmul]
      refine h1.trans ?_
      rw [U.unitary x x', V.unitary y y', ← map_mul]
      exact congrArg θ.toRingHom h2.symm
    | add t t' ht ht' =>
      rw [map_add, map_add, ht, ht', innerCoeff_add_left, map_add]
  | add t t' ht ht' =>
    rw [map_add, map_add, map_add, ← ht, ← ht', innerCoeff_add_left]

/-- The tensor product of two unitary comodules. -/
def tensorObj (U V : UnitaryComod A θ) : UnitaryComod A θ where
  X := U.X ⊗ V.X
  coact := FDComod.tensorCoact U.toFDComod V.toFDComod
  coassoc := FDComod.tensorCoact_coassoc U.toFDComod V.toFDComod
  counit := FDComod.tensorCoact_counit U.toFDComod V.toFDComod
  unitary := unitary_tensor U V

/-- The unit unitary comodule: the complex numbers with the coaction `c ↦ c ⊗ 1`. -/
def unitObj (A : Type v) [Ring A] [Bialgebra ℂ A] (θ : ConjRingEnd A) : UnitaryComod A θ where
  X := 𝟙_ FdHilb
  coact := (FDComod.unitObj ℂ A).coact
  coassoc := (FDComod.unitObj ℂ A).coassoc
  counit := (FDComod.unitObj ℂ A).counit
  unitary v w := by
    change innerCoeff A (v : ℂ) ((w : ℂ) ⊗ₜ[ℂ] (1 : A)) =
      θ.toRingHom (innerCoeff A (w : ℂ) ((v : ℂ) ⊗ₜ[ℂ] (1 : A)))
    rw [innerCoeff_tmul, innerCoeff_tmul, θ.map_smul', map_one]
    congr 1
    simp [mul_comm]

/-- An isomorphism of the comodules of two unitary comodules is an isomorphism of unitary
comodules. -/
def isoOfIso {U V : UnitaryComod A θ} (i : U.toFDComod ≅ V.toFDComod) : U ≅ V where
  hom := i.hom
  inv := i.inv
  hom_inv_id := i.hom_inv_id
  inv_hom_id := i.inv_hom_id

instance : MonoidalCategoryStruct (UnitaryComod A θ) where
  tensorObj := tensorObj
  whiskerLeft U _ _ f := MonoidalCategoryStruct.whiskerLeft (C := FDComod ℂ A) U.toFDComod f
  whiskerRight f V := MonoidalCategoryStruct.whiskerRight (C := FDComod ℂ A) f V.toFDComod
  tensorHom f g := MonoidalCategoryStruct.tensorHom (C := FDComod ℂ A) f g
  tensorUnit := unitObj A θ
  associator U V W := isoOfIso
    (MonoidalCategoryStruct.associator (C := FDComod ℂ A) U.toFDComod V.toFDComod W.toFDComod)
  leftUnitor U := isoOfIso (MonoidalCategoryStruct.leftUnitor (C := FDComod ℂ A) U.toFDComod)
  rightUnitor U := isoOfIso (MonoidalCategoryStruct.rightUnitor (C := FDComod ℂ A) U.toFDComod)

/-- The forgetful functor commutes with tensor products on the nose. -/
def forgetInducingData : Monoidal.InducingFunctorData (forget A θ) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := by simp; rfl
  whiskerRight_eq _ _ := by simp; rfl
  tensorHom_eq _ _ := by simp; rfl
  εIso := Iso.refl _
  associator_eq _ _ _ := FDComod.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_eq _ := FDComod.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  rightUnitor_eq _ := FDComod.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The monoidal structure of the unitary comodules, induced from that of the comodules. -/
instance : MonoidalCategory (UnitaryComod A θ) :=
  Monoidal.induced (forget A θ) forgetInducingData

instance : (forget A θ).Monoidal :=
  Monoidal.fromInducedMonoidal (forget A θ) forgetInducingData

/-- The adjoint of a morphism of unitary comodules. -/
def adjoint {U V : UnitaryComod A θ} : (U ⟶ V) →ₛₗ[starRingEnd ℂ] (V ⟶ U) where
  toFun f := FDComod.ofHom (M := V.toFDComod) (N := U.toFDComod)
    (LinearMap.adjoint (FDComod.Hom.toLinearMap (M := U.toFDComod) (N := V.toFDComod) f))
    (adjoint_mem f)
  map_add' _ _ := FDComod.hom_ext (M := V.toFDComod) (N := U.toFDComod)
    (map_add LinearMap.adjoint _ _)
  map_smul' c _ := FDComod.hom_ext (M := V.toFDComod) (N := U.toFDComod)
    (LinearMap.adjoint.map_smulₛₗ c _)

/-- The unitary comodules are a dagger category under the Hilbert space adjoint. -/
instance : DaggerCategory (UnitaryComod A θ) where
  dagger := adjoint
  dagger_comp _ _ := FDComod.hom_ext (LinearMap.adjoint_comp _ _)
  dagger_dagger _ := FDComod.hom_ext (LinearMap.adjoint_adjoint _)

/-- The adjoint is positive. -/
theorem eq_zero_of_adjoint_comp_self {U V : UnitaryComod A θ} (f : U ⟶ V)
    (h : adjoint f ≫ f = 0) : f = 0 := by
  have h' := FdHilb.eq_zero_of_adjoint_comp_self (X := U.X) (Y := V.X)
    (FDComod.Hom.toLinearMap (M := U.toFDComod) (N := V.toFDComod) f)
    (congrArg (FDComod.Hom.toLinearMap (M := V.toFDComod) (N := V.toFDComod)) h)
  exact FDComod.hom_ext (M := U.toFDComod) (N := V.toFDComod) h'

/-- The adjoint of a tensor product of morphisms is the tensor product of the adjoints. -/
theorem adjoint_tensorHom {U U' V V' : UnitaryComod A θ} (f : U ⟶ U') (g : V ⟶ V') :
    adjoint (f ⊗ₘ g) = adjoint f ⊗ₘ adjoint g :=
  FDComod.hom_ext (M := (U' ⊗ V').toFDComod) (N := (U ⊗ V).toFDComod)
    (TensorProduct.adjoint_map _ _)

/-- The associator is unitary. -/
theorem adjoint_associator_hom (U V W : UnitaryComod A θ) :
    adjoint (α_ U V W).hom = (α_ U V W).inv :=
  FDComod.hom_ext (M := (U ⊗ (V ⊗ W)).toFDComod) (N := ((U ⊗ V) ⊗ W).toFDComod)
    (FdHilb.adjoint_associator_hom U.X V.X W.X)

/-- The left unitor is unitary. -/
theorem adjoint_leftUnitor_hom (U : UnitaryComod A θ) : adjoint (λ_ U).hom = (λ_ U).inv :=
  FDComod.hom_ext (M := U.toFDComod) (N := (𝟙_ (UnitaryComod A θ) ⊗ U).toFDComod)
    (FdHilb.adjoint_leftUnitor_hom U.X)

/-- The right unitor is unitary. -/
theorem adjoint_rightUnitor_hom (U : UnitaryComod A θ) : adjoint (ρ_ U).hom = (ρ_ U).inv :=
  FDComod.hom_ext (M := U.toFDComod) (N := (U ⊗ 𝟙_ (UnitaryComod A θ)).toFDComod)
    (FdHilb.adjoint_rightUnitor_hom U.X)

section Contraction

variable {X : Type*} [AddCommGroup X] [Module ℂ X] {B : Type*} [AddCommGroup B] [Module ℂ B]

/-- Contracting the second factor of a tensor by a functional commutes with a linear map on the
first factor. -/
theorem rid_lTensor_rTensor (φ : B →ₗ[ℂ] ℂ) (T : X →ₗ[ℂ] X) (t : X ⊗[ℂ] B) :
    TensorProduct.rid ℂ X (φ.lTensor X (T.rTensor B t)) =
      T (TensorProduct.rid ℂ X (φ.lTensor X t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']

end Contraction

/-- An endomorphism of the Hilbert space of a unitary comodule is a map of comodules as soon as
it is self-adjoint and commutes with every endomorphism that commutes with a given self-adjoint
map of comodules. -/
theorem mem_homSubmodule_of_commute {U : UnitaryComod A θ} (T g : U.X →ₗ[ℂ] U.X)
    (hT : T ∈ FDComod.homSubmodule U.toFDComod U.toFDComod) (hg : LinearMap.adjoint g = g)
    (hcomm : ∀ u : U.X →ₗ[ℂ] U.X, T ∘ₗ u = u ∘ₗ T → g ∘ₗ u = u ∘ₗ g) :
    g ∈ FDComod.homSubmodule U.toFDComod U.toFDComod := by
  rw [FDComod.mem_homSubmodule] at hT ⊢
  have hT' : ∀ w : U.X, U.coact (T w) = T.rTensor A (U.coact w) :=
    fun w => LinearMap.congr_fun hT w
  refine LinearMap.ext fun w => ?_
  change U.coact (g w) = g.rTensor A (U.coact w)
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_innerCoeff A fun v => ?_
  rw [map_sub, sub_eq_zero, innerCoeff_rTensor, hg, ← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  -- the operator `L_φ = (id ⊗ φ) ∘ ρ`
  let L : U.X →ₗ[ℂ] U.X :=
    (TensorProduct.rid ℂ U.X).toLinearMap ∘ₗ (φ : A →ₗ[ℂ] ℂ).lTensor U.X ∘ₗ U.coact
  have hL : g ∘ₗ L = L ∘ₗ g := by
    refine hcomm L (LinearMap.ext fun w => ?_)
    change T (TensorProduct.rid ℂ U.X ((φ : A →ₗ[ℂ] ℂ).lTensor U.X (U.coact w))) =
      TensorProduct.rid ℂ U.X ((φ : A →ₗ[ℂ] ℂ).lTensor U.X (U.coact (T w)))
    rw [hT', rid_lTensor_rTensor]
  rw [map_sub, sub_eq_zero]
  change (φ : A →ₗ[ℂ] ℂ) (innerCoeff A v (U.coact (g w))) =
    (φ : A →ₗ[ℂ] ℂ) (innerCoeff A (g v) (U.coact w))
  rw [dual_innerCoeff, dual_innerCoeff]
  change inner ℂ v (L (g w)) = inner ℂ (g v) (L w)
  have h1 : L (g w) = g (L w) := (LinearMap.congr_fun hL w).symm
  rw [h1, ← LinearMap.adjoint_inner_left, hg]

/-- The C*-positivity of the adjoint: `f† ∘ f = g† ∘ g` for an endomorphism `g` of the source of
`f`, the positive square root of `f† ∘ f`. -/
theorem exists_comp_adjoint_eq {U V : UnitaryComod A θ} (f : U ⟶ V) :
    ∃ g : U ⟶ U, f ≫ adjoint f = g ≫ adjoint g := by
  obtain ⟨b, hb, hbb, hcomm⟩ := FdHilb.exists_adjoint_eq_self_and_comp_adjoint_eq_and_commute
    (X := U.X) (Y := V.X) (FDComod.Hom.toLinearMap (M := U.toFDComod) (N := V.toFDComod) f)
  have hmem : (b : U.X →ₗ[ℂ] U.X) ∈ FDComod.homSubmodule U.toFDComod U.toFDComod :=
    mem_homSubmodule_of_commute (U := U)
      (FDComod.Hom.toLinearMap (M := U.toFDComod) (N := U.toFDComod) (f ≫ adjoint f)) b
      (f ≫ adjoint f).2 hb fun u hu => hcomm u hu
  refine ⟨FDComod.ofHom (M := U.toFDComod) (N := U.toFDComod) b hmem, ?_⟩
  refine FDComod.hom_ext (M := U.toFDComod) (N := U.toFDComod) ?_
  change LinearMap.adjoint _ ∘ₗ _ = LinearMap.adjoint b ∘ₗ b
  rw [show LinearMap.adjoint b = b from hb]
  exact hbb

/-- The unitary comodule on a comodule `M` with an inner product on `M`, given by its core, for
which the matrix of coefficients of `M` is carried to its transpose by `θ`. -/
def ofCore (M : FDComod ℂ A) (c : InnerProductSpace.Core ℂ M)
    (h : letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ c
      letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore c.toCore
      ∀ v w : M, innerCoeff A v (M.coact w) = θ.toRingHom (innerCoeff A w (M.coact v))) :
    UnitaryComod A θ :=
  letI : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ c
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore c.toCore
  { X := ⟨M⟩
    coact := M.coact
    coassoc := M.coassoc
    counit := M.counit
    unitary := h }

/-- The linear map to the Hilbert space of a unitary comodule that underlies a map of
comodules. -/
def homLinearMap {M : FDComod ℂ A} {U : UnitaryComod A θ} (g : M ⟶ U.toFDComod) : M →ₗ[ℂ] U.X :=
  FDComod.Hom.toLinearMap g

/-- The underlying linear map of a map of comodules commutes with the coactions. -/
theorem coact_homLinearMap {M : FDComod ℂ A} {U : UnitaryComod A θ} (g : M ⟶ U.toFDComod)
    (v : M) : U.coact (homLinearMap g v) = (homLinearMap g).rTensor A (M.coact v) :=
  FDComod.Hom.comm_apply g v

/-- The inner product on a comodule pulled back along finitely many maps of comodules to
unitary comodules that are jointly injective. -/
@[reducible]
def pullbackCore (M : FDComod ℂ A) {n : ℕ} (U : Fin n → UnitaryComod A θ)
    (g : ∀ t, M ⟶ (U t).toFDComod)
    (hg : ∀ v : M, (∀ t, homLinearMap (g t) v = 0) → v = 0) :
    InnerProductSpace.Core ℂ M where
  inner v w := ∑ t, inner ℂ (homLinearMap (g t) v) (homLinearMap (g t) w)
  conj_inner_symm v w := by
    change conj (∑ t, inner ℂ (homLinearMap (g t) w) (homLinearMap (g t) v)) =
      ∑ t, inner ℂ (homLinearMap (g t) v) (homLinearMap (g t) w)
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => inner_conj_symm _ _
  re_inner_nonneg v := by
    rw [map_sum]
    exact Finset.sum_nonneg fun t _ => inner_self_nonneg
  add_left v v' w := by
    change ∑ t, inner ℂ (homLinearMap (g t) (v + v')) (homLinearMap (g t) w) =
      ∑ t, inner ℂ (homLinearMap (g t) v) (homLinearMap (g t) w) +
        ∑ t, inner ℂ (homLinearMap (g t) v') (homLinearMap (g t) w)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [map_add, inner_add_left]
  smul_left v w r := by
    change ∑ t, inner ℂ (homLinearMap (g t) (r • v)) (homLinearMap (g t) w) =
      conj r * ∑ t, inner ℂ (homLinearMap (g t) v) (homLinearMap (g t) w)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_smul, inner_smul_left]
  definite v hv := by
    have hv' : ∑ t, inner ℂ (homLinearMap (g t) v) (homLinearMap (g t) v) = 0 := hv
    refine hg v fun t => ?_
    have h0 : ∀ t, inner ℂ (homLinearMap (g t) v) (homLinearMap (g t) v) =
        ((‖homLinearMap (g t) v‖ ^ 2 : ℝ) : ℂ) := fun t => by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [Finset.sum_congr rfl fun t _ => h0 t, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at hv'
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).1 hv' t
      (Finset.mem_univ t)
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)

/-- A comodule with finitely many maps of comodules to unitary comodules that are jointly
injective is the comodule of a unitary comodule: the inner products pull back to it. -/
theorem exists_toFDComod_eq (M : FDComod ℂ A) {n : ℕ} (U : Fin n → UnitaryComod A θ)
    (g : ∀ t, M ⟶ (U t).toFDComod)
    (hg : ∀ v : M, (∀ t, homLinearMap (g t) v = 0) → v = 0) :
    ∃ V : UnitaryComod A θ, V.toFDComod = M := by
  let _ : NormedAddCommGroup M :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ M _ _ _ (pullbackCore M U g hg)
  let _ : InnerProductSpace ℂ M := InnerProductSpace.ofCore (pullbackCore M U g hg).toCore
  have key : ∀ (v : M) (s : M ⊗[ℂ] A), innerCoeff A v s =
      ∑ t, innerCoeff A (homLinearMap (g t) v) ((homLinearMap (g t)).rTensor A s) := by
    intro v s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul x a =>
      simp only [innerCoeff_tmul, LinearMap.rTensor_tmul]
      rw [← Finset.sum_smul]
      rfl
    | add s s' hs hs' => simp only [map_add, hs, hs', Finset.sum_add_distrib]
  refine ⟨ofCore M (pullbackCore M U g hg) fun v w => ?_, rfl⟩
  rw [key, key, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← coact_homLinearMap, ← coact_homLinearMap, (U t).unitary]

end UnitaryComod

end TensorCat
