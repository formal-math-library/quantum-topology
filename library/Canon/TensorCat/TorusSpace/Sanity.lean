/-
Tests for the Hilbert space of the torus.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Modular
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.FPdimComparison
import Canon.Lemmas.TensorCat.ModularUnitary
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.VecG.DimensionSum
import Canon.Lemmas.TensorCat.VecG.UnitaryModularModels
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.TensorCat.TorusSpace
import Canon.TensorCat.Witnesses.SignTwist
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Tests for the Hilbert space of the torus

* Dimension and basis: a unitary modular category has finitely many labels, at least one; the
  space has dimension the rank of the category, and the basis vectors of the labels form an
  orthonormal basis; the norm and the inner product are the Euclidean ones.
* The S-matrix: when a ribbon structure makes the category modular, the S-matrix divided by a
  square root of the sum of the squares of the dimensions preserves the inner product of the
  space, and carries the basis of the labels to a second orthonormal basis, whose vector at the
  label `a` has the coordinates `D⁻¹ s_{c,a}`.
* Examples: the toric code, where the space has dimension four and the vector of the trivial
  label goes to the vector with all coordinates `1/2`, which is no label vector: the second
  basis is another basis; the semion category, of dimension two, where the S-matrix sends the
  two label vectors to their sum and their difference; finite-dimensional Hilbert spaces, the
  trivial theory, of dimension one.
* Non-examples: the spaces of the toric code and of the semion category are not isomorphic;
  super vector spaces are not modular, and their S-matrix sends the two label vectors to the
  same vector, so it is no change of basis.
* The space is the one of `CategoryTheory.RibbonCategory.torusSpace`: the two are isometric by
  a map carrying label vectors to label vectors.
-/

namespace TensorCat

namespace TorusSpaceSanity

open CategoryTheory MonoidalCategory
open scoped InnerProductSpace

universe v u

/-- A unitary matrix preserves the inner product of the Euclidean space. -/
theorem inner_toEuclideanLin_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (v w : EuclideanSpace ℂ n) :
    ⟪Matrix.toEuclideanLin U v, Matrix.toEuclideanLin U w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have : Matrix.toEuclideanLin (Matrix.conjTranspose U) (Matrix.toEuclideanLin U w) = w := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.star_eq_conjTranspose, h1]
    simp
  rw [this]

/-- The coordinates of the image of a basis vector under a matrix are a column of the matrix. -/
theorem toEuclideanLin_single_apply {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (a c : n) : Matrix.toEuclideanLin U (EuclideanSpace.single a (1 : ℂ)) c = U c a := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec_single]

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryModular C]

/-- Property. A modular theory has finitely many labels and at least one, the vacuum, and the
dimension of its Hilbert space of the torus is the rank of the category, the number of
labels. -/
theorem finrank_eq_rank :
    Finite (SimpleClass C) ∧ Module.finrank ℂ (torusSpace C) = rank C ∧ 0 < rank C := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have hne : Nonempty (SimpleClass C) :=
    ⟨@SimpleClass.mk C _ _ (𝟙_ C) (IsFusion.simple_unit (k := ℂ) C)⟩
  refine ⟨hfin, ?_, Nat.card_pos⟩
  change Module.finrank ℂ (EuclideanSpace ℂ (SimpleClass C)) = _
  rw [finrank_euclideanSpace, rank, Nat.card_eq_fintype_card]

/-- Property. The vectors of the labels form an orthonormal basis of the Hilbert space of the
torus: the vector of the label `a` has coordinate `1` at `a` and `0` at the other labels. -/
theorem exists_orthonormalBasis_label [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] :
    ∃ b : OrthonormalBasis (SimpleClass C) ℂ (torusSpace C),
      ∀ a c : SimpleClass C, WithLp.ofLp (b a) c = if a = c then 1 else 0 := by
  have key : ∀ a c : SimpleClass C,
      WithLp.ofLp (EuclideanSpace.basisFun (SimpleClass C) ℂ a) c = if a = c then 1 else 0 := by
    intro a c
    simp [eq_comm]
  exact ⟨EuclideanSpace.basisFun (SimpleClass C) ℂ, key⟩

/-- Property. The inner product of two vectors of the Hilbert space of the torus is the sum
over the labels of the products of the coordinates of the second with the conjugates of the
coordinates of the first. -/
theorem inner_eq_sum [Fintype (SimpleClass C)] (v w : torusSpace C) :
    ⟪v, w⟫_ℂ = ∑ a : SimpleClass C, WithLp.ofLp w a * (starRingEnd ℂ) (WithLp.ofLp v a) := by
  have key : ∀ x y : EuclideanSpace ℂ (SimpleClass C),
      ⟪x, y⟫_ℂ = ∑ a : SimpleClass C, WithLp.ofLp y a * (starRingEnd ℂ) (WithLp.ofLp x a) := by
    intro x y
    simp [PiLp.inner_apply]
  exact key v w

/-- Property. The norm of the Hilbert space of the torus is the Euclidean one: the square of
the norm of a vector is the sum over the labels of the squares of the absolute values of its
coordinates. -/
theorem norm_sq_eq_sum [Fintype (SimpleClass C)] (v : torusSpace C) :
    ‖v‖ ^ 2 = ∑ a : SimpleClass C, ‖WithLp.ofLp v a‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (𝕜 := ℂ) (n := SimpleClass C) v

variable [RightRigidCategory C] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- Property. When a ribbon structure `θ` makes the modular theory a modular category, the
S-matrix, divided by a square root `D` of the sum of the squares of the dimensions of the
simple objects, preserves the inner product of the Hilbert space of the torus. -/
theorem inner_sMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) {D : ℂ}
    (hD : D ^ 2 = ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2) (v w : torusSpace C) :
    ⟪Matrix.toEuclideanLin (D⁻¹ • sMatrix ℂ θ) v, Matrix.toEuclideanLin (D⁻¹ • sMatrix ℂ θ) w⟫_ℂ =
      ⟪v, w⟫_ℂ :=
  inner_toEuclideanLin_of_mem_unitaryGroup (h.inv_smul_sMatrix_mem_unitaryGroup hD) v w

/-- Property. When a ribbon structure `θ` makes the modular theory a modular category, the
normalised S-matrix carries the basis of the labels to a second orthonormal basis of the
Hilbert space of the torus: its vector at the label `a` is the image of the vector of `a`,
with coordinate `D⁻¹ s_{c,a}` at the label `c`. -/
theorem exists_orthonormalBasis_sMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) {D : ℂ}
    (hD : D ^ 2 = ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2) :
    ∃ b : OrthonormalBasis (SimpleClass C) ℂ (torusSpace C), ∀ a : SimpleClass C,
      b a = Matrix.toEuclideanLin (D⁻¹ • sMatrix ℂ θ) (EuclideanSpace.single a (1 : ℂ)) ∧
        ∀ c : SimpleClass C, WithLp.ofLp (b a) c = D⁻¹ * sMatrix ℂ θ c a := by
  let f : EuclideanSpace ℂ (SimpleClass C) →ₗᵢ[ℂ] EuclideanSpace ℂ (SimpleClass C) :=
    (Matrix.toEuclideanLin (D⁻¹ • sMatrix ℂ θ)).isometryOfInner
      (inner_toEuclideanLin_of_mem_unitaryGroup (h.inv_smul_sMatrix_mem_unitaryGroup hD))
  let e : EuclideanSpace ℂ (SimpleClass C) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (SimpleClass C) :=
    f.toLinearIsometryEquiv rfl
  have ha : ∀ a, (EuclideanSpace.basisFun (SimpleClass C) ℂ).map e a =
      Matrix.toEuclideanLin (D⁻¹ • sMatrix ℂ θ) (EuclideanSpace.single a (1 : ℂ)) := by
    intro a
    rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
    rfl
  refine ⟨(EuclideanSpace.basisFun (SimpleClass C) ℂ).map e, fun a => ⟨ha a, fun c => ?_⟩⟩
  have hc := toEuclideanLin_single_apply (D⁻¹ • sMatrix ℂ θ) a c
  rw [Matrix.smul_apply, smul_eq_mul] at hc
  rw [← hc, ← ha a]
  rfl

end General

namespace VecGTests

open VecG groupCohomology groupCohomology.mulAbelianCocycles₃

/-- Example. The Hilbert space of the torus of the toric code has dimension four. -/
theorem finrank_toricCode :
    Module.finrank ℂ (torusSpace (VecG ℂ (toCocycle ToricCode.cocycle))) = 4 := by
  have := fintypeToricClass
  change Module.finrank ℂ (EuclideanSpace ℂ ToricClass) = _
  rw [finrank_euclideanSpace,
    Fintype.card_congr (simpleClassEquiv ℂ (toCocycle ToricCode.cocycle)).symm]
  rfl

/-- Example. In the toric code, with `D = 2`, the S-matrix sends the vector of the trivial label
to the vector all of whose four coordinates are `1/2`. -/
theorem sMatrix_toricCode_trivial [Fintype ToricClass] [DecidableEq ToricClass]
    (v : torusSpace (VecG ℂ (toCocycle ToricCode.cocycle)))
    (hv : v = EuclideanSpace.single (toricClass 0) (1 : ℂ)) (a : ToricClass) :
    Matrix.toEuclideanLin ((2 : ℂ)⁻¹ • sMatrix ℂ (twist ToricCode.cocycle)) v a = 1 / 2 := by
  subst hv
  obtain ⟨x, rfl⟩ := toricClass_surjective a
  have hs : ∀ t : ZMod 2 × ZMod 2, ToricCode.sign t 0 * ToricCode.sign 0 t = 1 := by decide
  rw [toEuclideanLin_single_apply, Matrix.smul_apply, smul_eq_mul, toricClass, toricClass,
    sMatrix_twist, toricCode_cocycle_apply, toricCode_cocycle_apply]
  change (2 : ℂ)⁻¹ * ((((ToricCode.sign x 0 : ℤˣ) : ℤ) : ℂ) * (((ToricCode.sign 0 x : ℤˣ) : ℤ) : ℂ))
    = 1 / 2
  rw [← Int.cast_mul, ← Units.val_mul, hs x]
  simp

/-- Example. The toric code is modular and `2 ^ 2` is the sum of the squares of the dimensions
of its four labels, so its normalised S-matrix preserves the inner product of the Hilbert
space of the torus. -/
theorem inner_sMatrix_toricCode [Fintype ToricClass] [DecidableEq ToricClass]
    (v w : torusSpace (VecG ℂ (toCocycle ToricCode.cocycle))) :
    ⟪Matrix.toEuclideanLin ((2 : ℂ)⁻¹ • sMatrix ℂ (twist ToricCode.cocycle)) v,
      Matrix.toEuclideanLin ((2 : ℂ)⁻¹ • sMatrix ℂ (twist ToricCode.cocycle)) w⟫_ℂ = ⟪v, w⟫_ℂ := by
  refine inner_sMatrix isModular_toricCode ?_ v w
  rw [sum_ribbonScalarDim_sq_twist]
  have : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := rfl
  rw [this]
  norm_num

/-- Example. The second basis is another basis: in the toric code the image of the vector of
the trivial label under the normalised S-matrix is not the vector of a label. -/
theorem sMatrix_toricCode_trivial_ne_label [Fintype ToricClass] [DecidableEq ToricClass]
    (v w : torusSpace (VecG ℂ (toCocycle ToricCode.cocycle)))
    (hv : v = EuclideanSpace.single (toricClass 0) (1 : ℂ)) (a : ToricClass)
    (hw : w = EuclideanSpace.single a (1 : ℂ)) :
    Matrix.toEuclideanLin ((2 : ℂ)⁻¹ • sMatrix ℂ (twist ToricCode.cocycle)) v ≠ w := by
  intro h
  have h1 := sMatrix_toricCode_trivial v hv a
  rw [h, hw] at h1
  have h2 : (EuclideanSpace.single a (1 : ℂ) : EuclideanSpace ℂ ToricClass) a = 1 := by simp
  rw [h2] at h1
  norm_num at h1

/-- Example. The Hilbert space of the torus of the semion category has dimension two. -/
theorem finrank_semion : Module.finrank ℂ (torusSpace (VecG ℂ (toCocycle semion))) = 2 := by
  have := fintypeSemionClass
  change Module.finrank ℂ (EuclideanSpace ℂ SemionClass) = _
  rw [finrank_euclideanSpace, Fintype.card_congr (simpleClassEquiv ℂ (toCocycle semion)).symm]
  rfl

/-- Example. In the Hilbert space of the torus of the semion category the vector with both
coordinates `1`, the sum of the two label vectors, has norm squared `2`. -/
theorem norm_sq_semion [Fintype SemionClass] (v : torusSpace (VecG ℂ (toCocycle semion)))
    (hv : ∀ a, WithLp.ofLp v a = 1) : ‖v‖ ^ 2 = 2 := by
  rw [norm_sq_eq_sum]
  simp only [hv, norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_congr (simpleClassEquiv ℂ (toCocycle semion)).symm]
  rfl

/-- Example. In the semion category the S-matrix has the entries `1, 1, 1, -1`: it sends the
vector of the trivial label to the sum of the two label vectors, and the vector of the semion
to their difference. -/
theorem sMatrix_semion [Fintype SemionClass] [DecidableEq SemionClass]
    (g h : Multiplicative (ZMod 2)) (v : torusSpace (VecG ℂ (toCocycle semion)))
    (hv : v = EuclideanSpace.single (semionClass g) (1 : ℂ)) :
    Matrix.toEuclideanLin (sMatrix ℂ (twist semion)) v (semionClass h) =
      if g = genTwo ∧ h = genTwo then -1 else 1 := by
  subst hv
  rw [toEuclideanLin_single_apply, semionClass, semionClass, sMatrix_twist, semion_braid,
    semion_braid]
  rcases eq_one_or_eq_genTwo g with rfl | rfl <;> rcases eq_one_or_eq_genTwo h with rfl | rfl <;>
    simp [one_ne_genTwo, imagUnit]

/-- Non-example. The Hilbert spaces of the torus of the toric code and of the semion category
are not isomorphic: they have four and two labels. -/
theorem not_nonempty_linearEquiv_toricCode_semion :
    ¬ Nonempty (torusSpace (VecG ℂ (toCocycle ToricCode.cocycle)) ≃ₗ[ℂ]
      torusSpace (VecG ℂ (toCocycle semion))) := by
  rintro ⟨e⟩
  have h := e.finrank_eq
  rw [finrank_toricCode, finrank_semion] at h
  norm_num at h

/-- Non-example. Super vector spaces are not modular, and their S-matrix is no change of basis
of the space of the functions on their two labels: it sends the vectors of the two labels to
the same vector. -/
theorem sMatrix_fermion_not_injective [Fintype FermionClass] [DecidableEq FermionClass] :
    ¬ Function.Injective (fun v : EuclideanSpace ℂ FermionClass =>
      Matrix.toEuclideanLin (sMatrix ℂ (twist fermion)) v) := by
  intro hinj
  have hall : ∀ a b : FermionClass, sMatrix ℂ (twist fermion) a b = 1 := by
    intro a b
    obtain ⟨g, rfl⟩ := (simpleClassEquiv ℂ (toCocycle fermion)).surjective a
    obtain ⟨h, rfl⟩ := (simpleClassEquiv ℂ (toCocycle fermion)).surjective b
    rw [sMatrix_twist, ← Units.val_mul, fermion_pairing, Units.val_one]
  have heq : Matrix.toEuclideanLin (sMatrix ℂ (twist fermion))
        (EuclideanSpace.single (simpleClassEquiv ℂ (toCocycle fermion) 1) (1 : ℂ)) =
      Matrix.toEuclideanLin (sMatrix ℂ (twist fermion))
        (EuclideanSpace.single (simpleClassEquiv ℂ (toCocycle fermion) genTwo) (1 : ℂ)) := by
    ext c
    rw [toEuclideanLin_single_apply, toEuclideanLin_single_apply, hall, hall]
  have h1 := congrFun (congrArg (fun v : EuclideanSpace ℂ FermionClass => (v : FermionClass → ℂ))
    (hinj heq)) (simpleClassEquiv ℂ (toCocycle fermion) 1)
  simp at h1
  exact one_ne_genTwo h1

end VecGTests

section FdHilb

/-- The dagger of finite-dimensional Hilbert spaces: the adjoint of a linear map. -/
noncomputable instance fdHilbDagger : DaggerCategory FdHilb where
  dagger := FdHilb.adjoint
  dagger_comp := FdHilb.adjoint_comp
  dagger_dagger := FdHilb.adjoint_adjoint

/-- Finite-dimensional Hilbert spaces, with the adjoint and the swap of tensor factors, form
a unitary modular category: the trivial theory, with the vacuum as its only label. -/
instance isUnitaryModular_fdHilb : IsUnitaryModular FdHilb :=
  { FurtherNotions.isUnitaryFusion_adjointDagger with
    dagger_braiding := FdHilb.adjoint_braiding_hom
    hasTrivialMugerCenter := FdHilb.hasTrivialMugerCenter }

/-- Example. The Hilbert space of the torus of the trivial theory, the unitary modular category
of finite-dimensional Hilbert spaces, which has the unit object as its only label, has
dimension one. -/
theorem finrank_fdHilb : Module.finrank ℂ (torusSpace FdHilb) = 1 := by
  have : Unique (SimpleClass (FGModuleCat.{0} ℂ)) := fgModuleCatSimpleClassUnique (k := ℂ)
  have : Unique (SimpleClass FdHilb) :=
    (SimpleClass.equivOfEquivalence FdHilb.forget.asEquivalence).unique
  change Module.finrank ℂ (EuclideanSpace ℂ (SimpleClass FdHilb)) = _
  rw [finrank_euclideanSpace, Fintype.card_unique]

end FdHilb

section Link

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryModular C]
  [Fintype (CategoryTheory.SimpleClass C)]

/-- The link. The Hilbert space of the torus is that of
`CategoryTheory.RibbonCategory.torusSpace`: there is a linear isometry between the two which
carries the vector of each label to the vector of a label with an isomorphic representative. -/
theorem exists_linearIsometryEquiv_ribbonCategory_torusSpace
    [DecidableEq (CategoryTheory.SimpleClass C)] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] :
    ∃ (e : CategoryTheory.RibbonCategory.torusSpace C ≃ₗᵢ[ℂ] torusSpace C)
      (σ : CategoryTheory.SimpleClass C ≃ SimpleClass C),
      (∀ i, Nonempty ((σ i).out ≅ i.1.out)) ∧
        ∀ i, e (EuclideanSpace.single i (1 : ℂ)) = EuclideanSpace.single (σ i) (1 : ℂ) := by
  obtain ⟨σ, hσ⟩ := SimpleClass.exists_equiv_simpleClass (C := C)
  refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ, σ, hσ, fun i => ?_⟩
  exact LinearIsometryEquiv.piLpCongrLeft_single σ i 1

end Link

end TorusSpaceSanity

end TensorCat
