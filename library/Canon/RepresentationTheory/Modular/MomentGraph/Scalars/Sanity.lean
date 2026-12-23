import Canon.RepresentationTheory.Modular.MomentGraph.Scalars
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

noncomputable section

open CategoryTheory Polynomial ChangeOfRings

universe u

namespace SymmetricAlgebra.ScalarsSanity

variable {K V I : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Every `λ ∈ V` lies in degree `2` of `S` (the source's `deg λ := 2`).
Catalogue: rt-def-symmetric-algebra. -/
theorem ι_mem_doubledIntGrading_two (v : V) :
    ι K V v ∈ SymmetricAlgebra.doubledIntGrading K V 2 :=
  Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem (by norm_num) <| by
    rw [pow_one]; exact LinearMap.mem_range_self _ v

/-- The constants lie in degree `0` of `S`.
Catalogue: rt-def-symmetric-algebra. -/
theorem algebraMap_mem_doubledIntGrading_zero (c : K) :
    algebraMap K (SymmetricAlgebra K V) c ∈ SymmetricAlgebra.doubledIntGrading K V 0 :=
  Submodule.mem_iSup_of_mem 0 <| Submodule.mem_iSup_of_mem (by norm_num) <| by
    rw [pow_zero]; exact Submodule.algebraMap_mem c

/-- Degree `1` and degree `−2` of `S` are zero: the grading is concentrated in even non-negative
degrees.
Catalogue: rt-def-symmetric-algebra. -/
theorem doubledIntGrading_one_and_neg_two :
    SymmetricAlgebra.doubledIntGrading K V 1 = ⊥ ∧
      SymmetricAlgebra.doubledIntGrading K V (-2) = ⊥ :=
  ⟨eq_bot_iff.2 <| iSup₂_le fun n hn => absurd hn (by omega),
    eq_bot_iff.2 <| iSup₂_le fun n hn => absurd hn (by omega)⟩

/-- `S_i · S_j ⊆ S_{i+j}`: the grading is multiplicative.
Catalogue: rt-def-symmetric-algebra. -/
theorem doubledIntGrading_mul_le (i j : ℤ) :
    SymmetricAlgebra.doubledIntGrading K V i * SymmetricAlgebra.doubledIntGrading K V j ≤
      SymmetricAlgebra.doubledIntGrading K V (i + j) := by
  simp_rw [SymmetricAlgebra.doubledIntGrading, Submodule.iSup_mul, Submodule.mul_iSup]
  exact iSup₂_le fun n hn => iSup₂_le fun m hm =>
    le_iSup₂_of_le (n + m) (by omega) (pow_add _ n m).ge

/-- `tⁿ` lies in degree `2n` of `K[t]` (the source's `deg t = 2`).
Catalogue: rt-con-polynomial-ring-k-t-s-algebra. -/
theorem X_pow_mem_doubledIntGrading (n : ℕ) :
    (X : K[X]) ^ n ∈ Polynomial.doubledIntGrading K (2 * (n : ℤ)) := by
  have h : 0 ≤ 2 * (n : ℤ) ∧ Even (2 * (n : ℤ)) := ⟨by omega, even_two_mul _⟩
  rw [Polynomial.doubledIntGrading, if_pos h, show (2 * (n : ℤ) / 2).toNat = n by omega]
  exact Submodule.mem_span_singleton_self _

/-- Degree `1` and degree `−2` of `K[t]` are zero.
Catalogue: rt-con-polynomial-ring-k-t-s-algebra. -/
theorem polynomial_doubledIntGrading_one_and_neg_two :
    Polynomial.doubledIntGrading K 1 = ⊥ ∧ Polynomial.doubledIntGrading K (-2) = ⊥ := by
  constructor
  · rw [Polynomial.doubledIntGrading, if_neg]; rintro ⟨-, h⟩; exact Int.not_even_one h
  · rw [Polynomial.doubledIntGrading, if_neg]; rintro ⟨h, -⟩; omega

/-- Agreement with Mathlib: `Polynomial.doubledIntGrading K n` is the image, under
`MvPolynomial.uniqueAlgEquiv`, of Mathlib's weighted-homogeneous submodule of degree `n` of
`MvPolynomial PUnit K` with the variable of weight `2`.
Catalogue: rt-con-polynomial-ring-k-t-s-algebra. -/
theorem weightedHomogeneousSubmodule_map_uniqueAlgEquiv (n : ℤ) :
    (MvPolynomial.weightedHomogeneousSubmodule K (fun _ : PUnit.{u + 1} => (2 : ℤ)) n).map
      (MvPolynomial.uniqueAlgEquiv K PUnit.{u + 1}).toLinearMap =
        Polynomial.doubledIntGrading K n := by
  have hw : ∀ d : PUnit.{u + 1} →₀ ℕ,
      Finsupp.weight (fun _ : PUnit.{u + 1} => (2 : ℤ)) d = 2 * (d PUnit.unit : ℤ) := by
    intro d
    rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun _ c => c • (2 : ℤ)) fun _ => zero_smul _ _]
    simp [mul_comm]
  have he : ∀ d : PUnit.{u + 1} →₀ ℕ,
      (MvPolynomial.uniqueAlgEquiv K PUnit.{u + 1}).toLinearMap (AddMonoidAlgebra.single d 1) =
        (X : K[X]) ^ d PUnit.unit := by
    intro d
    change (MvPolynomial.uniqueAlgEquiv K PUnit.{u + 1}) (MvPolynomial.monomial d 1) = _
    rw [MvPolynomial.uniqueAlgEquiv_monomial, Polynomial.X_pow_eq_monomial]
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single, Submodule.map_span, Set.image_image,
    Polynomial.doubledIntGrading]
  split_ifs with h
  · obtain ⟨h0, m, rfl⟩ := h
    rw [show ((m + m) / 2).toNat = m.toNat by omega]
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨d, hd, rfl⟩
      simp only [Set.mem_ofPred_eq, hw] at hd
      simp only [he, SetLike.mem_coe]
      rw [show d PUnit.unit = m.toNat by omega]
      exact Submodule.mem_span_singleton_self _
    · refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ?_)
      refine ⟨Finsupp.single PUnit.unit m.toNat, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, hw, Finsupp.single_eq_same]; omega
      · simp only [he, Finsupp.single_eq_same]
  · refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨d, hd, rfl⟩
    simp only [Set.mem_ofPred_eq, hw] at hd
    exact absurd ⟨by omega, ⟨d PUnit.unit, by omega⟩⟩ h

/-- `τ(α) = t` for every simple root `α` (every basis vector).
Catalogue: rt-con-polynomial-ring-k-t-s-algebra. -/
theorem collapse_basis (b : Module.Basis I K V) (i : I) : collapse b (ι K V (b i)) = X := by
  rw [collapse_ι, Module.Basis.sumCoords_self_apply, one_smul]

/-- `τ(α − β) = 0` for simple roots `α, β`: `τ` is not injective on `V` once there are two simple
roots.
Catalogue: rt-con-polynomial-ring-k-t-s-algebra. -/
theorem collapse_basis_sub (b : Module.Basis I K V) (i j : I) :
    collapse b (ι K V (b i - b j)) = 0 := by
  rw [collapse_ι, map_sub, Module.Basis.sumCoords_self_apply, Module.Basis.sumCoords_self_apply,
    sub_self, zero_smul]

/-- `τ` is a map of graded algebras: `τ(S_n) ⊆ K[t]_n`.
Catalogue: rt-con-polynomial-ring-k-t-s-algebra. -/
theorem collapse_map_doubledIntGrading_le (b : Module.Basis I K V) (n : ℤ) :
    (SymmetricAlgebra.doubledIntGrading K V n).map (collapse b).toLinearMap ≤
      Polynomial.doubledIntGrading K n := by
  simp_rw [SymmetricAlgebra.doubledIntGrading, Submodule.map_iSup]
  refine iSup₂_le fun m hm => ?_
  have h : 0 ≤ n ∧ Even n := ⟨by omega, ⟨m, by omega⟩⟩
  rw [Polynomial.doubledIntGrading, if_pos h, show (n / 2).toNat = m by omega, Submodule.map_pow]
  calc _ ≤ (K ∙ (X : K[X])) ^ m := by
        apply pow_le_pow_left'
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
        obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
        exact Submodule.mem_span_singleton.mpr ⟨b.sumCoords v, by simp⟩
    _ = K ∙ (X : K[X]) ^ m := by
        rw [Submodule.span_pow, Set.singleton_pow]

set_option backward.isDefEq.respectTransparency false in
/-- `t` acts on `M̄ = K[t] ⊗_S M` as every simple root `α` acts on `M`: the base change of the
endomorphism `m ↦ α m` of `M` is `x ↦ t x`.
Catalogue: rt-con-extension-scalars-m-m-s-k-t. -/
theorem extendScalarsCollapse_map_lsmul (b : Module.Basis I K V) (i : I)
    (M : ModuleCat (SymmetricAlgebra K V)) (x : (extendScalarsCollapse b).obj M) :
    ((extendScalarsCollapse b).map
      (ModuleCat.ofHom (LinearMap.lsmul (SymmetricAlgebra K V) M (ι K V (b i))))).hom x =
      (X : K[X]) • x := by
  induction x using TensorProduct.induction_on with
  | zero => erw [LinearMap.map_zero, smul_zero]
  | tmul s m =>
    refine ((TensorProduct.mk (SymmetricAlgebra K V) _ M s).map_smul (ι K V (b i)) m).trans
      ((TensorProduct.smul_tmul' _ s m).trans ?_)
    have e : collapse b (ι K V (b i)) * (show K[X] from s) = X * (show K[X] from s) := by
      rw [collapse_basis]
    exact congrArg (fun z : K[X] => (show (ModuleCat.restrictScalars (collapse b).toRingHom).obj
      (ModuleCat.of K[X] K[X]) from z) ⊗ₜ[SymmetricAlgebra K V] m) e
  | add x y hx hy => erw [LinearMap.map_add, hx, hy, smul_add]

/-- On `S̄ = K[t] ⊗_S S` the base change of multiplication by a simple root `α` is non-zero (it is
multiplication by `t` on `S̄ ≅ K[t]`; `1 ⊗ 1 ↦ t`).
Catalogue: rt-con-extension-scalars-m-m-s-k-t. -/
theorem extendScalarsCollapse_map_lsmul_ne_zero [Nontrivial K] (b : Module.Basis I K V) (i : I) :
    (extendScalarsCollapse b).map (ModuleCat.ofHom (LinearMap.lsmul (SymmetricAlgebra K V)
      (SymmetricAlgebra K V) (ι K V (b i)))) ≠ 0 := by
  intro h
  let R := (ModuleCat.restrictScalars (collapse b).toRingHom).obj (ModuleCat.of K[X] K[X])
  let x : R := show K[X] from 1
  let y : ModuleCat.of (SymmetricAlgebra K V) (SymmetricAlgebra K V) := (1 : SymmetricAlgebra K V)
  have h1 := congrArg (fun g => g.hom (x ⊗ₜ[SymmetricAlgebra K V] y)) h
  change x ⊗ₜ[SymmetricAlgebra K V] (ι K V (b i) • y) = 0 at h1
  have h2 := congrArg (TensorProduct.rid (SymmetricAlgebra K V) R) h1
  rw [TensorProduct.rid_tmul, map_zero] at h2
  have h3 : ((ι K V (b i) • y) • x : R) = show R from (X : K[X]) := by
    change collapse b (ι K V (b i) * 1) * 1 = X
    rw [mul_one, mul_one, collapse_basis]
  exact X_ne_zero (h3.symm.trans h2)

end SymmetricAlgebra.ScalarsSanity
