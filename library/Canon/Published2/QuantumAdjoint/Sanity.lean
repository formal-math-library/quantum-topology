import Canon.Published2.QuantumAdjoint
import Canon.Lemmas.QuantumGroup.AdjointAction
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.QuantumGroup.Grading
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.FinCases

/-!
# Tests of the quantum adjoint action of Chevalley generators

* The generators of `U_q(𝔤)` satisfy the relations, and elements of an algebra are the images of the
  generators under an algebra map exactly when they satisfy them.
* The operators `adE` and `adF` are the adjoint actions of `E i` and `F i` in the Hopf algebra
  `U_q(𝔤)`, and in every Hopf algebra with these coproducts.
* The weight spaces of `U_q(𝔤)` are the homogeneous parts of its grading, and weights add up.
* The adjoint operators satisfy the relations again.
* The quantum Serre relations say that generators of simple roots that are not joined commute, and
  for a simple edge that `adF`, applied twice, vanishes.
* Values: the vector representation of `U_q(𝔰𝔩₂)` and the adjoint action on its matrices. With
  `K = 1` the matrices fail the relations.
-/

namespace Published2.QuantumAdjointSanity

open QuantumGroup QuantumAdjoint

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-! ### The generators of a quantum group -/

section Uq

variable {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ}

/-- The generator `K μ` of `U_q(𝔤)` as a unit. -/
noncomputable def unitK (k : Type*) [Field k] (q : kˣ) (R : LatticeDatum C Λ) (μ : Λ) :
    (Uq k q R)ˣ :=
  ⟨Uq.K k q R μ, Uq.K k q R (-μ), Uq.K_mul_K_neg μ, Uq.K_neg_mul_K μ⟩

/-- The generators of `U_q(𝔤)` satisfy the relations. -/
theorem chevalleyRelations_uq : ChevalleyRelations q C (Uq.E k q R) (Uq.F k q R)
    fun i => unitK k q R (R.root i) where
  K_mul_K i j := Units.ext (Uq.K_comm _ _)
  K_mul_E i j := by
    change Uq.K k q R _ * Uq.E k q R j * Uq.K k q R _ = _
    rw [Uq.K_mul_E, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, R.pairing_root, zpow_mul,
      zpow_natCast]
  K_mul_F i j := by
    change Uq.K k q R _ * Uq.F k q R j * Uq.K k q R _ = _
    rw [Uq.K_mul_F, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, R.pairing_root,
      ← mul_neg, zpow_mul, zpow_natCast]
  E_mul_F_self i := Uq.E_mul_F_sub i
  E_mul_F i j h := Uq.E_mul_F_comm h
  qSerre_E i j h := Uq.qSerre_E h
  qSerre_F i j h := Uq.qSerre_F h

/-- In the Hopf algebra `U_q(𝔤)` the operator `adE` is the adjoint action of `E i`. -/
theorem adjoint_E (i : I) : Hopf.adjoint k (Uq.E k q R i) =
    adE k (Uq.E k q R i) (unitK k q R (R.root i)) :=
  LinearMap.ext (Uq.adjoint_E i)

/-- In the Hopf algebra `U_q(𝔤)` the operator `adF` is the adjoint action of `F i`. -/
theorem adjoint_F (i : I) : Hopf.adjoint k (Uq.F k q R i) =
    adF k (Uq.F k q R i) (unitK k q R (R.root i)) :=
  LinearMap.ext fun y => (Uq.adjoint_F i y).trans (by rw [← mul_assoc]; rfl)

end Uq

/-! ### Hopf algebras -/

section Hopf

open scoped TensorProduct

variable {H : Type*} [Ring H] [HopfAlgebra k H] {K : Hˣ} {E F : H}

/-- In a Hopf algebra with a group-like `K` and `Δ E = E ⊗ K + 1 ⊗ E` the operator `adE` is the
adjoint action of `E`. -/
theorem adjoint_of_comul_E (hK : IsGroupLikeElem k (K : H))
    (hE : Coalgebra.comul (R := k) E = E ⊗ₜ[k] (K : H) + 1 ⊗ₜ[k] E) :
    Hopf.adjoint k E = adE k E K :=
  LinearMap.ext fun y => (Hopf.adjoint_of_skewPrimitive hK hE y).trans
    (congrArg _ (Units.inv_eq_of_mul_eq_one_right hK.mul_antipode_cancel).symm)

/-- In a Hopf algebra with a group-like `K` and `Δ F = F ⊗ 1 + K⁻¹ ⊗ F` the operator `adF` is the
adjoint action of `F`. -/
theorem adjoint_of_comul_F (hK : IsGroupLikeElem k (↑K⁻¹ : H))
    (hF : Coalgebra.comul (R := k) F = F ⊗ₜ[k] (1 : H) + (↑K⁻¹ : H) ⊗ₜ[k] F) :
    Hopf.adjoint k F = adF k F K := by
  have h1 : Coalgebra.counit (R := k) F = 0 := by
    have h := Coalgebra.rTensor_counit_comul (R := k) (a := F)
    rw [hF, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hK.counit_eq_one] at h
    have h2 := congrArg (Coalgebra.counit (R := k)) (congrArg (TensorProduct.lid k H) h)
    simpa using h2
  have h2 : HopfAlgebra.antipode k (↑K⁻¹ : H) = K := by
    have := Units.inv_eq_of_mul_eq_one_right hK.mul_antipode_cancel
    rwa [inv_inv, eq_comm] at this
  have h3 : HopfAlgebra.antipode k F = -(K * F) := by
    have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) F
    rw [hF, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add, LinearMap.mul'_apply,
      LinearMap.mul'_apply, mul_one, h1, map_zero, h2] at h
    exact eq_neg_of_add_eq_zero_left h
  ext y
  rw [Hopf.adjoint_apply, hF, map_add, Hopf.adjointAux_tmul, Hopf.adjointAux_tmul,
    HopfAlgebra.antipode_one, mul_one, h3, mul_neg, ← sub_eq_add_neg, ← mul_assoc]
  rfl

end Hopf

/-! ### Weights -/

section Weight

variable {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ} {A : Type*} [Ring A] [Algebra k A]
  {E F : I → A} {K : I → Aˣ}

/-- `E j` has the weight `α_j`. -/
theorem E_mem_weightSpace (h : ChevalleyRelations q C E F K) (j : I) :
    E j ∈ weightSpace (k := k) q R K (R.root j) := fun i => by
  rw [h.K_mul_E, R.pairing_root, C.symm j i, zpow_mul, zpow_natCast]

/-- `F j` has the weight `-α_j`. -/
theorem F_mem_weightSpace (h : ChevalleyRelations q C E F K) (j : I) :
    F j ∈ weightSpace (k := k) q R K (-R.root j) := fun i => by
  rw [h.K_mul_F, map_neg, R.pairing_root, C.symm j i, ← mul_neg, zpow_mul, zpow_natCast]

/-- `K j` has the weight `0`. -/
theorem K_mem_weightSpace (h : ChevalleyRelations q C E F K) (j : I) :
    (K j : A) ∈ weightSpace (k := k) q R K 0 := fun i => by
  rw [map_zero, zpow_zero, Units.val_one, one_smul, ← Units.val_mul, h.K_mul_K, Units.val_mul,
    Units.mul_inv_cancel_right]

/-- Weights add up in products. -/
theorem mul_mem_weightSpace {μ ν : Λ} {y z : A} (hy : y ∈ weightSpace (k := k) q R K μ)
    (hz : z ∈ weightSpace (k := k) q R K ν) : y * z ∈ weightSpace (k := k) q R K (μ + ν) :=
  fun i => by
    have e : (K i : A) * (y * z) * ↑(K i)⁻¹ = (K i * y * ↑(K i)⁻¹) * (K i * z * ↑(K i)⁻¹) := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [e, hy i, hz i, smul_mul_smul_comm, map_add, zpow_add, Units.val_mul]

/-- The adjoint action of `E i` raises the weight by `α_i`. -/
theorem adE_mem_weightSpace (h : ChevalleyRelations q C E F K) (i : I) {μ : Λ} {y : A}
    (hy : y ∈ weightSpace (k := k) q R K μ) :
    adE k (E i) (K i) y ∈ weightSpace (k := k) q R K (R.root i + μ) := by
  have h1 : (↑(K i)⁻¹ : A) ∈ weightSpace (k := k) q R K 0 := fun j => by
    rw [map_zero, zpow_zero, Units.val_one, one_smul, ← Units.val_mul,
      ((show Commute (K j) (K i) from h.K_mul_K j i).inv_right).eq, Units.val_mul,
      Units.mul_inv_cancel_right]
  have h2 := mul_mem_weightSpace (sub_mem (mul_mem_weightSpace (E_mem_weightSpace h i) hy)
    (add_comm μ (R.root i) ▸ mul_mem_weightSpace hy (E_mem_weightSpace h i))) h1
  rwa [add_zero] at h2

end Weight

section Grading

variable {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ}

/-- The homogeneous part of degree `μ` of `U_q(𝔤)`, spanned by products of generators, has the
weight `μ`. -/
theorem gradedPart_le_weightSpace (μ : Λ) :
    Uq.gradedPart k q R μ ≤ weightSpace q R (fun i => unitK k q R (R.root i)) μ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, rfl, rfl⟩
  induction l with
  | nil =>
    intro i
    rw [List.map_nil, List.map_nil, List.sum_nil, map_zero, List.prod_nil, mul_one,
      Units.mul_inv, zpow_zero, Units.val_one, one_smul]
  | cons s l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.prod_cons]
    refine mul_mem_weightSpace ?_ ih
    rcases s with i | i | μ
    · exact E_mem_weightSpace chevalleyRelations_uq i
    · exact F_mem_weightSpace chevalleyRelations_uq i
    · intro i
      change Uq.K k q R _ * Uq.K k q R μ * Uq.K k q R _ = ((q ^ R.pairing i 0 : kˣ) : k) •
        Uq.K k q R μ
      rw [Uq.K_mul_K, Uq.K_mul_K, map_zero, zpow_zero, Units.val_one, one_smul, add_right_comm,
        add_neg_cancel, zero_add]

/-- If `q` is no root of unity and the pairings with the simple roots separate the elements of the
lattice, then the weight spaces of `U_q(𝔤)` are the homogeneous parts of its grading. -/
theorem weightSpace_uq (hq : ∀ n : ℤ, q ^ n = 1 → n = 0)
    (hR : ∀ μ, (∀ i, R.pairing i μ = 0) → μ = 0) (μ : Λ) :
    weightSpace q R (fun i => unitK k q R (R.root i)) μ = Uq.gradedPart k q R μ := by
  classical
  refine le_antisymm (fun y hy => ?_) (gradedPart_le_weightSpace μ)
  have key : ∀ ν, ν ≠ μ → Uq.degreeProj k q R ν y = 0 := by
    intro ν hν
    have h1 : ∃ i, R.pairing i ν ≠ R.pairing i μ := by
      by_contra h
      push Not at h
      exact hν (sub_eq_zero.1 (hR _ fun i => by rw [map_sub, h i, sub_self]))
    obtain ⟨i, hi⟩ := h1
    have h2 : ∀ x : Uq k q R, Uq.degreeProj k q R ν
        (Uq.K k q R (R.root i) * x * Uq.K k q R (-R.root i)) =
          ((q ^ R.pairing i ν : kˣ) : k) • Uq.degreeProj k q R ν x := by
      intro x
      have hx : x ∈ iSup (Uq.gradedPart k q R) := Uq.iSup_gradedPart_eq_top k q R ▸ trivial
      induction hx using Submodule.iSup_induction' with
      | mem δ z hz =>
        have h3 := gradedPart_le_weightSpace δ hz i
        change Uq.K k q R _ * z * Uq.K k q R _ = _ at h3
        rw [h3, map_smul, Uq.degreeProj_of_mem k q R hz]
        split_ifs with h
        · rw [h]
        · rw [smul_zero, smul_zero]
      | zero => rw [mul_zero, zero_mul, map_zero, smul_zero]
      | add x y _ _ hx hy => rw [mul_add, add_mul, map_add, map_add, hx, hy, smul_add]
    have h3 := h2 y
    have h4 := hy i
    change Uq.K k q R _ * y * Uq.K k q R _ = _ at h4
    rw [h4, map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h3
    refine h3.resolve_left fun h => hi ?_
    have h5 : q ^ (R.pairing i μ - R.pairing i ν) = 1 := by
      rw [zpow_sub, Units.ext h, mul_inv_cancel]
    exact (sub_eq_zero.1 (hq _ h5)).symm
  rw [← Uq.sum_coeff_degreeHom k q R y]
  refine Submodule.sum_mem _ fun ν _ => ?_
  by_cases h : ν = μ
  · exact h ▸ Uq.coeff_degreeHom_mem k q R y ν
  · exact (key ν h : ((Uq.degreeHom k q R) y).coeff ν = 0) ▸ Submodule.zero_mem _

end Grading

/-! ### Representations of the quantum group -/

section Hom

variable {A : Type*} [Ring A] [Algebra k A] {E F : I → A} {K : I → Aˣ}

open scoped IsMulCommutative in
/-- Commuting units `K i` extend to a multiplicative family indexed by the root lattice. -/
theorem exists_monomials (h : ∀ i j, K i * K j = K j * K i) : ∃ κ : (I →₀ ℤ) → Aˣ,
    κ 0 = 1 ∧ (∀ μ ν, κ (μ + ν) = κ μ * κ ν) ∧ ∀ i, κ (Finsupp.single i 1) = K i := by
  have := Subgroup.isMulCommutative_closure (k := Set.range K)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  let φ : (I →₀ ℤ) →+ Additive (Subgroup.closure (Set.range K)) := Finsupp.liftAddHom fun i =>
    zmultiplesHom _ (Additive.ofMul ⟨K i, Subgroup.subset_closure ⟨i, rfl⟩⟩)
  refine ⟨fun μ => (φ μ).toMul, ?_, fun μ ν => ?_, fun i => ?_⟩
  · simp
  · simp
  · simp [φ]

/-- If conjugation by the units `K i` multiplies an element by a power of `q`, then so does
conjugation by the monomials in them. -/
theorem monomial_mul {κ : (I →₀ ℤ) → Aˣ} (h0 : κ 0 = 1) (hκ : ∀ μ ν, κ (μ + ν) = κ μ * κ ν)
    (p : (I →₀ ℤ) →+ ℤ) {x : A} (hx : ∀ i, (κ (Finsupp.single i 1) : A) * x =
      ((q ^ p (Finsupp.single i 1) : kˣ) : k) • (x * κ (Finsupp.single i 1))) (μ : I →₀ ℤ) :
    (κ μ : A) * x = ((q ^ p μ : kˣ) : k) • (x * κ μ) := by
  have hadd : ∀ μ ν, (κ μ : A) * x = ((q ^ p μ : kˣ) : k) • (x * κ μ) →
      (κ ν : A) * x = ((q ^ p ν : kˣ) : k) • (x * κ ν) →
      (κ (μ + ν) : A) * x = ((q ^ p (μ + ν) : kˣ) : k) • (x * κ (μ + ν)) := by
    intro μ ν hμ hν
    rw [hκ, Units.val_mul, mul_assoc, hν, mul_smul_comm, ← mul_assoc, hμ, smul_mul_assoc, smul_smul,
      mul_assoc, map_add, add_comm (p μ), zpow_add, Units.val_mul]
  have hneg : ∀ μ, (κ μ : A) * x = ((q ^ p μ : kˣ) : k) • (x * κ μ) →
      (κ (-μ) : A) * x = ((q ^ p (-μ) : kˣ) : k) • (x * κ (-μ)) := by
    intro μ hμ
    have h1 : κ (-μ) = (κ μ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hκ, neg_add_cancel, h0])
    rw [h1, map_neg, zpow_neg, Units.inv_mul_eq_iff_eq_mul, mul_smul_comm, ← mul_assoc, hμ,
      smul_mul_assoc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
      Units.mul_inv_cancel_right]
  induction μ using Finsupp.induction_linear with
  | zero => rw [h0, map_zero, zpow_zero, Units.val_one, Units.val_one, one_smul, one_mul, mul_one]
  | add μ ν hμ hν => exact hadd μ ν hμ hν
  | single i n =>
    induction n using Int.induction_on with
    | zero =>
      rw [Finsupp.single_zero, h0, map_zero, zpow_zero, Units.val_one, Units.val_one, one_smul,
        one_mul, mul_one]
    | succ n ih => exact Finsupp.single_add (M := ℤ) i n 1 ▸ hadd _ _ ih (hx i)
    | pred n ih =>
      rw [sub_eq_add_neg, Finsupp.single_add, Finsupp.single_neg i (1 : ℤ)]
      exact hadd _ _ ih (hneg _ (hx i))

/-- An algebra map that sends `K_i` to `K i` sends its inverse to the inverse of `K i`. -/
theorem map_K_neg {f : Uq k q (RootDatum.rootLattice C) →ₐ[k] A}
    (hK : ∀ i, f (Uq.K k q _ (Finsupp.single i 1)) = K i) (i : I) :
    f (Uq.K k q _ (-Finsupp.single i 1)) = (↑(K i)⁻¹ : A) :=
  (Units.inv_eq_of_mul_eq_one_right (by rw [← hK, ← map_mul, Uq.K_mul_K_neg, map_one])).symm

/-- The elements are the images of the generators of `U_q(𝔤)`, with the root lattice for its torus
part, under an algebra map exactly when they satisfy the relations. -/
theorem exists_algHom_iff : (∃ f : Uq k q (RootDatum.rootLattice C) →ₐ[k] A,
      (∀ i, f (Uq.E k q _ i) = E i) ∧ (∀ i, f (Uq.F k q _ i) = F i) ∧
        ∀ i, f (Uq.K k q _ (Finsupp.single i 1)) = K i) ↔ ChevalleyRelations q C E F K := by
  constructor
  · rintro ⟨f, hE, hF, hK⟩
    have hK' := map_K_neg hK
    have h := chevalleyRelations_uq (k := k) (q := q) (R := RootDatum.rootLattice C)
    refine ⟨fun i j => Units.ext ?_, fun i j => ?_, fun i j => ?_, fun i => ?_, fun i j hij => ?_,
      fun i j hij => ?_, fun i j hij => ?_⟩
    · rw [Units.val_mul, Units.val_mul, ← hK, ← hK, ← map_mul, ← map_mul, Uq.K_comm]
    · have h1 := congrArg f (h.K_mul_E i j)
      rw [map_mul, map_mul, map_smul, hE] at h1
      rw [← hK, ← hK']
      exact h1
    · have h1 := congrArg f (h.K_mul_F i j)
      rw [map_mul, map_mul, map_smul, hF] at h1
      rw [← hK, ← hK']
      exact h1
    · have h1 := congrArg f (h.E_mul_F_self i)
      rw [map_sub, map_mul, map_mul, map_smul, map_sub, hE, hF] at h1
      rw [← hK', ← hK]
      exact h1
    · rw [← hE, ← hF, ← map_mul, ← map_mul, Uq.E_mul_F_comm hij]
    · rw [← hE, ← hE, ← map_qSerre, Uq.qSerre_E hij, map_zero]
    · rw [← hF, ← hF, ← map_qSerre, Uq.qSerre_F hij, map_zero]
  · intro h
    obtain ⟨κ, h0, hκ, hK⟩ := exists_monomials h.K_mul_K
    have hneg : ∀ i, κ (-Finsupp.single i 1) = (K i)⁻¹ := fun i =>
      eq_inv_of_mul_eq_one_left (by rw [← hK, ← hκ, neg_add_cancel, h0])
    refine ⟨Uq.lift E F (fun μ => (κ μ : A)) (by rw [h0, Units.val_one])
      (fun μ ν => by rw [hκ, Units.val_mul]) (fun μ i => ?_) (fun μ i => ?_) (fun i => ?_)
      h.E_mul_F h.qSerre_E h.qSerre_F,
      fun i => Uq.lift_E .., fun i => Uq.lift_F .., fun i => (Uq.lift_K ..).trans (by rw [hK])⟩
    · refine monomial_mul h0 hκ _ (fun j => ?_) μ
      have h1 := h.K_mul_E j i
      rw [← hK, Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc] at h1
      rw [h1, show (RootDatum.rootLattice C).pairing i (Finsupp.single j 1) = _ from
        (RootDatum.rootLattice C).pairing_root j i, zpow_mul, zpow_natCast]
    · refine monomial_mul h0 hκ (-(RootDatum.rootLattice C).pairing i) (fun j => ?_) μ
      have h1 := h.K_mul_F j i
      rw [← hK, Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc] at h1
      rw [h1, AddMonoidHom.neg_apply,
        show (RootDatum.rootLattice C).pairing i (Finsupp.single j 1) = _ from
        (RootDatum.rootLattice C).pairing_root j i, ← mul_neg, zpow_mul, zpow_natCast]
    · have h1 := h.E_mul_F_self i
      rw [← hneg, ← hK] at h1
      exact h1

/-- Conjugation by a unit, the adjoint action of a group-like element, as an invertible operator. -/
noncomputable def adK (k : Type*) [Field k] {A : Type*} [Ring A] [Algebra k A] (K : Aˣ) :
    (Module.End k A)ˣ where
  val := LinearMap.mulLeft k (K : A) ∘ₗ LinearMap.mulRight k (↑K⁻¹ : A)
  inv := LinearMap.mulLeft k (↑K⁻¹ : A) ∘ₗ LinearMap.mulRight k (K : A)
  val_inv := by ext y; simp [mul_assoc]
  inv_val := by ext y; simp [mul_assoc]

open scoped TensorProduct in
/-- The adjoint operators of elements with these relations satisfy the same relations: the quantum
adjoint action `x ▷ y = ∑ f x₁ * y * f (S x₂)` along an algebra map `f` is a representation. -/
theorem chevalleyRelations_ad (h : ChevalleyRelations q C E F K) :
    ChevalleyRelations q C (fun i => adE k (E i) (K i)) (fun i => adF k (F i) (K i))
      fun i => adK k (K i) := by
  obtain ⟨f, hE, hF, hK⟩ := exists_algHom_iff.2 h
  have hK' := map_K_neg hK
  have hr : ∀ i, (RootDatum.rootLattice C).root i = Finsupp.single i 1 := fun _ => rfl
  refine exists_algHom_iff.1 ⟨(AlgHom.mulLeftRight k A).comp ((Algebra.TensorProduct.map f
    (f.op.comp (Uq.antipode k q _))).comp (Uq.comul k q _)), fun i => ?_, fun i => ?_, fun i => ?_⟩
  · ext y
    simp [hr, hE, hK', AlgHom.op, adE, add_mul, mul_assoc, sub_eq_add_neg]
  · ext y
    simp [hr, hF, hK, hK', AlgHom.op, adF, mul_assoc, sub_eq_add_neg]
  · ext y
    simp [hK, hK', AlgHom.op, adK, mul_assoc]

/-- For simple roots that are not joined the raising elements commute, and so do the lowering
elements. -/
theorem comm_of_cartan_eq_zero (h : ChevalleyRelations q C E F K) {i j : I} (hne : i ≠ j)
    (hij : C.cartan i j = 0) : E i * E j = E j * E i ∧ F i * F j = F j * F i := by
  have hE := h.qSerre_E i j hne
  have hF := h.qSerre_F i j hne
  rw [show C.serreExp i j = 1 by rw [CartanDatum.serreExp, hij]; rfl] at hE hF
  constructor
  · simpa [qSerre, Finset.sum_range_succ, ← sub_eq_add_neg, sub_eq_zero] using hE
  · simpa [qSerre, Finset.sum_range_succ, ← sub_eq_add_neg, sub_eq_zero] using hF

/-- Conjugation of `F j` by the inverse of `K i`. -/
theorem inv_mul_F_mul (h : ChevalleyRelations q C E F K) (i j : I) :
    ↑(K i)⁻¹ * F j * K i = (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) • F j := by
  have h2 := h.K_mul_F i j
  rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc] at h2
  rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul, mul_smul_comm, h2, smul_smul, ← Units.val_mul,
    zpow_neg, mul_inv_cancel, Units.val_one, one_smul]

/-- If conjugation by `K⁻¹` multiplies `F` by `v ^ 2` and `F'` by `v⁻¹`, as for two simple roots
joined by a single edge, then the quantum Serre element of `F` and `F'` is the result of the adjoint
action of `F`, applied twice to `F'`. -/
theorem adF_adF {F F' : A} {K : Aˣ} {v : kˣ} (hF : ↑K⁻¹ * F * K = ((v ^ (2 : ℤ) : kˣ) : k) • F)
    (hF' : ↑K⁻¹ * F' * K = ((v ^ (-1 : ℤ) : kˣ) : k) • F') :
    adF k F K (adF k F K F') = qSerre k v 2 F F' := by
  have hv : ((v ^ (2 : ℤ) : kˣ) : k) * ((v ^ (-1 : ℤ) : kˣ) : k) = v := by
    rw [← Units.val_mul, ← zpow_add]
    norm_num
  have h1 : ↑K⁻¹ * (F * F') * K = (v : k) • (F * F') := by
    calc _ = (↑K⁻¹ * F * K) * (↑K⁻¹ * F' * K) := by
          simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [hF, hF', smul_mul_smul_comm, hv]
  have h2 : ↑K⁻¹ * (F' * F) * K = (v : k) • (F' * F) := by
    calc _ = (↑K⁻¹ * F' * K) * (↑K⁻¹ * F * K) := by
          simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [hF, hF', smul_mul_smul_comm, mul_comm, hv]
  have h3 : adF k F K F' = F * F' - ((v ^ (-1 : ℤ) : kˣ) : k) • (F' * F) := by
    change F * F' - ↑K⁻¹ * F' * K * F = _
    rw [hF', smul_mul_assoc]
  rw [h3, map_sub, map_smul]
  change F * (F * F') - ↑K⁻¹ * (F * F') * K * F -
    ((v ^ (-1 : ℤ) : kˣ) : k) • (F * (F' * F) - ↑K⁻¹ * (F' * F) * K * F) = _
  rw [h1, h2]
  simp only [qSerre, Finset.sum_range_succ, Finset.sum_range_zero, qBinomial_zero_right,
    qBinomial_self, qBinomial_one_right]
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl, qInt_two, zpow_neg_one, smul_mul_assoc, smul_mul_assoc,
    smul_sub, smul_smul, ← Units.val_mul, inv_mul_cancel]
  simp only [pow_zero, pow_one, pow_two, one_mul, mul_one, Units.val_one, one_smul, neg_mul,
    neg_smul, add_smul, Nat.sub_self, zero_add, tsub_zero, Nat.add_one_sub_one, neg_neg, mul_assoc]
  abel

/-- For simple roots joined by a single edge the adjoint action of `F i`, applied twice, kills
`F j`. -/
theorem adF_adF_F (h : ChevalleyRelations q C E F K) {i j : I} (hij : C.cartan i j = -1) :
    adF k (F i) (K i) (adF k (F i) (K i) (F j)) = 0 := by
  have hne : i ≠ j := by
    rintro rfl
    rw [C.cartan_diag] at hij
    omega
  have h1 := h.qSerre_F i j hne
  rw [show C.serreExp i j = 2 by rw [CartanDatum.serreExp, hij]; rfl] at h1
  rw [adF_adF (C.cartan_diag i ▸ inv_mul_F_mul h i i) (hij ▸ inv_mul_F_mul h i j), h1]

end Hom

/-! ### The vector representation of `U_q(𝔰𝔩₂)` -/

section SlTwo

/-- The inverse of the diagonal matrix with entries `q` and `q⁻¹`. -/
theorem val_inv_diag {K : (Matrix (Fin 2) (Fin 2) k)ˣ}
    (hK : K.val = !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)]) :
    (K⁻¹).val = !![((q⁻¹ : kˣ) : k), 0; 0, (q : k)] := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hK, Matrix.one_fin_two]
  simp

/-- The matrices of the vector representation of `U_q(𝔰𝔩₂)` satisfy the relations. -/
theorem chevalleyRelations_vector (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0)
    (K : (Matrix (Fin 2) (Fin 2) k)ˣ) (hK : K.val = !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)]) :
    ChevalleyRelations q (CartanDatum.typeA 1) (fun _ => !![(0 : k), 1; 0, 0])
      (fun _ => !![(0 : k), 0; 1, 0]) fun _ => K where
  K_mul_K _ _ := rfl
  K_mul_E i j := by
    rw [Subsingleton.elim j i, (CartanDatum.typeA 1).cartan_diag,
      show (CartanDatum.typeA 1).d i = 1 from rfl, pow_one, hK, val_inv_diag hK]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [zpow_ofNat, pow_two]
  K_mul_F i j := by
    rw [Subsingleton.elim j i, (CartanDatum.typeA 1).cartan_diag,
      show (CartanDatum.typeA 1).d i = 1 from rfl, pow_one, zpow_neg, hK, val_inv_diag hK]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [zpow_ofNat, pow_two]
  E_mul_F_self i := by
    have hq' : (q : k) - (q : k)⁻¹ ≠ 0 := by simpa using hq
    rw [show (CartanDatum.typeA 1).d i = 1 from rfl, pow_one, hK, val_inv_diag hK]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hq']
    rw [← neg_sub (q : k), mul_neg, inv_mul_cancel₀ hq']
  E_mul_F i j hij := absurd (Subsingleton.elim i j) hij
  qSerre_E i j hij := absurd (Subsingleton.elim i j) hij
  qSerre_F i j hij := absurd (Subsingleton.elim i j) hij

/-- The adjoint action of `E` on the matrices of the vector representation: it sends `F` to a
diagonal matrix, this matrix to a multiple of `E`, and `E` to zero. -/
theorem adE_vector (K : (Matrix (Fin 2) (Fin 2) k)ˣ)
    (hK : K.val = !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)]) :
    adE k !![(0 : k), 1; 0, 0] K !![0, 0; 1, 0] = !![((q⁻¹ : kˣ) : k), 0; 0, -(q : k)] ∧
    adE k !![(0 : k), 1; 0, 0] K !![((q⁻¹ : kˣ) : k), 0; 0, -(q : k)] =
      !![0, -((q : k) ^ 2 + 1); 0, 0] ∧
    adE k !![(0 : k), 1; 0, 0] K !![0, 1; 0, 0] = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [adE, val_inv_diag hK]
  rw [sub_mul, inv_mul_cancel₀ q.ne_zero]
  ring

/-- The nilpotent matrices of the vector representation do not satisfy the relations with
`K = 1`. -/
theorem not_chevalleyRelations_one (hq : (q : k) ^ 2 ≠ 1) :
    ¬ ChevalleyRelations q (CartanDatum.typeA 1) (fun _ => !![(0 : k), 1; 0, 0])
      (fun _ => !![(0 : k), 0; 1, 0]) fun _ => 1 := by
  intro h
  have h1 := congrFun (congrFun (h.K_mul_E 0 0) 0) 1
  rw [(CartanDatum.typeA 1).cartan_diag, show (CartanDatum.typeA 1).d 0 = 1 from rfl, pow_one,
    zpow_ofNat] at h1
  simp at h1
  exact hq h1.symm

/-- In a field the elements `E = 1`, `F = 0` and `K = 1` do not satisfy the relations: `K` commutes
with `E` instead of having weight two. -/
theorem not_chevalleyRelations_zero_F (q : ℚˣ) (hq : (q : ℚ) ^ 2 ≠ 1) :
    ¬ ChevalleyRelations q (CartanDatum.typeA 1) (fun _ => (1 : ℚ)) (fun _ => 0) fun _ => 1 := by
  intro h
  have h1 := h.K_mul_E 0 0
  rw [(CartanDatum.typeA 1).cartan_diag, show (CartanDatum.typeA 1).d 0 = 1 from rfl, pow_one,
    zpow_ofNat] at h1
  simp at h1
  exact hq h1.symm

/-- Two involutions that do not commute do not satisfy the relations with `E = F = 0`. -/
theorem not_chevalleyRelations_involutions (q : ℚˣ) (K : Fin 2 → (Matrix (Fin 2) (Fin 2) ℚ)ˣ)
    (h0 : (K 0).val = !![1, 0; 0, -1]) (h1 : (K 1).val = !![0, 1; 1, 0]) :
    ¬ ChevalleyRelations q (CartanDatum.typeA 2) (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℚ))
      (fun _ => 0) K := by
  intro h
  have h2 : (K 0).val * (K 1).val = (K 1).val * (K 0).val := congrArg Units.val (h.K_mul_K 0 1)
  rw [h0, h1] at h2
  have h3 := congrFun (congrFun h2 0) 1
  norm_num at h3

/-- Values at `q = 2`: the adjoint action of the raising matrix on the lowering one, and of the
lowering matrix on the raising one. -/
theorem ad_matrix (K : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) (hK : K.val = !![2, 0; 0, 2⁻¹]) :
    adE ℚ !![0, 1; 0, 0] K !![0, 0; 1, 0] = !![2⁻¹, 0; 0, -2] ∧
      adF ℚ !![0, 0; 1, 0] K !![0, 1; 0, 0] = !![-4⁻¹, 0; 0, 1] := by
  have h : (K⁻¹).val = !![2⁻¹, 0; 0, 2] := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hK, Matrix.one_fin_two]
    norm_num
  refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;> norm_num [adE, adF, hK, h]

/-- At `q = 2` the raising matrix has the weight `α` and not the weight `-α`. -/
theorem weight_matrix (q : ℚˣ) (hq : (q : ℚ) = 2) (K : (Matrix (Fin 2) (Fin 2) ℚ)ˣ)
    (hK : K.val = !![2, 0; 0, 2⁻¹]) :
    !![0, 1; 0, 0] ∈ weightSpace q (RootDatum.rootLattice (CartanDatum.typeA 1)) (fun _ => K)
        (Finsupp.single 0 1) ∧
      !![0, 1; 0, 0] ∉ weightSpace q (RootDatum.rootLattice (CartanDatum.typeA 1)) (fun _ => K)
        (Finsupp.single 0 (-1)) := by
  have h : (K⁻¹).val = !![2⁻¹, 0; 0, 2] := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hK, Matrix.one_fin_two]
    norm_num
  have h1 : ∀ n : ℤ, (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0 (Finsupp.single 0 n) =
      n * 2 := fun n => by
    have h2 := (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing_root 0 0
    rw [CartanDatum.cartan_diag, show (CartanDatum.typeA 1).d 0 = 1 from rfl, Nat.cast_one,
      one_mul] at h2
    rw [← Finsupp.smul_single_one, map_zsmul, smul_eq_mul]
    exact congrArg (n * ·) h2
  refine ⟨fun i => ?_, fun h2 => ?_⟩
  · rw [Subsingleton.elim i 0, h1, hK, h]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [hq]
  · have h3 := congrFun (congrFun (h2 0) 0) 1
    rw [h1, hK, h] at h3
    norm_num [hq] at h3

end SlTwo

end Published2.QuantumAdjointSanity
