/-
Tests for the companion skew derivation `e''_i` of the negative part of a quantum group.
-/
import Canon.Published3.QuantumGroup.HalfMaps
import Canon.Published3.QuantumGroup.Symmetries.Sanity
import Canon.Lemmas.QuantumGroup.SkewDerivation
import Canon.Lemmas.QuantumGroup.LusztigOperators
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.TriangularDecomposition
import Canon.Lemmas.Crystal.UqCommutatorDer
import Canon.Lemmas.StandardForms.CanonicalBasis.NegativePart

/-!
# Tests for `e''_i`

The companion derivation is tested on the generators, on powers and products, against Lusztig's
`r_i`, and by the commutator formula of the quantum group, which has the pair `(e''_i, e'_i)` as its
only solution.
-/

namespace Published3

namespace HalfMapsSanity

open scoped TensorProduct

open _root_.QuantumGroup _root_.QuantumGroup.LusztigAlgebraB LusztigAlgebra

variable {I : Type*} (C : CartanDatum I)

/-- `e''_i (1) = 0`. -/
theorem companionDer_one (i : I) : companionDer C i 1 = 0 := by
  show bar C (der C i (bar C 1)) = 0
  rw [map_one, der_one, map_zero]

open Classical in
/-- The rule on a product with a generator: `e''_i (θ_j P) = δ_ij P + q^(i·j) θ_j e''_i (P)`. -/
theorem companionDer_theta_mul (i j : I) (P : LusztigAlgebraB C) :
    companionDer C i (theta C j * P) = (if j = i then P else 0) +
      ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) • (theta C j * companionDer C i P) := by
  show bar C (der C i (bar C (theta C j * P))) = _ +
    ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) • (theta C j * bar C (der C i (bar C P)))
  rw [map_mul, bar_theta, der_theta_mul, map_add, LusztigAlgebraB.bar_smul, map_mul, bar_theta,
    ratFuncBar_X_zpow, neg_neg]
  split_ifs <;> simp

open Classical in
/-- On the generators: `e''_i (θ_j) = δ_ij`. -/
theorem companionDer_theta (i j : I) :
    companionDer C i (theta C j) = if j = i then 1 else 0 := by
  have h := companionDer_theta_mul C i j 1
  rw [mul_one, companionDer_one, mul_zero, smul_zero, add_zero] at h
  exact h

/-- The product rule: `e''_i (P P') = e''_i (P) P' + q^(i·ν) P e''_i (P')` for `P` of weight `ν`. -/
theorem companionDer_mul (i : I) (ν : I →₀ ℕ) (P P' : LusztigAlgebraB C)
    (hP : P ∈ weightSpace C ν) :
    companionDer C i (P * P') = companionDer C i P * P' +
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun j n => (n : ℤ) * C.pairing i j)) •
        (P * companionDer C i P') := by
  show bar C (der C i (bar C (P * P'))) = bar C (der C i (bar C P)) * P' +
    ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun j n => (n : ℤ) * C.pairing i j)) •
      (P * bar C (der C i (bar C P')))
  rw [map_mul, der_mul_of_mem_weightSpace C i (bar_mem_weightSpace C hP), map_add, map_mul,
    LusztigAlgebraB.bar_smul, map_mul, LusztigAlgebraB.bar_bar, LusztigAlgebraB.bar_bar,
    ratFuncBar_X_zpow, neg_neg]

/-- On powers: `e''_i (θ_i ^ n) = (1 + q_i ^ 2 + ⋯ + q_i ^ (2 n - 2)) θ_i ^ (n - 1)`, with
`q_i = q ^ (d i)`. -/
theorem companionDer_theta_pow (i : I) (n : ℕ) :
    companionDer C i (theta C i ^ n) =
      (∑ s ∈ Finset.range n, ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * s)) •
        theta C i ^ (n - 1) := by
  classical
  have hii : C.pairing i i = ((C.d i * 2 : ℕ) : ℤ) := by
    rw [CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  induction n with
  | zero => rw [pow_zero, companionDer_one, Finset.range_zero, Finset.sum_empty, zero_smul]
  | succ n ih =>
    rw [pow_succ', companionDer_theta_mul, if_pos rfl, ih, hii, zpow_natCast, mul_smul_comm,
      smul_smul, Finset.sum_range_succ', add_smul, mul_zero, pow_zero, one_smul, add_comm,
      Nat.add_sub_cancel]
    congr 1
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, ← pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring

/-- Against Lusztig's right skew derivation: `e''_i (P) = q^(i·ν) r_i (P)` for `P` of weight
`ν + i`. -/
theorem companionDer_eq_derRight (i : I) (ν : I →₀ ℕ) (P : LusztigAlgebraB C)
    (hP : P ∈ weightSpace C (ν + Finsupp.single i 1)) :
    companionDer C i P =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun j n => (n : ℤ) * C.pairing i j)) •
        derRight C i P := by
  have h1 : companionDer C i P =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) • derRight C i (twistInv C i P) := by
    induction P using LusztigAlgebraB.induction_on with
    | h a =>
      show bar C (der C i (bar C (mk C a))) = _
      rw [bar_mk, der_mk, bar_mk, LusztigFree.bar_der_bar, map_smul, twistInv_mk, derRight_mk]
  have h2 := congrArg (twistInv C i) (twist_of_mem_weightSpace C i hP)
  rw [twistInv_twist, map_smul] at h2
  have h3 : ((ν + Finsupp.single i 1).sum fun j n => (n : ℤ) * C.pairing i j) =
      (ν.sum fun j n => (n : ℤ) * C.pairing i j) + C.pairing i i := by
    rw [Finsupp.sum_add_index' (fun j => by simp) (fun j a b => by push_cast; ring),
      Finsupp.sum_single_index (by simp)]
    simp
  have h4 : derRight C i P = ((RatFunc.X : RatFunc ℚ) ^
      (-((ν.sum fun j n => (n : ℤ) * C.pairing i j) + C.pairing i i))) •
        derRight C i (twistInv C i P) := by
    rw [← h3, ← map_smul, ← h2]
  rw [h1, h4, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero]
  congr 2
  ring

/-- For every element of the lattice there is a linear form on the quantum group that is one on
the torus element of it and zero on the others. -/
theorem exists_dual_K {I Λ k : Type*} [AddCommGroup Λ] [Field k] (q : kˣ) {C : CartanDatum I}
    (R : LatticeDatum C Λ) (μ : Λ) :
    ∃ f : Uq k q R →ₗ[k] k, f (Uq.K k q R μ) = 1 ∧ ∀ ν, ν ≠ μ → f (Uq.K k q R ν) = 0 := by
  classical
  have hli := Uq.linearIndependent_K k q R
  obtain ⟨f, hf⟩ := LinearMap.exists_extend
    ((Finsupp.lapply μ : (Λ →₀ k) →ₗ[k] k) ∘ₗ hli.repr)
  have h : ∀ ν, f (Uq.K k q R ν) = Finsupp.single ν (1 : k) μ := fun ν => by
    have h1 := LinearMap.congr_fun hf ⟨Uq.K k q R ν, Submodule.subset_span ⟨ν, rfl⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hli.repr_eq_single ν _ rfl] at h1
    exact h1
  exact ⟨f, by rw [h, Finsupp.single_eq_same], fun ν hν => by
    rw [h, Finsupp.single_eq_of_ne (Ne.symm hν)]⟩

/-- If `a K_μ = b K_ν` for `a`, `b` in the negative part and `μ ≠ ν`, then `a = 0`. -/
theorem eq_zero_of_mul_K_eq {I Λ k : Type*} [AddCommGroup Λ] [Field k] (q : kˣ)
    {C : CartanDatum I} (R : LatticeDatum C Λ) {μ ν : Λ} (h : μ ≠ ν) {a b : Uq k q R}
    (ha : a ∈ Algebra.adjoin k (Set.range (Uq.F k q R)))
    (hb : b ∈ Algebra.adjoin k (Set.range (Uq.F k q R)))
    (hab : a * Uq.K k q R μ = b * Uq.K k q R ν) : a = 0 := by
  obtain ⟨φ, hφ⟩ := Uq.exists_triangular_equiv k q R
  obtain ⟨f, hf, hf'⟩ := exists_dual_K q R μ
  obtain ⟨g, hg, -⟩ := exists_dual_K q R 0
  rw [Uq.K_zero] at hg
  have hK : ∀ μ, Uq.K k q R μ ∈ Algebra.adjoin k (Set.range (Uq.K k q R)) := fun μ =>
    Algebra.subset_adjoin ⟨μ, rfl⟩
  have h1 := φ.injective (a₁ := ((⟨a, ha⟩ : Algebra.adjoin k (Set.range (Uq.F k q R))) ⊗ₜ[k]
      (⟨_, hK μ⟩ : Algebra.adjoin k (Set.range (Uq.K k q R)))) ⊗ₜ[k] 1)
    (a₂ := ((⟨b, hb⟩ : Algebra.adjoin k (Set.range (Uq.F k q R))) ⊗ₜ[k]
      (⟨_, hK ν⟩ : Algebra.adjoin k (Set.range (Uq.K k q R)))) ⊗ₜ[k] 1)
    (by rw [hφ, hφ]; simpa using hab)
  have h2 := congrArg ((TensorProduct.rid k _).toLinearMap ∘ₗ
    TensorProduct.map ((TensorProduct.rid k _).toLinearMap ∘ₗ TensorProduct.map LinearMap.id
      (f ∘ₗ (Algebra.adjoin k (Set.range (Uq.K k q R))).val.toLinearMap))
      (g ∘ₗ (Algebra.adjoin k (Set.range (Uq.E k q R))).val.toLinearMap)) h1
  simpa [hf, hg, hf' ν (Ne.symm h)] using congrArg Subtype.val h2

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)

variable {C} in
private theorem K_mul {k : Type*} [Field k] (q : kˣ) (μ : Λ) (x : Uq k q R) :
    Uq.K k q R μ * x =
      Published3.QuantumGroup.rescale k q R (fun i => q ^ R.pairing i μ) x * Uq.K k q R μ := by
  rw [← QuantumGroup.SymmetriesSanity.K_mul_mul_K_neg, mul_assoc, Uq.K_neg_mul_K, mul_one]

variable {C} in
private theorem rescale_mem {k : Type*} [Field k] {q : kˣ} (c : I → kˣ) {x : Uq k q R}
    (hx : x ∈ Algebra.adjoin k (Set.range (Uq.F k q R))) :
    Published3.QuantumGroup.rescale k q R c x ∈ Algebra.adjoin k (Set.range (Uq.F k q R)) := by
  refine Algebra.adjoin_le (S := (Algebra.adjoin k (Set.range (Uq.F k q R))).comap
    (Published3.QuantumGroup.rescale k q R c).toAlgHom) ?_ hx
  rintro _ ⟨i, rfl⟩
  have h := (QuantumGroup.SymmetriesSanity.rescale_generators q R c).2.1 i
  exact (Subalgebra.mem_comap _ _ _).2 (h.symm ▸ Subalgebra.smul_mem _
    (Algebra.subset_adjoin (Set.mem_range_self i)) _)

variable (φ : LusztigAlgebraB C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) R)
  (hφ : ∀ i, φ (theta C i) = Uq.F (RatFunc ℚ) (genericParameter ℚ) R i)

include hφ in
/-- The characterisation of the source.  In the quantum group, with `f` embedded by `θ_j ↦ F_j`,
the commutator of `E_i` with an element `P` of the negative part is
`(q_i - q_i⁻¹)⁻¹ (K_i A - K_i⁻¹ B)`, with `A`, `B` in the negative part, for `A = e''_i (P)` and
`B = e'_i (P)` and for no other pair. -/
theorem commutator_iff (i : I) (P A B : LusztigAlgebraB C) :
    Uq.E (RatFunc ℚ) (genericParameter ℚ) R i * φ P -
        φ P * Uq.E (RatFunc ℚ) (genericParameter ℚ) R i =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i) * φ A -
          Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i) * φ B) ↔
      A = companionDer C i P ∧ B = der C i P := by
  have h0 : Uq.E (RatFunc ℚ) (genericParameter ℚ) R i * φ P -
        φ P * Uq.E (RatFunc ℚ) (genericParameter ℚ) R i =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i) * φ (companionDer C i P) -
          Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i) * φ (der C i P)) := by
    induction P using LusztigAlgebraB.induction_on with
    | h a =>
      have h1 : companionDer C i (mk C a) =
          mk C (LusztigFree.bar (LusztigFree.der C i (LusztigFree.bar a))) := by
        show bar C (der C i (bar C (mk C a))) = _
        rw [bar_mk, der_mk, bar_mk]
      have h2 := StandardForms.CanonicalBasis.negHom_mk φ hφ
      rw [h1, der_mk, h2, h2, h2]
      exact Uq.E_mul_lift_F_sub R i a
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2, h0]⟩
  have hc : ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ ≠ 0 := by
    refine inv_ne_zero fun h1 => LusztigFree.one_sub_sq_ne_zero C i ?_
    have h2 : (RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    have h3 := sub_eq_zero.mp h1
    rw [sq]
    nth_rewrite 2 [h3]
    rw [mul_inv_cancel₀ h2, sub_self]
  have h1 := smul_right_injective _ hc (h.symm.trans h0)
  have hroot : R.root i ≠ -R.root i := fun h2 => by
    have h3 := congrArg (R.pairing i) h2
    rw [map_neg, R.pairing_root, C.cartan_diag] at h3
    have := C.d_pos i
    omega
  have hneg : ∀ x, φ x ∈ Algebra.adjoin (RatFunc ℚ)
      (Set.range (Uq.F (RatFunc ℚ) (genericParameter ℚ) R)) := fun x => by
    have h2 : φ x ∈ Uq.negPart (RatFunc ℚ) (genericParameter ℚ) R :=
      StandardForms.CanonicalBasis.range_negHom φ hφ ▸ ⟨x, rfl⟩
    exact h2
  have hinj := StandardForms.CanonicalBasis.negHom_injective φ hφ
  have h2 : Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i) * φ (A - companionDer C i P) =
      Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i) * φ (B - der C i P) := by
    rw [map_sub, map_sub, mul_sub, mul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp h1
  rw [K_mul, K_mul] at h2
  have h3 : ∀ {μ : Λ} {x : LusztigAlgebraB C}, Published3.QuantumGroup.rescale (RatFunc ℚ)
      (genericParameter ℚ) R (fun i => genericParameter ℚ ^ R.pairing i μ) (φ x) = 0 → x = 0 :=
    fun hx => hinj (((EmbeddingLike.map_eq_zero_iff).1 hx).trans (map_zero φ).symm)
  exact ⟨sub_eq_zero.mp (h3 (eq_zero_of_mul_K_eq _ R hroot (rescale_mem R _ (hneg _))
      (rescale_mem R _ (hneg _)) h2)),
    sub_eq_zero.mp (h3 (eq_zero_of_mul_K_eq _ R hroot.symm (rescale_mem R _ (hneg _))
      (rescale_mem R _ (hneg _)) h2.symm))⟩

/-- The two skew derivations differ: in rank one `e'' (θ ^ 2) = (1 + q ^ 2) θ`, while
`e' (θ ^ 2) = (1 + q ^ (-2)) θ`. -/
theorem companionDer_typeA_one :
    companionDer (CartanDatum.typeA 1) 0 (theta (CartanDatum.typeA 1) 0 ^ 2) =
        (1 + (RatFunc.X : RatFunc ℚ) ^ 2) • theta (CartanDatum.typeA 1) 0 ∧
      companionDer (CartanDatum.typeA 1) 0 ≠ der (CartanDatum.typeA 1) 0 := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have h1 : companionDer (CartanDatum.typeA 1) 0 (theta (CartanDatum.typeA 1) 0 ^ 2) =
      (1 + (RatFunc.X : RatFunc ℚ) ^ 2) • theta (CartanDatum.typeA 1) 0 := by
    rw [companionDer_theta_pow, hd, pow_one, Finset.sum_range_succ, Finset.sum_range_one,
      mul_zero, pow_zero, mul_one, pow_one]
  refine ⟨h1, fun h => ?_⟩
  have h2 := der_theta_pow (CartanDatum.typeA 1) 0 2
  have h3 : (RatFunc.X : RatFunc ℚ) ^ (-(CartanDatum.typeA 1).pairing 0 0) =
      ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ := by
    rw [zpow_neg_pairing_self, hd, pow_one, inv_pow]
  rw [← h, h1, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, h3,
    show 2 - 1 = 1 from rfl, pow_one] at h2
  have h4 := sub_eq_zero.mpr h2
  rw [← sub_smul] at h4
  have h5 := sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right (theta_ne_zero _ _))
  refine LusztigFree.X_pow_ne_one (n := 4) (by norm_num) ?_
  have h6 := add_left_cancel h5
  rw [show 4 = 2 + 2 from rfl, pow_add]
  nth_rewrite 1 [h6]
  exact inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero)

/-- In type `A₂` (the quantum group of `𝔰𝔩₃`): `e''_0 (θ_1 θ_0) = q⁻¹ θ_1` and
`e''_0 (θ_0 θ_1) = θ_1`. -/
theorem companionDer_typeA_two :
    companionDer (CartanDatum.typeA 2) 0
        (theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0) =
      (RatFunc.X : RatFunc ℚ)⁻¹ • theta (CartanDatum.typeA 2) 1 ∧
    companionDer (CartanDatum.typeA 2) 0
        (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1) =
      theta (CartanDatum.typeA 2) 1 := by
  refine ⟨?_, ?_⟩
  · rw [companionDer_theta_mul, companionDer_theta, if_neg (by decide), if_pos rfl, mul_one,
      zero_add, typeA_two_pairing_zero_one, zpow_neg_one]
  · rw [companionDer_theta_mul, if_pos rfl, companionDer_theta, if_neg (by decide), mul_zero,
      smul_zero, add_zero]

end HalfMapsSanity

end Published3
