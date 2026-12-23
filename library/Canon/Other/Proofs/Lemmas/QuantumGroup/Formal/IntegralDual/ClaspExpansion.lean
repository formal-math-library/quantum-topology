import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Expansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RootWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanFactors
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Relations
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootVectorWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistedRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Roots

/-!
# The expansion of the clasp element

In the completed square of `U_ℏ` of standard data the clasp element is
`c = ∑ u(J) ℏ ^ ‖J‖ e(J) ⊗ e''(J)` for `e(m, κ, n) = F^(m) K_m H^κ E^(n)` and
`e''(m, κ, n) = F^(n) K_n H̆^κ E^(m)`, with the units `u(J)` of `claspUnit`. It is read off from
`(S ⊗ id) R = Θ D⁻¹`, `(S² ⊗ id) = Ad g ⊗ id` and the expansion of `Θ`.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.hasAdicSum_claspElement`: the expansion.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

/-- Sandwiches of a sum, each sum indexed by exponents with finite fibres, make one sum over the
pairs of indices. -/
theorem hasAdicSum_sandwich {R A ι κ : Type*} [CommRing R] [Ring A] [Algebra R A] {t : R}
    (e : ι → ℕ) (he : ∀ N, {i | e i < N}.Finite) (f : κ → ℕ) (hf : ∀ N, {j | f j < N}.Finite)
    {u v : ι → A} {g : κ → A} {x y : A}
    (hx : HasAdicSum t (fun i ↦ t ^ e i • (u i * y * v i)) x)
    (hy : HasAdicSum t (fun j ↦ t ^ f j • g j) y) :
    HasAdicSum t (fun p : ι × κ ↦ t ^ (e p.1 + f p.2) • (u p.1 * g p.2 * v p.1)) x := fun N ↦ by
  classical
  obtain ⟨s, hs⟩ := hx N
  obtain ⟨r, hr⟩ := hy N
  set s' := s ∪ (he N).toFinset with hs'
  set r' := r ∪ (hf N).toFinset with hr'
  refine ⟨s' ×ˢ r', fun S hS ↦ ?_⟩
  obtain ⟨a, ha⟩ := hs s' Finset.subset_union_left
  obtain ⟨b, hb⟩ := hr r' Finset.subset_union_left
  have hrest : ∀ p ∈ S \ (s' ×ˢ r'), N ≤ e p.1 + f p.2 := fun p hp ↦ by
    rw [Finset.mem_sdiff, Finset.mem_product, not_and_or] at hp
    rcases hp.2 with h | h
    · exact le_add_right (not_lt.1 fun hlt ↦
        h (Finset.mem_union_right _ ((he N).mem_toFinset.2 hlt)))
    · exact le_add_left (not_lt.1 fun hlt ↦
        h (Finset.mem_union_right _ ((hf N).mem_toFinset.2 hlt)))
  refine ⟨a + ∑ i ∈ s', t ^ e i • (u i * b * v i) -
    ∑ p ∈ S \ (s' ×ˢ r'), t ^ (e p.1 + f p.2 - N) • (u p.1 * g p.2 * v p.1), ?_⟩
  have h2 : ∑ i ∈ s', t ^ e i • (u i * y * v i) =
      ∑ p ∈ s' ×ˢ r', t ^ (e p.1 + f p.2) • (u p.1 * g p.2 * v p.1) +
        t ^ N • ∑ i ∈ s', t ^ e i • (u i * b * v i) := by
    rw [Finset.sum_product, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hy' : y = ∑ j ∈ r', t ^ f j • g j + t ^ N • b := by rw [← hb]; abel
    rw [hy', mul_add, add_mul, smul_add, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add, add_comm N]
  have h3 : ∑ p ∈ S \ (s' ×ˢ r'), t ^ N • t ^ (e p.1 + f p.2 - N) • (u p.1 * g p.2 * v p.1) =
      ∑ p ∈ S \ (s' ×ˢ r'), t ^ (e p.1 + f p.2) • (u p.1 * g p.2 * v p.1) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (hrest p hp)]
  rw [← Finset.sum_sdiff hS, smul_sub, smul_add, ← ha, Finset.smul_sum (s := S \ _), h3, h2]
  abel

/-- Only finitely many exponents have sum below a bound. -/
theorem finite_sum_lt {α : Type*} [Fintype α] (N : ℕ) :
    {n : α → ℕ | ∑ r, n r < N}.Finite :=
  (Set.Finite.pi fun _ ↦ Set.finite_Iio N).subset fun n hn r _ ↦
    lt_of_le_of_lt (Finset.single_le_sum (fun r _ ↦ Nat.zero_le (n r)) (Finset.mem_univ r)) hn

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- `ℏ ^ ‖n‖ u''(n)` as the coefficient of `F^(n) ⊗ E^(n)` with both factorials split off. -/
theorem quasiR_coefficient (n : Fin w.length → ℕ) :
    ∏ r, (-1) ^ n r *
        ((q d (w.get r) ^ (-((n r).choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
        invFactorial d (w.get r) (n r) *
        ((q d (w.get r) : PowerSeries k) -
          (((q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) ^ n r =
      claspFactor d w n * X ^ (∑ r, n r) *
        ((∏ r, invFactorial d (w.get r) (n r)) * ∏ r, invFactorial d (w.get r) (n r)) := by
  rw [claspFactor_mul_X_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  set v := q d (w.get r) with hv
  have e : ∏ j ∈ Finset.range (n r), ((v : PowerSeries k) ^ (j + 1) -
      ((v⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) ^ (j + 1)) =
      qFactorial v (n r) * ((v : PowerSeries k) -
        ((v⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) ^ n r := by
    rw [qFactorial, ← Finset.card_range (n r), ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← sub_mul_qNat, mul_comm, qInt, if_pos (Int.natCast_nonneg _), Int.natAbs_natCast]
  rw [e, hv]
  linear_combination (-((-1) ^ n r *
    ((q d (w.get r) ^ (-((n r).choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
    ((q d (w.get r) : PowerSeries k) -
      (((q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) ^ n r *
    invFactorial d (w.get r) (n r))) * invFactorial_mul_qFactorial d (w.get r) (n r)

omit [CharZero k] in
/-- A term of the quasi-R-matrix in the PBW monomials of the two halves. -/
theorem exists_quasiRTerm_legs (n : Fin w.length → ℕ) :
    ∃ p p' : PowerSeries (Free I k),
      quasiRTerm D.a d w n = scalarSeries (claspFactor d w n * X ^ (∑ r, n r)) *
        (legSeries 0 p * legSeries 1 p') ∧
      mk D.a d p = pbwMonomial D d w n 0 0 * K D.a d (-∑ r, n r • D.wordRoot w r) ∧
      mk D.a d p' = pbwMonomial D d w 0 0 n := by
  set c : PowerSeries k := ∏ r, invFactorial d (w.get r) (n r) with hc
  set A : PowerSeries (Free I k) := (List.ofFn fun r : Fin w.length ↦
    braidWord D.a d (w.take r) (freeF (w.get r)) ^ n r).reverse.prod with hA
  set B : PowerSeries (Free I k) := (List.ofFn fun r : Fin w.length ↦
    braidWord D.a d (w.take r) (freeE (w.get r)) ^ n r).reverse.prod with hB
  have hcA : ∀ x : Fin w.length → FormalQuantumGroup D.a d,
      (List.ofFn fun r ↦ algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
        (invFactorial d (w.get r) (n r)) * x r ^ n r).reverse.prod =
      c • (List.ofFn fun r ↦ x r ^ n r).reverse.prod := fun x ↦ by
    rw [prod_reverse_ofFn_mul (fun r ↦ algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
        (invFactorial d (w.get r) (n r))) (fun r ↦ x r ^ n r)
        fun r s ↦ Algebra.commutes _ _,
      ← prod_reverse_ofFn_map (algebraMap (PowerSeries k) (FormalQuantumGroup D.a d))
        (fun r ↦ invFactorial d (w.get r) (n r)), ← Algebra.smul_def]
  refine ⟨scalarSeries c * A, scalarSeries c * B, ?_, ?_, ?_⟩
  · rw [quasiRTerm, quasiR_coefficient, map_mul (legSeries (k := k) (0 : Fin 2)),
      map_mul (legSeries (k := k) (1 : Fin 2)),
      show legSeries (k := k) (0 : Fin 2) (scalarSeries c) = scalarSeries c from
        mapAlgHom_scalarSeries _ _,
      show legSeries (k := k) (1 : Fin 2) (scalarSeries c) = scalarSeries c from
        mapAlgHom_scalarSeries _ _, map_mul scalarSeries, map_mul scalarSeries c c,
      ← mul_assoc (scalarSeries c * legSeries 0 A),
      mul_assoc (scalarSeries c) (legSeries 0 A),
      ← (scalarSeries_commute c (legSeries 0 A)).eq]
    simp only [mul_assoc]
    rfl
  · rw [pbwMonomial, hcA, cartanMonomial_zero, mul_one]
    simp only [Pi.zero_apply, invFactorial_zero, pow_zero, map_one, mul_one, List.ofFn_const,
      List.reverse_replicate, List.prod_replicate, one_pow]
    rw [smul_mul_assoc, smul_mul_assoc, mul_assoc, K_mul_K, add_neg_cancel, K_zero_eq_one, mul_one,
      Algebra.smul_def, map_mul, hA, map_list_prod, List.map_reverse, List.map_ofFn]
    simp only [Function.comp_def, map_pow]
    rfl
  · rw [pbwMonomial, hcA, cartanMonomial_zero, mul_one]
    simp only [Pi.zero_apply, invFactorial_zero, pow_zero, map_one, mul_one, List.ofFn_const,
      List.reverse_replicate, List.prod_replicate, one_pow, zero_smul, Finset.sum_const_zero,
      K_zero_eq_one, one_mul]
    rw [Algebra.smul_def, map_mul, hB, map_list_prod, List.map_reverse, List.map_ofFn]
    simp only [Function.comp_def, map_pow]
    rfl

omit [CharZero k] [Fintype I] in
/-- The quasi-R-matrix as the sum of its terms, under a map that fixes `ℏ`. -/
theorem hasAdicSum_tensorMk_quasiRMatrix
    (f : PowerSeries (⨂[k] _ : Fin 2, Free I k) →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (hf : f PowerSeries.X = PowerSeries.X) :
    HasAdicSum (X : PowerSeries k) (fun n ↦ tensorMk D.a d (f (quasiRTerm D.a d w n)))
      (tensorMk D.a d (f (quasiRMatrix D.a d w))) := fun N ↦ by
  obtain ⟨s, hs⟩ := exists_X_pow_dvd_quasiRMatrix_sub (D := D) (d := d) (w := w) N
  refine ⟨s, fun s' h' ↦ ?_⟩
  obtain ⟨v, hv⟩ := hs s' h'
  refine ⟨tensorMk D.a d (f v), ?_⟩
  rw [X_pow_smul_tensorMk, ← map_sum, ← map_sum, ← map_sub, ← map_sub, hv, map_mul f, map_pow f,
    hf]

omit [Algebra ℚ k] [CharZero k] in
/-- Twice the pairing with the Weyl vector, through the roots of the word. -/
theorem form_sum_wordRoot_eq (h : IsStandardData D d w) (β : I →₀ ℤ) :
    D.form (∑ r, D.wordRoot w r) β = 2 * ∑ i, β i * (D.d i : ℤ) := by
  have hD := h.isFiniteType
  have hw := h.isLongestWord
  have hsum : ∑ r, D.wordRoot w r = D.twoRho := by
    rw [CartanDatum.twoRho, finsum_mem_eq_finite_toFinset_sum _ hD.finite_positiveRoots,
      show hD.finite_positiveRoots.toFinset = Finset.univ.image (D.wordRoot w) from
        Finset.coe_injective (by simp [hw.range_wordRoot hD]),
      Finset.sum_image fun r _ r' _ e ↦ hw.1.wordRoot_injective hD e]
  rw [D.form_comm, IsRootWeight.form_eq_sum, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hD.coroot_twoRho]
  ring

namespace IsStandardData

variable (h : IsStandardData D d w)

include h

omit [CharZero k] in
/-- The root monomials `E^(n)` have the weight `∑ n_r γ_r`. -/
theorem H_mul_pbwMonomialE (n : Fin w.length → ℕ) (j : I) :
    H D.a d j * pbwMonomial D d w 0 0 n - pbwMonomial D d w 0 0 n * H D.a d j =
      (D.rootLattice.coroot j (∑ r, n r • D.wordRoot w r) : k) • pbwMonomial D d w 0 0 n := by
  have := H_mul_pbwMonomial_of_descent (fun i ↦ by
    obtain ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling (d := d) h.isFiniteType one_ne_zero
      (fun j ↦ by rw [one_mul, h.coe_scaling]) i
    exact ⟨T.restrictScalars k, hT⟩) w (0 : Fin w.length → ℕ) n (0 : I → ℕ) j
  simpa using this

omit [CharZero k] in
/-- `Ad g` multiplies `E^(n)` by `q ^ -(ρ, |E_n|)`. -/
theorem balanced_mul_pbwMonomialE (n : Fin w.length → ℕ) :
    tensorLeg D.a d (0 : Fin 2) (FormalQuantumGroup.mk D.a d (balancedSeries D d w 1)) *
        tensorLeg D.a d 0 (pbwMonomial D d w 0 0 n) =
      ((QuantumGroup.formalExp (-(∑ r, (n r : k) * ∑ i, (D.wordRoot w r i : k) * (d i : k))) :
          (PowerSeries k)ˣ) : PowerSeries k) •
        (tensorLeg D.a d 0 (pbwMonomial D d w 0 0 n) *
          tensorLeg D.a d 0 (FormalQuantumGroup.mk D.a d (balancedSeries D d w 1))) := by
  set γ : I →₀ ℤ := -∑ r, D.wordRoot w r with hγ
  set β : I →₀ ℤ := ∑ r, n r • D.wordRoot w r with hβ
  set c : k := -(∑ r, (n r : k) * ∑ i, (D.wordRoot w r i : k) * (d i : k)) with hc
  set L := tensorLeg D.a d (0 : Fin 2)
  set E := pbwMonomial D d w 0 0 n
  have hg : FormalQuantumGroup.mk D.a d (balancedSeries D d w 1) = K D.a d γ := by
    rw [K_eq_mk, balancedSeries, cartanSymbol]
    simp [hγ, Int.cast_sum, neg_mul, neg_smul]
  have hscal : ∑ i, (γ i : k) * half d i * (D.rootLattice.coroot i β : k) = c := by
    have e1 : D.form γ β = ∑ i, γ i * ((D.d i : ℤ) * D.rootLattice.coroot i β) :=
      IsRootWeight.form_eq_sum γ β
    have e2 : D.form γ β = -(2 * ∑ i, β i * (D.d i : ℤ)) := by
      rw [hγ, map_neg, LinearMap.neg_apply, form_sum_wordRoot_eq h]
    have e3 := congrArg (fun z : ℤ ↦ algebraMap ℚ k (1 / 2) * (z : k)) (e1.symm.trans e2)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat,
      Finset.mul_sum] at e3
    calc ∑ i, (γ i : k) * half d i * (D.rootLattice.coroot i β : k)
        = ∑ i, algebraMap ℚ k (1 / 2) * ((γ i : k) * ((D.d i : k) *
            (D.rootLattice.coroot i β : k))) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [half, h.coe_scaling]; ring
      _ = _ := by
          rw [e3, hc, mul_neg, Finset.mul_sum]
          congr 1
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h2 : algebraMap ℚ k (1 / 2) * 2 = 1 := by
            rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
            norm_num
          simp only [hβ, Finsupp.finsetSum_apply, Finsupp.smul_apply, nsmul_eq_mul,
            Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [h.coe_scaling]
          push_cast
          linear_combination ((n r : k) * (D.wordRoot w r i : k) * (D.d i : k)) * h2
  set s := PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0
    (cartanSymbol d γ) with hs
  have hconj : SemiconjBy (L E) (relConst d D.a (s + c • 1)) (relConst d D.a s) := by
    rw [SemiconjBy, map_add, map_smul, map_one, hs, relConst_cartanSymbol, mul_add, mul_smul_comm,
      mul_one, ← eq_sub_iff_add_eq', ← hscal, Finset.sum_smul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← map_mul L, ← map_mul L, ← map_sub L,
      h.H_mul_pbwMonomialE n i, tensorLeg_smul, smul_smul]
  have key := (semiconjBy_tensorMk_expSeries hconj).eq
  rw [tensorMk_expSeries_add (by
    rw [map_smul, map_one]
    exact (Commute.one_right _).smul_right _), ← tensorLeg_K, tensorMk_expSeries_smul_one,
    ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm] at key
  rw [hg]
  exact key.symm

omit [CharZero k] in
/-- `(S ⊗ id) R = Θ D⁻¹` in the completed square. -/
theorem antipodeLeg_rMatrix :
    h.antipodeLeg (tensorMk D.a d (rMatrixSeries D d w h)) =
      tensorMk D.a d (rMatrixInvSeries D d w h) := by
  have e := tensorMk_eq_tensorMk_iff.2 (show _ - 1 ∈ _ from
    antipodeFirst_mul_mem h.isFiniteType (isStandardRMatrix_rMatrixSeries h))
  rw [map_mul, map_one] at e
  rw [h.antipodeLeg_mk]
  have := congrArg (· * tensorMk D.a d (rMatrixInvSeries D d w h)) e
  simpa [mul_assoc, ← map_mul, (rMatrixInvSeries_mul_rMatrixSeries D d w h).2] using this

omit [CharZero k] in
/-- `(S ⊗ id) R₂₁ = (g ⊗ 1) (Θ₂₁ D⁻¹) (g⁻¹ ⊗ 1)` in the completed square. -/
theorem antipodeLeg_flip_rMatrix :
    h.antipodeLeg (tensorMk D.a d (HAdic.flip (rMatrixSeries D d w h))) =
      tensorLeg D.a d 0 (FormalQuantumGroup.mk D.a d (balancedSeries D d w 1)) *
        tensorMk D.a d (HAdic.flip (rMatrixInvSeries D d w h)) *
        tensorLeg D.a d 0 (FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))) := by
  set R := rMatrixSeries D d w h
  set R' := rMatrixInvSeries D d w h
  have hF : tensorMk D.a d (legTwist d true false R) = tensorMk D.a d R' := by
    rw [legTwist_true_false, ← h.antipodeLeg_mk, h.antipodeLeg_rMatrix]
  have hB : tensorMk D.a d (legTwist d true true R) = tensorMk D.a d R := by
    rw [legTwist_true_true]
    exact tensorMk_eq_tensorMk_iff.2 (antipodeBoth_sub_mem h.isFiniteType
      (isStandardRMatrix_rMatrixSeries h))
  have hcongr : ∀ {u v : PowerSeries (⨂[k] _ : Fin 2, Free I k)} (a b : Bool),
      tensorMk D.a d u = tensorMk D.a d v →
        tensorMk D.a d (legTwist d a b u) = tensorMk D.a d (legTwist d a b v) := fun a b e ↦
    tensorMk_eq_tensorMk_iff.2 (by
      rw [← map_sub]; exact legTwist_mem h a b (tensorMk_eq_tensorMk_iff.1 e))
  have h1 : tensorMk D.a d R = tensorMk D.a d (legTwist d false true R') := by
    rw [← hB, ← hcongr false true hF]
    have := tensorMk_eq_tensorMk_iff.2 (legTwist_legTwist_sub_mem h false true true false R)
    simpa using this.symm
  have h2 : tensorMk D.a d (HAdic.flip R) =
      tensorMk D.a d (legTwist d true false (HAdic.flip R')) := by
    refine tensorMk_eq_tensorMk_iff.2 ?_
    have := mapAlgHom_placeLegs_mem (⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 2)
      (tensorMk_eq_tensorMk_iff.1 h1)
    change HAdic.flip (R - legTwist d false true R') ∈ _ at this
    rw [map_sub, legTwist_false_true, HAdic.flip_flip] at this
    rwa [legTwist_true_false]
  rw [h.antipodeLeg_mk, ← legTwist_true_false, hcongr true false h2,
    tensorMk_eq_tensorMk_iff.2 (legTwist_legTwist_sub_mem h true false true false
      (HAdic.flip R'))]
  simp only [map_mul, map_one, mul_one, Bool.and_self, Bool.false_eq_true, if_true, if_false,
    bne_self_eq_false]
  rfl

variable (D d w) in
/-- The dual monomial `F^(n) K_n H̆^κ E^(m)` of an index `(m, κ, n)`. -/
abbrev dualMonomial (J : PBWIndex w) : FormalQuantumGroup D.a d :=
  pbwMonomial D d w J.2.2 0 0 * fundamentalMonomial D d J.2.1 * pbwMonomial D d w 0 0 J.1

omit [CharZero k] in
/-- A term of the quasi-R-matrix moves past the inverse Cartan factor as `K`. -/
theorem tensorLeg_term_mul_cartanFactor {l l' : Fin 2} (hll : l ≠ l') (n : Fin w.length → ℕ) :
    tensorLeg D.a d l' (pbwMonomial D d w n 0 0 * K D.a d (-∑ r, n r • D.wordRoot w r)) *
        tensorLeg D.a d l (pbwMonomial D d w 0 0 n) *
        tensorMk D.a d (cartanFactor (-(gramMatrix D.a d)⁻¹)) =
      tensorLeg D.a d l' (pbwMonomial D d w n 0 0) *
        tensorMk D.a d (cartanFactor (-(gramMatrix D.a d)⁻¹)) *
        tensorLeg D.a d l (pbwMonomial D d w 0 0 n) := by
  rw [mul_assoc, tensorLeg_mul_cartanFactor h hll (h.H_mul_pbwMonomialE n),
    ← (commute_tensorLeg_K_cartanFactor _ l' (∑ r, n r • D.wordRoot w r)).eq]
  simp only [← mul_assoc, ← map_mul]
  rw [mul_assoc (pbwMonomial D d w n 0 0), K_mul_K, neg_add_cancel, K_zero_eq_one, mul_one]

omit [CharZero k] in
/-- The expansion of `(S ⊗ id) R`. -/
theorem hasAdicSum_antipodeLeg_rMatrix :
    HasAdicSum (X : PowerSeries k)
      (fun n : Fin w.length → ℕ ↦
        tensorLeg D.a d 0 ((claspFactor d w n * X ^ (∑ r, n r)) • pbwMonomial D d w n 0 0) *
          h.antipodeLeg (tensorMk D.a d (cartanFactor (gramMatrix D.a d)⁻¹)) *
          tensorLeg D.a d 1 (pbwMonomial D d w 0 0 n))
      (h.antipodeLeg (tensorMk D.a d (rMatrixSeries D d w h))) := by
  set T := tensorLeg D.a d (n := 2)
  set Dbar := tensorMk D.a d (cartanFactor (-(gramMatrix D.a d)⁻¹))
  choose p p' hq hp hp' using fun n : Fin w.length → ℕ ↦
    exists_quasiRTerm_legs (D := D) (d := d) (w := w) n
  rw [h.antipodeLeg_rMatrix, rMatrixInvSeries, map_mul, h.antipodeLeg_cartanFactor]
  have := (hasAdicSum_tensorMk_quasiRMatrix (D := D) (d := d) (w := w) (AlgHom.id k _) rfl).map
    (LinearMap.mulRight (PowerSeries k) Dbar)
  refine cast (congrArg₂ (HasAdicSum _) (funext fun n ↦ ?_) rfl) this
  simp only [AlgHom.coe_id, id_eq, LinearMap.mulRight_apply, hq, map_mul (tensorMk D.a d)]
  rw [← tensorLeg_mk, ← tensorLeg_mk, hp, hp', map_smul, smul_mul_assoc, smul_mul_assoc]
  change algebraMap (PowerSeries k) _ _ *
    (T 0 (pbwMonomial D d w n 0 0 * K D.a d (-∑ r, n r • D.wordRoot w r)) *
      T 1 (pbwMonomial D d w 0 0 n)) * Dbar = _
  rw [← Algebra.smul_def, smul_mul_assoc, h.tensorLeg_term_mul_cartanFactor (by decide)]

omit [CharZero k] in
/-- The expansion of `(S ⊗ id) R₂₁`. -/
theorem hasAdicSum_antipodeLeg_flip_rMatrix :
    HasAdicSum (X : PowerSeries k)
      (fun n : Fin w.length → ℕ ↦
        tensorLeg D.a d 1 ((claspFactor d w n * X ^ (∑ r, n r) *
          ((QuantumGroup.formalExp
            (-(∑ r, (n r : k) * ∑ i, (D.wordRoot w r i : k) * (d i : k))) : (PowerSeries k)ˣ) :
              PowerSeries k)) • pbwMonomial D d w n 0 0) *
          h.antipodeLeg (tensorMk D.a d (cartanFactor (gramMatrix D.a d)⁻¹)) *
          tensorLeg D.a d 0 (pbwMonomial D d w 0 0 n))
      (h.antipodeLeg (tensorMk D.a d (HAdic.flip (rMatrixSeries D d w h)))) := by
  set T := tensorLeg D.a d (n := 2)
  set G := (gramMatrix D.a d)⁻¹
  set Dbar := tensorMk D.a d (cartanFactor (-G))
  choose p p' hq hp hp' using fun n : Fin w.length → ℕ ↦
    exists_quasiRTerm_legs (D := D) (d := d) (w := w) n
  have hGT : G.transpose = G := by
    rw [Matrix.transpose_nonsing_inv, h.gramMatrix_transpose]
  rw [h.antipodeLeg_flip_rMatrix, rMatrixInvSeries, map_mul HAdic.flip, flip_cartanFactor,
    Matrix.transpose_neg, hGT, map_mul (tensorMk D.a d), h.antipodeLeg_cartanFactor]
  set g := T 0 (FormalQuantumGroup.mk D.a d (balancedSeries D d w 1))
  set g' := T 0 (FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1)))
  have hgg : g * g' = 1 := by
    rw [← map_mul, ← map_mul, balancedSeries, balancedSeries]
    simp [neg_smul, Finset.sum_neg_distrib, expSeries_neg_mul]
  have hgD : Commute g' Dbar := by
    have : FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1)) =
        K D.a d (∑ r, D.wordRoot w r) := by
      rw [K_eq_mk, balancedSeries, cartanSymbol]
      simp [Finsupp.finsetSum_apply, Int.cast_sum]
    rw [show g' = T 0 (K D.a d (∑ r, D.wordRoot w r)) by rw [← this]]
    exact commute_tensorLeg_K_cartanFactor _ _ _
  have := (hasAdicSum_tensorMk_quasiRMatrix (D := D) (d := d) (w := w) HAdic.flip
    (mapAlgHom_X _)).map
    (LinearMap.mulRight (PowerSeries k) (Dbar * g') ∘ₗ LinearMap.mulLeft (PowerSeries k) g)
  refine cast (congrArg₂ (HasAdicSum _) (funext fun n ↦ ?_) (by simp [mul_assoc, Dbar])) this
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hq,
    map_mul HAdic.flip]
  rw [show HAdic.flip (k := k) (scalarSeries (claspFactor d w n * X ^ (∑ r, n r))) =
    scalarSeries (claspFactor d w n * X ^ (∑ r, n r)) from mapAlgHom_scalarSeries _ _,
    ← map_mul HAdic.flip, flip_legSeries, map_mul (tensorMk D.a d),
    map_mul (tensorMk D.a d) (legSeries _ _), ← tensorLeg_mk, ← tensorLeg_mk, hp, hp',
    map_smul, smul_mul_assoc, smul_mul_assoc]
  change g * (algebraMap (PowerSeries k) _ _ * (T 0 (pbwMonomial D d w 0 0 n) *
    T 1 (pbwMonomial D d w n 0 0 * K D.a d (-∑ r, n r • D.wordRoot w r)))) * (Dbar * g') = _
  rw [← Algebra.smul_def, mul_smul_comm, smul_mul_assoc,
    mul_smul (claspFactor d w n * X ^ ∑ r, n r)]
  congr 1
  rw [← mul_assoc g, h.balanced_mul_pbwMonomialE n, smul_mul_assoc, smul_mul_assoc]
  congr 1
  rw [mul_assoc (T 0 (pbwMonomial D d w 0 0 n)) g, (commute_tensorLeg _ _ : Commute g _).eq,
    ← hgD.eq, ← mul_assoc (T 0 (pbwMonomial D d w 0 0 n)), mul_assoc _ g (g' * Dbar),
    ← mul_assoc g, hgg, one_mul, (commute_tensorLeg (pbwMonomial D d w 0 0 n) _).eq,
    h.tensorLeg_term_mul_cartanFactor (by decide)]

omit [CharZero k] in
/-- The clasp element is `∑ u(J) ℏ ^ ‖J‖ e(J) ⊗ e''(J)`. -/
theorem hasAdicSum_claspElement :
    HasAdicSum (X : PowerSeries k)
      (fun J : PBWIndex w ↦ (claspUnit D d w J * X ^ J.degree) •
        (tensorLeg D.a d 0 (pbwMonomial D d w J.1 J.2.1 J.2.2) *
          tensorLeg D.a d 1 (dualMonomial D d w J)))
      h.claspElement := by
  set T := tensorLeg D.a d (n := 2)
  set G := (gramMatrix D.a d)⁻¹
  set Dc := tensorMk D.a d (cartanFactor G)
  set F' : (Fin w.length → ℕ) → FormalQuantumGroup D.a d := fun n ↦ pbwMonomial D d w n 0 0
  set E' : (Fin w.length → ℕ) → FormalQuantumGroup D.a d := fun n ↦ pbwMonomial D d w 0 0 n
  set ρ : (Fin w.length → ℕ) → PowerSeries k := fun n ↦ ((QuantumGroup.formalExp
    (-(∑ r, (n r : k) * ∑ i, (D.wordRoot w r i : k) * (d i : k))) : (PowerSeries k)ˣ) :
      PowerSeries k)
  set Φ := tensorMk D.a d (HAdic.flip (rMatrixSeries D d w h))
  have hR := h.hasAdicSum_antipodeLeg_rMatrix
  have hflip := h.hasAdicSum_antipodeLeg_flip_rMatrix
  -- the assembly
  have hc₁ := h.hasAdicSum_antipodeLeg_mul hR Φ
  have hc₂ := h.hasAdicSum_antipodeLeg_mul' hflip Dc
  rw [← h.claspElement_eq] at hc₁
  simp only [Dc, tensorMk_cartanFactor_add, h.antipodeLeg_cartanFactor, neg_add] at hc₂
  have hc₃ := hasAdicSum_sandwich
    (u := fun n ↦ T 1 ((claspFactor d w n * ρ n) • F' n)) (v := fun n ↦ T 0 (E' n))
    (fun n : Fin w.length → ℕ ↦ ∑ r, n r) finite_sum_lt
    (fun κ : I → ℕ ↦ ∑ i, κ i) finite_sum_lt ?_ (hasAdicSum_cartanFactor_square d D)
    (x := h.antipodeLeg (Φ * Dc))
  swap
  · refine cast (congrArg₂ (HasAdicSum _) (funext fun n ↦ ?_) rfl) hc₂
    rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_smul, mul_comm (X ^ _), mul_right_comm]
  have hc₄ := hasAdicSum_sandwich
    (u := fun m ↦ T 0 (claspFactor d w m • F' m)) (v := fun m ↦ T 1 (E' m))
    (fun m : Fin w.length → ℕ ↦ ∑ r, m r) finite_sum_lt
    (fun p : (Fin w.length → ℕ) × (I → ℕ) ↦ (∑ r, p.1 r) + ∑ i, p.2 i)
    (fun N ↦ ((finite_sum_lt N).prod (finite_sum_lt N)).subset fun p (hp : _ < N) ↦
      ⟨show ∑ r, p.1 r < N by omega, show ∑ i, p.2 i < N by omega⟩)
    ?_ hc₃ (x := h.claspElement)
  swap
  · refine cast (congrArg₂ (HasAdicSum _) (funext fun m ↦ ?_) rfl) hc₁
    rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_smul, mul_comm (X ^ _)]
  let e : PBWIndex w ≃ (Fin w.length → ℕ) × ((Fin w.length → ℕ) × (I → ℕ)) :=
    { toFun := fun J ↦ (J.1, J.2.2, J.2.1)
      invFun := fun p ↦ (p.1, p.2.2, p.2.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine cast (congrArg₂ (HasAdicSum _) (funext fun J ↦ ?_) rfl) (hc₄.comp_equiv e)
  obtain ⟨m, κ, n⟩ := J
  have hmk : pbwMonomial D d w m κ n = F' m * cartanMonomial D.a d κ * E' n := by
    simp [F', E', pbwMonomial, mul_assoc]
  simp only [e, Function.comp_apply, Equiv.coe_fn_mk, dualMonomial, hmk, ← C_smul_tensorPower,
    map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  · simp only [claspUnit, PBWIndex.degree, ρ, pow_add]
    ring
  · change T 0 (F' m) * (T 1 (F' n) *
      (T 0 (cartanMonomial D.a d κ) * T 1 (fundamentalMonomial D d κ)) * T 0 (E' n)) *
        T 1 (E' m) = _
    simp only [map_mul, mul_assoc]
    congr 1
    rw [← (commute_tensorLeg (cartanMonomial D.a d κ) (F' n)).left_comm]
    congr 1
    rw [← (commute_tensorLeg (E' n) (fundamentalMonomial D d κ)).left_comm,
      ← (commute_tensorLeg (E' n) (F' n)).left_comm]

end IsStandardData

end Canon.FormalQuantumGroup

end
