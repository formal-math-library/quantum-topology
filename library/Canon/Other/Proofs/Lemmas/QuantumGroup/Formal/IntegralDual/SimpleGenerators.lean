import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Descent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RMatrixTerms
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.Halves
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.PBWSpans

/-!
# Divided powers of the simple generators in the halves of the dual lattice

A simple root is that of one position of a reduced word only, whose symmetriser is its own. So
`(1 - q_i²) E_i` lies in `V⁺` and `(1 - q_i²) F_i K_i` in `V^{ev,-}`, and as these halves are
closed under products so do the `(q; q)_n E_i^(n)` and the `(q; q)_n F_i^(n) K_i^n`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 5.8.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.qPochhammer_smul_dividedE_mem_positiveHalf`,
  `qPochhammer_smul_dividedF_mul_K_mem_evenNegativeHalf`: the divided powers.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open Finsupp (single)

namespace Canon.FormalQuantumGroup

open NegativeHalf (halfScale)

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- The generator `E_i` has weight `α_i`. -/
theorem isRootWeight_rootLeg_E (i : I) :
    IsRootWeight D d (single i 1) (rootLeg D.a d 0 (E D.a d i)) := fun j ↦ by
  have h : H D.a d j * E D.a d i - E D.a d i * H D.a d j = (D.a j i : ℂ) • E D.a d i :=
    sub_eq_iff_eq_add'.2 (constClass_H_mul_E j i)
  rw [← map_mul, ← map_mul, ← map_sub, h, map_smul,
    show D.rootLattice.coroot j (single i 1) = D.a j i from D.rootLattice.coroot_root j i]

omit [Fintype I] [DecidableEq I] in
/-- The generator `F_i` has weight `-α_i`. -/
theorem isRootWeight_rootLeg_F (i : I) :
    IsRootWeight D d (-single i 1) (rootLeg D.a d 0 (F D.a d i)) := fun j ↦ by
  have h : H D.a d j * F D.a d i - F D.a d i * H D.a d j = (-D.a j i : ℂ) • F D.a d i :=
    sub_eq_iff_eq_add'.2 (constClass_H_mul_F j i)
  rw [← map_mul, ← map_mul, ← map_sub, h, map_smul, map_neg,
    show D.rootLattice.coroot j (single i 1) = D.a j i from D.rootLattice.coroot_root j i]
  push_cast
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The symmetriser of a position is half the square of its root. -/
theorem form_wordRoot_eq (r : Fin w.length) :
    D.form (D.wordRoot w r) (D.wordRoot w r) = 2 * D.d (w.get r) := by
  suffices ∀ v x, D.form (D.wordProd v x) (D.wordProd v x) = D.form x x by
    simp [CartanDatum.wordRoot, this]
  intro v x
  induction v with
  | nil => simp
  | cons i v ih =>
    rw [CartanDatum.wordProd_cons, LinearEquiv.mul_apply]
    exact (QuantumGroup.form_reflection i _ _).trans ih

omit [DecidableEq I] in
/-- The factor of an exponent vector of weight `α_i` is `1 - q_i²`. -/
theorem halfScale_of_sum_eq_single (h : IsStandardData D d w) {i : I} {n : Fin w.length → ℕ}
    (hn : ∑ r, n r • D.wordRoot w r = single i 1) :
    halfScale D n = qPochhammer (T (2 * D.d i : ℤ)) 1 := by
  classical
  set N : Fin w.length → ℤ := fun r ↦ ∑ j, D.wordRoot w r j
  have hnn := h.isLongestWord.1.wordRoot_nonneg h.isFiniteType
  have hN : ∀ r, 1 ≤ N r := fun r ↦ by
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 (CartanDatum.wordRoot_ne_zero (D := D) w r)
    exact (lt_of_le_of_ne (hnn r j) (Ne.symm hj) : (0 : ℤ) < _).trans_le
      (Finset.single_le_sum (fun j _ ↦ hnn r j) (Finset.mem_univ j))
  have h1 : ∑ r, (n r : ℤ) * N r = 1 := by
    simp only [N, Finset.mul_sum]
    rw [Finset.sum_comm]
    have := congrArg (fun x : I →₀ ℤ ↦ ∑ j, x j) hn
    simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using this
  obtain ⟨r, hr⟩ : ∃ r, n r ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at h1
  have hrest : ∀ s ≠ r, n s = 0 := fun s hs ↦ by
    by_contra hne
    have hle : ∑ t ∈ {r, s}, (n t : ℤ) * N t ≤ ∑ t, (n t : ℤ) * N t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun t _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hN t))
    rw [Finset.sum_pair hs.symm, h1] at hle
    nlinarith [hN r, hN s, (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr : (1 : ℤ) ≤ n r),
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne : (1 : ℤ) ≤ n s)]
  have hr1 : n r = 1 := by
    have hle := (Finset.single_le_sum (f := fun t ↦ (n t : ℤ) * N t)
      (fun t _ ↦ mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hN t)))
      (Finset.mem_univ r)).trans h1.le
    have : (n r : ℤ) ≤ 1 := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (hN r)) hle
    omega
  rw [Finset.sum_eq_single r (fun s _ hs ↦ by rw [hrest s hs, zero_smul]) (by simp), hr1,
    one_smul] at hn
  have hd : (D.d (w.get r) : ℤ) = D.d i := by
    have := form_wordRoot_eq (D := D) r
    rw [hn, form_single_self] at this
    omega
  rw [halfScale, Finset.prod_eq_single r (fun s _ hs ↦ by simp [hrest s hs, qPochhammer]) (by simp),
    hr1, hd]

omit [DecidableEq I] in
/-- An element of weight `± α_i` in the span of monomials with exponent vectors has, times
`1 - q_i²`, coordinates divisible by their factors. -/
theorem qPochhammer_one_smul_mem_span (h : IsStandardData D d w) {i : I} {s : ℤ} (hs : s ≠ 0)
    {v : (Fin w.length → ℕ) → FormalQuantumGroup D.a d} {x : FormalQuantumGroup D.a d}
    (hv : LinearIndependent (PowerSeries ℂ) fun n ↦ rootLeg D.a d (0 : Fin 1) (v n))
    (hwt : ∀ n, IsRootWeight D d (s • ∑ r, n r • D.wordRoot w r) (rootLeg D.a d 0 (v n)))
    (hx : x ∈ Submodule.span ↥formalParameterHom.range (Set.range v))
    (hxw : IsRootWeight D d (s • single i (1 : ℤ)) (rootLeg D.a d 0 x)) :
    formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) 1) • x ∈
      Submodule.span ↥formalParameterHom.range
        (Set.range fun n ↦ formalParameterHom (halfScale D n) • v n) := by
  set S := Submodule.span ↥formalParameterHom.range
    (Set.range fun n ↦ formalParameterHom (halfScale D n) • v n)
  set c := formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) 1)
  obtain ⟨y, hy, e⟩ : ∃ y, c • y ∈ S ∧ rootLeg D.a d (0 : Fin 1) y = rootLeg D.a d 0 x := by
    have hmem := mem_weightSpan_of_isRootWeight h.isFiniteType hv hwt (rootLeg_mem_parameterSpan hx)
      hxw
    generalize rootLeg D.a d (0 : Fin 1) x = z at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨n, hn⟩, rfl⟩ := hz
      refine ⟨v n, ?_, rfl⟩
      simp only [c]
      rw [← halfScale_of_sum_eq_single h (smul_right_injective _ hs hn)]
      exact Submodule.subset_span ⟨n, rfl⟩
    | zero => exact ⟨0, by simp, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, hp, rfl⟩ := ha
      obtain ⟨q, hq, rfl⟩ := hb
      exact ⟨p + q, by rw [smul_add]; exact add_mem hp hq, map_add _ _ _⟩
    | smul r a _ ha =>
      obtain ⟨_, g, rfl⟩ := r
      obtain ⟨p, hp, rfl⟩ := ha
      refine ⟨formalParameterHom g • p, ?_, ?_⟩
      · rw [smul_comm]
        exact S.smul_mem (⟨_, g, rfl⟩ : ↥formalParameterHom.range) hp
      · rw [rootLeg_smul, Subring.smul_def]
        rfl
  rwa [rootLeg_injective e] at hy

omit [Fintype I] [DecidableEq I] in
/-- `(q; q)_n X^(n)` from `(1 - q_i²) X` in a lattice closed under products. -/
theorem qPochhammer_smul_pow_mem (hd : ∀ i, (d i : ℂ) = D.d i) {i : I}
    {L : Submodule ↥formalParameterHom.range (FormalQuantumGroup D.a d)} (hone : 1 ∈ L)
    (hmul : ∀ {x y}, x ∈ L → y ∈ L → x * y ∈ L) {X : FormalQuantumGroup D.a d}
    (hX : formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) 1) • X ∈ L) (n : ℕ) :
    formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) n) • invFactorial d i n • X ^ n ∈ L := by
  set c := formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) 1)
  set δ := (q d i : PowerSeries ℂ) - (((q d i)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
  have hpow : (c • X) ^ n ∈ L := by
    induction n with
    | zero => simpa using hone
    | succ n ih => rw [pow_succ]; exact hmul ih hX
  have hc : c = -((q d i : PowerSeries ℂ) * δ) := by
    rw [show c = _ from (qPochhammer_q_sq hd i 1).symm]
    simp [δ, qPochhammer, mul_sub]
    ring
  have hq : ∀ z : ℤ, ((q d i ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ∈ formalParameterHom.range :=
    fun z ↦ ⟨T ((D.d i : ℤ) * z), by
      rw [formalParameterHom_T, q, half, hd, ← QuantumGroup.formalExp_intCast_mul]
      congr 2
      push_cast
      ring⟩
  have e : formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) n) * invFactorial d i n =
      ((q d i ^ (((n + 1).choose 2 : ℤ) - n) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * c ^ n := by
    have e2 := sub_inv_pow_mul_qFactorial (q d i) n
    rw [qPochhammer_q_sq hd] at e2
    have hs : ((q d i ^ (-((n + 1).choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
        ((q d i ^ (((n + 1).choose 2 : ℤ) - n) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
          (q d i : PowerSeries ℂ) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast (q d i), ← Units.val_mul, ← Units.val_mul,
        ← zpow_add, ← zpow_add, show -((n + 1).choose 2 : ℤ) + (((n + 1).choose 2 : ℤ) - n) + n = 0
          by ring, zpow_zero, Units.val_one]
    rw [hc, neg_pow, mul_pow]
    have hu := invFactorial_mul_qFactorial d i n
    set A : PowerSeries ℂ :=
      ((q d i ^ (-((n + 1).choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
    set B : PowerSeries ℂ :=
      ((q d i ^ (((n + 1).choose 2 : ℤ) - n) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
    set P := formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) n)
    have hsgn : ((-1 : PowerSeries ℂ) ^ n) * (-1) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination -(invFactorial d i n * B * (q d i : PowerSeries ℂ) ^ n * (-1) ^ n) * e2
      + B * (q d i : PowerSeries ℂ) ^ n * (-1) ^ n * δ ^ n * hu
      - invFactorial d i n * P * A * B * (q d i : PowerSeries ℂ) ^ n * hsgn
      - invFactorial d i n * P * hs
  rw [smul_smul, e, mul_smul, ← smul_pow]
  exact L.smul_mem (⟨_, hq _⟩ : ↥formalParameterHom.range) hpow

namespace IsStandardData

variable (h : IsStandardData D d w)
include h

/-- The scaled divided powers of `E_i` lie in `V⁺`. -/
theorem qPochhammer_smul_dividedE_mem_positiveHalf (i : I) (n : ℕ) :
    formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) n) • dividedE D.a d i n ∈
      positiveHalf D d w := by
  refine qPochhammer_smul_pow_mem h.coe_scaling one_mem_positiveHalf h.mul_mem_positiveHalf ?_ n
  refine qPochhammer_one_smul_mem_span h one_ne_zero
    ((linearIndependent_rootLeg_evenMonomial h).comp (fun n ↦ ((0, 0, n) : PBWIndex w))
      (fun _ _ e ↦ (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2) |> fun H ↦ by
        simpa [Function.comp_def, evenMonomial_cartan_zero] using H) (fun n ↦ ?_) ?_ ?_
  · have := isRootWeight_evenMonomial h ((0, 0, n) : PBWIndex w)
    simpa [evenMonomial_cartan_zero, pbwWeight] using this
  · have hE : dividedE D.a d i 1 ∈ integralPositive D d := Algebra.subset_adjoin ⟨(i, 1), rfl⟩
    rw [← Subalgebra.mem_toSubmodule, h.integralPositive_eq] at hE
    simpa [dividedE, invFactorial_one] using hE
  · simpa using isRootWeight_rootLeg_E i

/-- The scaled divided powers of `F_i K_i` lie in `V^{ev,-}`. -/
theorem qPochhammer_smul_dividedF_mul_K_mem_evenNegativeHalf (i : I) (n : ℕ) :
    formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) n) •
        (dividedF D.a d i n * K D.a d ((n : ℤ) • single i (1 : ℤ))) ∈
      evenNegativeHalf D d w := by
  have hmem : formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) n) • invFactorial d i n •
      (F D.a d i * K D.a d (single i (1 : ℤ))) ^ n ∈ evenNegativeHalf D d w := by
    refine qPochhammer_smul_pow_mem h.coe_scaling one_mem_evenNegativeHalf
      h.mul_mem_evenNegativeHalf ?_ n
    refine qPochhammer_one_smul_mem_span h (by norm_num : (-1 : ℤ) ≠ 0)
      ((linearIndependent_rootLeg_evenMonomial h).comp (fun n ↦ ((n, 0, 0) : PBWIndex w))
        (fun _ _ e ↦ (Prod.ext_iff.1 e).1) |> fun H ↦ by
          simpa [Function.comp_def, evenMonomial_cartan_zero] using H) (fun n ↦ ?_) ?_ ?_
    · have := isRootWeight_evenMonomial h ((n, 0, 0) : PBWIndex w)
      simpa [evenMonomial_cartan_zero, pbwWeight] using this
    · have hF : dividedF D.a d i 1 * K D.a d (((1 : ℕ) : ℤ) • single i (1 : ℤ)) ∈
          integralEvenNegative D d := Algebra.subset_adjoin ⟨(i, 1), rfl⟩
      rw [← Subalgebra.mem_toSubmodule, h.integralEvenNegative_eq] at hF
      simpa [dividedF, invFactorial_one] using hF
    · rw [map_mul]
      have hK : IsRootWeight D d 0 (rootLeg D.a d 0 (K D.a d (single i (1 : ℤ)))) := fun j ↦ by
        rw [← map_mul, ← map_mul, (commute_H_K _ j).eq, sub_self]
        simp
      simpa using (isRootWeight_rootLeg_F i).mul hK
  rw [invFactorial_smul_F_mul_K_pow h.coe_scaling, smul_comm] at hmem
  set u := q d i ^ (-2 * (n.choose 2 : ℤ))
  have hu : ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ∈ formalParameterHom.range := by
    refine ⟨T ((D.d i : ℤ) * (2 * (n.choose 2 : ℤ))), ?_⟩
    rw [show u⁻¹ = q d i ^ (2 * (n.choose 2 : ℤ)) by rw [← zpow_neg, neg_mul, neg_neg],
      formalParameterHom_T, q, half, h.coe_scaling, ← QuantumGroup.formalExp_intCast_mul]
    congr 2
    push_cast
    ring
  have := (evenNegativeHalf D d w).smul_mem
    (⟨_, hu⟩ : ↥formalParameterHom.range) hmem
  rwa [Subring.smul_def, smul_smul, Units.inv_mul, one_smul] at this

end IsStandardData

end Canon.FormalQuantumGroup

end
