import Canon.Other.Proofs.Lemmas.Algebra.Adic.Reindex
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootExtend
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistUniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Roots
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominatorProduct
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistFunctional

/-!
# The clasp form of triangular elements

An element `∑ C(a, b) t ^ (|a| + |b|) F^(a) K_a U(a, b) E^(b)` of `U_√ℏ`, with the `U(a, b)` series
in the Cartan part, pairs by the clasp form with `t ^ (|m| + |n|) F^(m) K_m K_{2μ} E^(n)` to
`q ^ (ρ, |E_n|) C(n, m) U(n, m)(-μ) / (u''(m) u''(n))`. The ribbon element is diagonal of this
shape, so this gives the twist form `T₊` on such monomials.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Propositions 4.10 and 4.13.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.isClaspValue_triangular`: the pairing.
* `Canon.FormalQuantumGroup.IsStandardData.exists_isTwistFormValue_one`: the values of `T₊`.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] {k : Type*} [Field k] [Algebra ℚ k] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

omit [DecidableEq I] [Fintype I] in
/-- Placing an element between two others in a leg takes sums to sums. -/
theorem hasAdicSum_rootLeg_mul_mul {ι : Type*} {c : ι → PowerSeries k}
    {f : ι → FormalQuantumGroup D.a d} {x : FormalQuantumGroup D.a d}
    (h : HasAdicSum (X : PowerSeries k) (fun i ↦ c i • f i) x) (A B : FormalQuantumGroup D.a d) :
    HasAdicSum (X : PowerSeries k)
      (fun i ↦ HAdic.squareParameter (k := k) (c i) • rootLeg D.a d (0 : Fin 1) (A * f i * B))
      (rootLeg D.a d 0 (A * x * B)) := fun N ↦ by
  obtain ⟨s, hs⟩ := h N
  refine ⟨s, fun s' hs' ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs s' hs'
  refine ⟨(X : PowerSeries k) ^ N • rootLeg D.a d 0 (A * y * B), ?_⟩
  rw [smul_smul, ← pow_add, ← two_mul, ← HAdic.squareParameter_X_pow (k := k), ← rootLeg_smul,
    ← smul_mul_assoc, ← mul_smul_comm, ← hy, mul_sub, sub_mul, map_sub, Finset.mul_sum,
    Finset.sum_mul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [mul_smul_comm, smul_mul_assoc, rootLeg_smul]

variable (D d w) in
/-- The exponent `(ρ, |E_n|) = ∑ n_r (ρ, γ_r)`. -/
def rhoDegree (n : Fin w.length → ℕ) : ℤ :=
  ∑ r, (n r : ℤ) * ∑ i, D.wordRoot w r i * (D.d i : ℤ)

variable [CharZero k]

/-- The clasp form of a triangular element at a monomial with a power of `K` in the middle. -/
theorem IsStandardData.isClaspValue_triangular (h : IsStandardData D d w)
    (C' : (Fin w.length → ℕ) × (Fin w.length → ℕ) → PowerSeries k)
    {U : (Fin w.length → ℕ) × (Fin w.length → ℕ) → FormalQuantumGroup D.a d}
    {e : (Fin w.length → ℕ) × (Fin w.length → ℕ) → (I → ℕ) → PowerSeries k}
    (hU : ∀ p, HasAdicSum (X : PowerSeries k) (fun κ ↦ e p κ • fundamentalMonomial D d κ) (U p))
    (he : ∀ p κ, (X : PowerSeries k) ^ (∑ i, κ i) ∣ HAdic.squareParameter (k := k) (e p κ))
    {x : RootPower D.a d 1}
    (hx : HasAdicSum (X : PowerSeries k) (fun p ↦
      (C' p * X ^ (∑ r, p.1 r + ∑ r, p.2 r)) • rootLeg D.a d (0 : Fin 1)
        (pbwMonomial D d w p.1 0 0 * U p * pbwMonomial D d w 0 0 p.2)) x)
    (m n : Fin w.length → ℕ) (μ : I →₀ ℤ) {u : PowerSeries k}
    (hu : HasAdicSum (X : PowerSeries k)
      (fun κ ↦ e (n, m) κ * C (∏ i, (-((μ i : k) * d i)) ^ κ i)) u) :
    ∃ z, IsClaspValue D d w x ((X : PowerSeries k) ^ (∑ r, m r + ∑ r, n r) •
        rootLeg D.a d 0 (pbwMonomial D d w m 0 0 * K D.a d (2 • μ) * pbwMonomial D d w 0 0 n)) z ∧
      z * HAdic.squareParameter (k := k) (claspFactor d w m * claspFactor d w n) =
        C' (n, m) * HAdic.squareParameter (k := k)
          ((QuantumGroup.formalExp (rhoDegree D w n : k) : PowerSeries k) * u) := by
  classical
  choose v hv using he
  have hunit : ∀ J, IsUnit (HAdic.squareParameter (k := k) (claspUnit D d w J)) := fun J ↦
    (isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 (constantCoeff_claspUnit_ne_zero J))).map _
  choose iv hiv using fun J ↦ (hunit J).exists_left_inv
  set E : PBWIndex w → PowerSeries k :=
    fun J ↦ C' (J.2.2, J.1) * v (J.2.2, J.1) J.2.1 * iv J with hE
  have hxE : HasAdicSum (X : PowerSeries k) (fun J ↦ E J • claspDual D d w h J) x := by
    let σ : ((Fin w.length → ℕ) × (Fin w.length → ℕ)) × (I → ℕ) ≃ PBWIndex w :=
      { toFun := fun p ↦ (p.1.2, p.2, p.1.1), invFun := fun J ↦ ((J.2.2, J.1), J.2.1)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    suffices hs : HasAdicSum (X : PowerSeries k) (fun p ↦ E (σ p) • claspDual D d w h (σ p)) x by
      simpa [Function.comp_def] using hs.comp_equiv σ.symm
    have hterm : ∀ p κ, E (σ (p, κ)) • claspDual D d w h (σ (p, κ)) =
        (C' p * X ^ (∑ r, p.1 r + ∑ r, p.2 r)) •
          (HAdic.squareParameter (k := k) (e p κ) • rootLeg D.a d (0 : Fin 1)
            (pbwMonomial D d w p.1 0 0 * fundamentalMonomial D d κ *
              pbwMonomial D d w 0 0 p.2)) := fun p κ ↦ by
      rw [claspDual, smul_smul, smul_smul, hv]
      congr 1
      simp only [hE, σ, Equiv.coe_fn_mk, PBWIndex.degree, pow_add, Prod.mk.eta]
      linear_combination (C' p * v p κ * X ^ (∑ r, p.2 r) * X ^ (∑ i, κ i) * X ^ (∑ r, p.1 r)) *
        hiv (p.2, κ, p.1)
    refine HasAdicSum.of_rows (fun p ↦ ?_) (fun N ↦ ?_) hx
    · simp only [hterm]
      exact ((hasAdicSum_rootLeg_mul_mul (hU p) _ _).smul _)
    · refine ⟨(Finset.range N).biUnion (fun j ↦ Finset.univ.piAntidiag j) ×ˢ
        (Finset.range N).biUnion (fun j ↦ Finset.univ.piAntidiag j), fun p hp ↦ ?_⟩
      have hN : N ≤ ∑ r, p.1 r + ∑ r, p.2 r := by
        change N ≤ Finset.univ.sum p.1 + Finset.univ.sum p.2
        simp only [Finset.mem_product, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, exists_eq_right'] at hp
        omega
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hN
      refine ⟨⟨_, by rw [hq, pow_add, mul_left_comm, mul_smul]⟩, fun κ ↦ ⟨_, by
        rw [hterm, hq, pow_add, mul_left_comm, mul_smul]⟩⟩
  set c : PBWIndex w → PowerSeries k := fun J ↦ if J.1 = m ∧ J.2.2 = n then
    X ^ (∑ i, J.2.1 i) *
      C (∏ i, algebraMap ℚ k ((J.2.1 i).factorial : ℚ)⁻¹ * (μ i : k) ^ J.2.1 i) else 0 with hc
  set emb : (I → ℕ) → PBWIndex w := fun κ ↦ (m, κ, n) with hemb
  have hinj : Function.Injective emb := fun κ κ' hκ ↦ congrArg (fun J ↦ J.2.1) hκ
  have hout : ∀ J ∉ Set.range emb, c J = 0 := fun J hJ ↦
    if_neg fun hJ' ↦ hJ ⟨J.2.1, by rw [hemb, ← hJ'.1, ← hJ'.2]⟩
  have hcnull : IsAdicNull (X : PowerSeries k) c := fun N ↦
    (((Finset.range N).biUnion fun j ↦ Finset.univ.piAntidiag j).finite_toSet.image emb).subset
      fun J hJ ↦ by
        obtain ⟨κ, rfl⟩ : J ∈ Set.range emb := by
          by_contra hr
          exact hJ ⟨0, by rw [hout J hr, smul_zero]⟩
        refine ⟨κ, ?_, rfl⟩
        by_contra hlt
        simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_piAntidiag,
          Finset.mem_univ, implies_true, and_true, exists_eq_right', not_lt] at hlt
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hlt
        exact hJ ⟨_, by simp only [hc, hemb, and_self, if_true, hq, pow_add, mul_assoc,
          smul_eq_mul]; rfl⟩
  have hy : HasAdicSum (X : PowerSeries k)
      (fun J ↦ c J • coreTensorBasis D d w h fun _ : Fin 1 ↦ J)
      ((X : PowerSeries k) ^ (∑ r, m r + ∑ r, n r) •
        rootLeg D.a d 0 (pbwMonomial D d w m 0 0 * K D.a d (2 • μ) *
          pbwMonomial D d w 0 0 n)) := by
    refine HasAdicSum.of_comp hinj (fun J hJ ↦ by rw [hout J hJ, zero_smul]) ?_
    convert (hasAdicSum_rootLeg_mul_mul (hasAdicSum_K_two_smul (D := D) (d := d) μ)
      (pbwMonomial D d w m 0 0) (pbwMonomial D d w 0 0 n)).smul
      ((X : PowerSeries k) ^ (∑ r, m r + ∑ r, n r)) using 1
    funext κ
    rw [Function.comp_apply, Pi.smul_apply, smul_smul]
    have eP : pbwMonomial D d w m 0 0 * cartanMonomial D.a d κ * pbwMonomial D d w 0 0 n =
        pbwMonomial D d w m κ n := by simp [pbwMonomial, mul_assoc]
    rw [eP, coreTensorBasis]
    simp only [hc, hemb, and_self, if_true, smul_smul, List.ofFn_succ, List.ofFn_zero,
      List.prod_singleton, Fin.sum_univ_one, PBWIndex.degree, map_mul, map_pow, pow_add]
    congr 1
    rw [show HAdic.squareParameter (k := k) (X : PowerSeries k) = X ^ 2 by
      simpa using HAdic.squareParameter_X_pow (k := k) (A := k) 1, ← pow_mul, two_mul, pow_add,
      HAdic.squareParameter_C]
    ring
  obtain ⟨P, hP⟩ : ∃ P, P * HAdic.squareParameter (k := k) (claspFactor d w m *
      claspFactor d w n) = HAdic.squareParameter (k := k)
        (QuantumGroup.formalExp (rhoDegree D w n : k) : PowerSeries k) := by
    obtain ⟨g, hg⟩ : ∃ g, g * HAdic.squareParameter (k := k)
        (claspFactor d w m * claspFactor d w n) = 1 := by
      refine ((isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ?_)).map _).exists_left_inv
      rw [map_mul]
      exact mul_ne_zero (constantCoeff_claspFactor_ne_zero m) (constantCoeff_claspFactor_ne_zero n)
    exact ⟨_, by rw [mul_assoc, hg, mul_one]⟩
  refine ⟨C' (n, m) * P * HAdic.squareParameter (k := k) u, ⟨h, E, c, hxE, hcnull, hy, ?_⟩, by
    rw [map_mul (HAdic.squareParameter (k := k)) _ u]
    linear_combination (C' (n, m) * HAdic.squareParameter (k := k) u) * hP⟩
  refine HasAdicSum.of_comp hinj (fun J hJ ↦ by rw [hout J hJ, mul_zero]) ?_
  change HasAdicSum _ _ ((C' (n, m) * P) • HAdic.squareParameter (k := k) u)
  convert (hasAdicSum_squareParameter hu).smul (C' (n, m) * P) using 1
  funext κ
  rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  simp only [hE, hc, hemb, and_self, if_true, map_mul]
  refine (hunit (m, κ, n)).mul_left_cancel ?_
  rw [mul_assoc (C' (n, m) * v (n, m) κ) (iv _), ← mul_assoc, mul_comm _ (C' (n, m) * v (n, m) κ),
    mul_assoc, ← mul_assoc _ (iv _), mul_comm _ (iv _), hiv, one_mul, ← mul_assoc,
    mul_assoc (C' (n, m)), mul_comm (v _ _), ← hv]
  rw [claspUnit, map_mul, map_mul, map_mul, HAdic.squareParameter_C]
  have hρ : (∑ r, (n r : k) * ∑ i, (D.wordRoot w r i : k) * (d i : k)) = (rhoDegree D w n : k) := by
    simp only [rhoDegree, h.coe_scaling]; push_cast; rfl
  have hzero : QuantumGroup.formalExp (0 : k) = 1 := by
    simpa using QuantumGroup.formalExp_intCast_mul (0 : ℤ) (1 : k)
  have hexp : HAdic.squareParameter (k := k)
      (QuantumGroup.formalExp (-(rhoDegree D w n : k)) : PowerSeries k) *
      HAdic.squareParameter (k := k)
        (QuantumGroup.formalExp (rhoDegree D w n : k) : PowerSeries k) = 1 := by
    rw [← map_mul, ← Units.val_mul, ← QuantumGroup.formalExp_add, neg_add_cancel,
      hzero, Units.val_one, map_one]
  have hfac : C (∏ i, algebraMap ℚ k ((-1) ^ κ i / ((κ i).factorial : ℚ)) *
      (((d i)⁻¹ ^ κ i : kˣ) : k)) * C (∏ i, (-((μ i : k) * d i)) ^ κ i) =
      C (∏ i, algebraMap ℚ k ((κ i).factorial : ℚ)⁻¹ * (μ i : k) ^ κ i) := by
    rw [← map_mul, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [div_eq_mul_inv, map_mul, map_pow, map_neg, map_one, Units.val_pow_eq_pow_val,
      mul_assoc (_ * algebraMap ℚ k _), ← mul_pow, mul_comm ((-1 : k) ^ κ i), mul_assoc, ← mul_pow,
      Units.val_inv_eq_inv_val]
    congr 2
    field_simp [(d i).ne_zero]
  dsimp only
  simp only [hρ, HAdic.squareParameter_C]
  rw [map_mul] at hP
  linear_combination
    (-(C' (n, m) * HAdic.squareParameter (k := k) (e (n, m) κ))) * hfac +
      (C' (n, m) * C (∏ i, algebraMap ℚ k ((-1) ^ κ i / ((κ i).factorial : ℚ)) *
        (((d i)⁻¹ ^ κ i : kˣ) : k)) * C (∏ i, (-((μ i : k) * d i)) ^ κ i) *
          HAdic.squareParameter (k := k) (e (n, m) κ) *
            (-HAdic.squareParameter (k := k)
              (QuantumGroup.formalExp (-(rhoDegree D w n : k)) : PowerSeries k))) * hP +
      (-(C' (n, m) * C (∏ i, algebraMap ℚ k ((-1) ^ κ i / ((κ i).factorial : ℚ)) *
        (((d i)⁻¹ ^ κ i : kˣ) : k)) * C (∏ i, (-((μ i : k) * d i)) ^ κ i) *
          HAdic.squareParameter (k := k) (e (n, m) κ))) * hexp

omit [Fintype I] [CharZero k] [Algebra ℚ k] in
/-- The roots of the word sum to an element that pairs as twice the Weyl vector. -/
theorem form_sum_wordRoot (h : IsStandardData D d w) (μ : I →₀ ℤ) :
    D.form (∑ r, D.wordRoot w r) μ = 2 * D.weightPairing D.weylVector μ := by
  have hD := h.isFiniteType
  have hw := h.isLongestWord
  have hsum : ∑ r, D.wordRoot w r = D.twoRho := by
    rw [CartanDatum.twoRho, finsum_mem_eq_finite_toFinset_sum _ hD.finite_positiveRoots,
      show hD.finite_positiveRoots.toFinset = Finset.univ.image (D.wordRoot w) from
        Finset.coe_injective (by simp [hw.range_wordRoot hD]),
      Finset.sum_image fun r _ r' _ e ↦ hw.1.wordRoot_injective hD e]
  rw [hsum, D.form_comm, ← D.weightPairing_rootHom, hD.rootHom_twoRho_eq, D.weightPairing_smul]

/-- The values of `T₊` at the monomials with a power of `K` in the middle. -/
theorem IsStandardData.exists_isTwistFormValue_one (h : IsStandardData D d w)
    (m n : Fin w.length → ℕ) (μ : I →₀ ℤ) :
    ∃ z, IsTwistFormValue D d w 1 ((X : PowerSeries k) ^ (∑ r, m r + ∑ r, n r) •
        rootLeg D.a d 0 (pbwMonomial D d w m 0 0 * K D.a d (2 • μ) * pbwMonomial D d w 0 0 n)) z ∧
      z * HAdic.squareParameter (k := k) (claspFactor d w m) =
        if m = n then HAdic.squareParameter (k := k) (QuantumGroup.formalExp
          ((rhoDegree D w n + (D.weightPairing D.weylVector μ - D.halfNorm μ) : ℤ) : k) :
            PowerSeries k) else 0 := by
  classical
  obtain ⟨r, hr⟩ := exists_isRibbonSum d D w h
  obtain ⟨e, he, hdvd, heval⟩ := exists_gaussCartan_expansion (D := D) h.coe_scaling h.isUnit_det
    (-∑ r, D.wordRoot w r) (algebraMap ℚ k (-1 / 2))
  set C' : (Fin w.length → ℕ) × (Fin w.length → ℕ) → PowerSeries k :=
    fun p ↦ if p.1 = p.2 then HAdic.squareParameter (k := k) (claspFactor d w p.1) else 0
  have hx : HasAdicSum (X : PowerSeries k) (fun p ↦
      (C' p * X ^ (∑ r, p.1 r + ∑ r, p.2 r)) • rootLeg D.a d (0 : Fin 1)
        (pbwMonomial D d w p.1 0 0 * ribbonCartan D d w * pbwMonomial D d w 0 0 p.2)) r := by
    refine HasAdicSum.of_comp (e := fun l ↦ (l, l)) (fun _ _ h ↦ congrArg Prod.fst h)
      (fun p hp ↦ ?_) ?_
    · rw [show C' p = 0 from if_neg fun e ↦ hp ⟨p.1, Prod.ext rfl e⟩, zero_mul, zero_smul]
    · simpa [C', Function.comp_def, ← two_mul] using hr.2
  obtain ⟨z, hz, hz'⟩ := h.isClaspValue_triangular C' (U := fun _ ↦ ribbonCartan D d w)
    (e := fun _ ↦ e) (fun _ ↦ he) (fun _ ↦ hdvd) hx m n μ (heval μ)
  refine ⟨z, ⟨r, r, hr, by rw [if_pos rfl], hz⟩, ?_⟩
  have hne : HAdic.squareParameter (k := k) (claspFactor d w n) ≠ 0 :=
    ((isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2
      (constantCoeff_claspFactor_ne_zero (d := d) n))).map _).ne_zero
  refine mul_right_cancel₀ hne ?_
  rw [mul_assoc, ← map_mul, hz']
  simp only [C', eq_comm (a := n)]
  split_ifs with hmn
  · subst hmn
    rw [mul_comm, ← Units.val_mul, ← QuantumGroup.formalExp_add]
    congr 3
    rw [map_neg, LinearMap.neg_apply, form_sum_wordRoot h, ← D.two_mul_halfNorm, neg_div,
      map_neg]
    push_cast
    have half2 : algebraMap ℚ k (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]; norm_num
    congr 1
    linear_combination ((D.weightPairing D.weylVector μ : k) - (D.halfNorm μ : k)) * half2
  · simp

end Canon.FormalQuantumGroup

end
