import Canon.RingTheory.FormalGroup.Cartier.Universal
import Mathlib.RingTheory.Ideal.Quotient.Basic

noncomputable section

namespace CurveExpression

variable {R : Type*} [CommRing R] {m : ℕ} {C : ℕ+ → ℕ+ → Fin m → Fin m → R}

private theorem mk_dvd_zero_pow (n : ℕ) :
    (PowerSeries.mk fun k ↦ if n + 1 ∣ k then (0 : R) ^ (k / (n + 1)) else 0) = 1 := by
  ext k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [if_neg hk.ne']
    split_ifs with h
    · exact zero_pow (Nat.div_pos (Nat.le_of_dvd hk h) n.succ_pos).ne'
    · rfl

private theorem teichmullerSumAux_one_sub (a : R) (n : ℕ) :
    teichmullerSumAux (1 - PowerSeries.C a * PowerSeries.X) (n + 1) = 1 := by
  induction n with
  | zero =>
    have hc : PowerSeries.coeff 1 (1 - PowerSeries.C a * PowerSeries.X) = -a := by
      simp [PowerSeries.coeff_one]
    rw [teichmullerSumAux, teichmullerSumAux, zero_add, hc, neg_neg]
    ext k
    rw [sub_mul, one_mul, mul_assoc, map_sub]
    cases k with
    | zero => simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
    | succ k => simp [PowerSeries.coeff_succ_X_mul, pow_succ, mul_comm]
  | succ n ih =>
    rw [teichmullerSumAux, ih, one_mul, PowerSeries.coeff_one, if_neg (by omega), neg_zero]
    exact mk_dvd_zero_pow (n + 1)

private theorem teichmullerSumCoeff_cons_zeros (a : R) (z : Multiset R) (hz : ∀ b ∈ z, b = 0)
    {i : ℕ} (hi : 2 ≤ i) : teichmullerSumCoeff (a ::ₘ z) i = 0 := by
  have hP : ((a ::ₘ z).map fun b ↦ 1 - PowerSeries.C b * PowerSeries.X).prod =
      1 - PowerSeries.C a * PowerSeries.X := by
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_eq_one, mul_one]
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    rw [hz b hb, map_zero, zero_mul, sub_zero]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  rw [teichmullerSumCoeff, hP, show k + 2 - 1 = k + 1 by omega, teichmullerSumAux_one_sub,
    PowerSeries.coeff_one, if_neg (by omega), neg_zero]

private theorem sum_cons_zeros {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → Multiset R)
    (p : ι) (hp : p ∈ S) {c : R} (hf : ∃ z, f p = c ::ₘ z ∧ ∀ a ∈ z, a = 0)
    (hS : ∀ q ∈ S, q ≠ p → ∀ a ∈ f q, a = 0) :
    ∃ z, ∑ q ∈ S, f q = c ::ₘ z ∧ ∀ a ∈ z, a = 0 := by
  obtain ⟨z, hz, hz0⟩ := hf
  refine ⟨z + ∑ q ∈ S.erase p, f q, ?_, fun a ha ↦ ?_⟩
  · rw [← Finset.add_sum_erase S f hp, hz, Multiset.cons_add]
  · rcases Multiset.mem_add.1 ha with ha | ha
    · exact hz0 a ha
    · obtain ⟨q, hq, haq⟩ := Multiset.mem_sum.1 ha
      exact hS q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq) a haq

private theorem rewriteTerms_cons_zeros (input : ℕ → Fin m → Multiset R) (x : ℕ → Fin m → R)
    (h : ∀ s, 0 < s → ∀ j, ∃ z, input s j = x s j ::ₘ z ∧ ∀ a ∈ z, a = 0) :
    ∀ s, 0 < s → ∀ j, ∃ z, rewriteTerms C input s j = x s j ::ₘ z ∧ ∀ a ∈ z, a = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs j
  obtain ⟨z, hz, hz0⟩ := h s hs j
  rw [rewriteTerms, hz, Multiset.cons_add]
  refine ⟨_, rfl, fun a ha ↦ ?_⟩
  rcases Multiset.mem_add.1 ha with ha | ha
  · exact hz0 a ha
  obtain ⟨d, -, ha⟩ := Multiset.mem_sum.1 ha
  obtain ⟨i, hi, ha⟩ := Multiset.mem_sum.1 ha
  obtain ⟨k, -, ha⟩ := Multiset.mem_sum.1 ha
  rw [Multiset.mem_singleton] at ha
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.1 d.2
  obtain ⟨z', hz', hz'0⟩ := ih d hlt (Nat.pos_of_dvd_of_pos hdvd hs) k
  rw [Finset.mem_filter, Nat.mem_divisors] at hi
  rw [ha, hz', teichmullerSumCoeff_cons_zeros _ _ hz'0 hi.2, zero_pow, zero_mul]
  exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hi.1.2) hi.1.1) (by omega)).ne'

private theorem normalize_coeff (input : ℕ → Fin m → Multiset R) (x : ℕ → Fin m → R)
    (h : ∀ s, 0 < s → ∀ j, ∃ z, input s j = x s j ::ₘ z ∧ ∀ a ∈ z, a = 0) (s : ℕ+) (j : Fin m) :
    (normalize input : CurveExpression R m C).coeff s j = x s j := by
  obtain ⟨z, hz, hz0⟩ := rewriteTerms_cons_zeros (C := C) input x h s s.pos j
  show (rewriteTerms C input s j).sum = _
  rw [hz, Multiset.sum_cons, Multiset.sum_eq_zero hz0, add_zero]

private theorem exp_ne_zero {N e n d : ℕ} (hN : 0 < N) (he : e ∣ N) (hn : 0 < n) (hd : d ∣ n) :
    N / e * (n / d) ≠ 0 :=
  mul_ne_zero (Nat.div_pos (Nat.le_of_dvd hN he) (Nat.pos_of_dvd_of_pos he hN)).ne'
    (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)).ne'

/-- `f_n` of an expression `⟨b⟩δ_i`: the coefficients `b^{sn} C(n, s)_{j,i}`. -/
private theorem frobenius_single (n : ℕ+) (x : CurveExpression R m C) (i : Fin m) (b : R)
    (hx : ∀ s j, x.coeffNat s j = if s = 1 ∧ j = i then b else 0) (s : ℕ+) (j : Fin m) :
    (x.frobenius n).coeff s j = b ^ ((s : ℕ) * n) * C n s j i := by
  unfold frobenius
  rw [normalize_coeff _ (fun N k ↦ b ^ (N * n) * C n N.toPNat' k i)]
  · simp
  intro N hN k
  apply sum_cons_zeros _ _ 1 (Nat.one_mem_divisors.2 n.ne_zero)
  · apply sum_cons_zeros _ _ 1 (Finset.mem_filter.2 ⟨Nat.one_mem_divisors.2 hN.ne', by simp⟩)
    · apply sum_cons_zeros _ _ i (Finset.mem_univ _)
      · exact ⟨0, by simp [hx], by simp⟩
      · intro q _ hq a ha
        rw [Multiset.eq_of_mem_replicate ha, hx, if_neg (by simp [hq]), zero_pow, zero_mul]
        exact exp_ne_zero hN (one_dvd N) n.pos (one_dvd _)
    · intro e he he1 a ha
      obtain ⟨q, -, ha⟩ := Multiset.mem_sum.1 ha
      have he' := Nat.mem_divisors.1 (Finset.mem_filter.1 he).1
      rw [Multiset.eq_of_mem_replicate ha, hx, if_neg (by simp [he1]), zero_pow, zero_mul]
      exact exp_ne_zero hN he'.1 n.pos (one_dvd _)
  · intro d hd hd1 a ha
    obtain ⟨e, he, ha⟩ := Multiset.mem_sum.1 ha
    obtain ⟨q, -, ha⟩ := Multiset.mem_sum.1 ha
    have he' := Nat.mem_divisors.1 (Finset.mem_filter.1 he).1
    have hed : e * d ≠ 1 := fun h ↦ hd1 (Nat.eq_one_of_mul_eq_one_left h)
    rw [Multiset.eq_of_mem_replicate ha, hx, if_neg (by simp [hed]), zero_pow, zero_mul]
    exact exp_ne_zero hN he'.1 n.pos (Nat.mem_divisors.1 hd).1

private theorem coeffNat_basis (i : Fin m) (s : ℕ) (j : Fin m) :
    (basis i : CurveExpression R m C).coeffNat s j = if s = 1 ∧ j = i then 1 else 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [coeffNat]
  · rw [coeffNat, dif_pos hs]
    rfl

/-- `rewriteTerms` with the sum over the proper divisors un-attached. -/
private theorem rewriteTerms_eq (input : ℕ → Fin m → Multiset R) (s : ℕ) (j : Fin m) :
    rewriteTerms C input s j = input s j + ∑ d ∈ s.properDivisors, ∑ i ∈ (s / d).divisors with
      2 ≤ i, ∑ k : Fin m, {teichmullerSumCoeff (rewriteTerms C input d k) i ^ (s / d / i) *
        C i.toPNat' (s / d / i).toPNat' j k} := by
  rw [rewriteTerms]
  exact congrArg _ (Finset.sum_attach _ fun d ↦ ∑ i ∈ (s / d).divisors with 2 ≤ i,
    ∑ k : Fin m, {teichmullerSumCoeff (rewriteTerms C input d k) i ^ (s / d / i) *
      C i.toPNat' (s / d / i).toPNat' j k})

/-- At position `1` nothing is added to the input terms. -/
private theorem rewriteTerms_one (input : ℕ → Fin m → Multiset R) (j : Fin m) :
    rewriteTerms C input 1 j = input 1 j := by
  rw [rewriteTerms_eq, show Nat.properDivisors 1 = ∅ from rfl, Finset.sum_empty, add_zero]

private theorem teichmullerSumCoeff_one_one :
    teichmullerSumCoeff (1 ::ₘ {1} : Multiset R) 2 = -1 := by
  norm_num [teichmullerSumCoeff, teichmullerSumAux, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, PowerSeries.coeff_one, PowerSeries.coeff_X]

/-- If every `C(n, r)_{j,k}` with `n ≠ 1` lies in the ideal `I`, the rewriting keeps terms in `I`:
each added term carries a factor `C(i, ·)` with `i ≥ 2`. -/
private theorem rewriteTerms_mem {I : Ideal R} (hC : ∀ n : ℕ+, n ≠ 1 → ∀ r j k, C n r j k ∈ I)
    (input : ℕ → Fin m → Multiset R) (hin : ∀ s j, ∀ a ∈ input s j, a ∈ I) (s : ℕ) (j : Fin m) :
    ∀ a ∈ rewriteTerms C input s j, a ∈ I := by
  intro a ha
  rw [rewriteTerms_eq] at ha
  rcases Multiset.mem_add.1 ha with ha | ha
  · exact hin s j a ha
  obtain ⟨d, -, ha⟩ := Multiset.mem_sum.1 ha
  obtain ⟨i, hi, ha⟩ := Multiset.mem_sum.1 ha
  obtain ⟨k, -, ha⟩ := Multiset.mem_sum.1 ha
  have hi2 := (Finset.mem_filter.1 hi).2
  rw [Multiset.mem_singleton.1 ha]
  refine I.mul_mem_left _ (hC _ (fun h ↦ ?_) _ _ _)
  have h' := congrArg PNat.val h
  rw [PNat.toPNat'_coe (by omega), PNat.one_coe] at h'
  omega

/-- If every `C(n, r)_{j,k}` with `n ≠ 1` lies in `I` and so does every coefficient of `x`, then
so does every coefficient of `f_n x`. -/
private theorem frobenius_coeff_mem {I : Ideal R} (hC : ∀ n : ℕ+, n ≠ 1 → ∀ r j k, C n r j k ∈ I)
    (n : ℕ+) (x : CurveExpression R m C) (hx : ∀ s j, x.coeff s j ∈ I) (s : ℕ+) (j : Fin m) :
    (x.frobenius n).coeff s j ∈ I := by
  unfold frobenius
  refine multiset_sum_mem _ (rewriteTerms_mem hC _ (fun N k a ha ↦ ?_) s j)
  obtain ⟨d, hd, ha⟩ := Multiset.mem_sum.1 ha
  obtain ⟨e, he, ha⟩ := Multiset.mem_sum.1 ha
  obtain ⟨q, -, ha⟩ := Multiset.mem_sum.1 ha
  have he' := Nat.mem_divisors.1 (Finset.mem_filter.1 he).1
  rw [Multiset.eq_of_mem_replicate ha]
  refine I.mul_mem_right _ (I.pow_mem_of_mem ?_ _ (Nat.pos_of_ne_zero
    (exp_ne_zero (Nat.pos_of_ne_zero he'.2) he'.1 n.pos (Nat.mem_divisors.1 hd).1)))
  unfold coeffNat
  split_ifs
  · exact hx _ _
  · exact I.zero_mem

/-- (27.5.18): `f_nδ_i = Σ_{s,j} V_s⟨C(n, s)_{j,i}⟩δ_j`. -/
theorem frobenius_basis (n : ℕ+) (i : Fin m) (s : ℕ+) (j : Fin m) :
    ((basis i : CurveExpression R m C).frobenius n).coeff s j = C n s j i := by
  rw [frobenius_single n _ i 1 (coeffNat_basis i), one_pow, one_mul]

/-- `f_n⟨a⟩δ_i = ⟨aⁿ⟩f_nδ_i`: the coefficients of `f_n⟨a⟩δ_i` are `a^{sn} C(n, s)_{j,i}`. -/
theorem frobenius_homothety_basis (n : ℕ+) (a : R) (i : Fin m) (s : ℕ+) (j : Fin m) :
    (((basis i : CurveExpression R m C).homothety a).frobenius n).coeff s j =
      a ^ ((s : ℕ) * n) * C n s j i := by
  refine frobenius_single n _ i a (fun s j ↦ ?_) s j
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [coeffNat]
  · rw [coeffNat, dif_pos hs]
    change a ^ s * (if s = 1 ∧ j = i then 1 else 0) = _
    split_ifs with h
    · rw [h.1, pow_one, mul_one]
    · rw [mul_zero]

/-- The sum is not coefficientwise: `δ_i + δ_i` has `V_2`-coefficient `-C(2, 1)_{j,i}`, from
`⟨1⟩ + ⟨1⟩ = ⟨2⟩ - V_2⟨1⟩f_2 + ⋯` (`r_2(1, 1) = -1`). -/
theorem add_basis_self_coeff_two (i j : Fin m) :
    ((basis i : CurveExpression R m C) + basis i).coeff 2 j = -C 2 1 j i := by
  have hsum (M : Fin m → Multiset R) : (∑ k, M k).sum = ∑ k, (M k).sum :=
    map_sum Multiset.sumAddMonoidHom M Finset.univ
  show (rewriteTerms C _ 2 j).sum = _
  rw [rewriteTerms_eq, show Nat.properDivisors 2 = {1} from rfl, Finset.sum_singleton,
    show ((2 / 1 : ℕ).divisors.filter fun i ↦ 2 ≤ i) = {2} by decide, Finset.sum_singleton,
    Multiset.sum_add, hsum]
  simp only [rewriteTerms_one, coeffNat_basis, Multiset.sum_singleton]
  rw [Finset.sum_eq_single i]
  · simp [teichmullerSumCoeff_one_one, show (2 : ℕ).toPNat' = 2 from rfl,
      show (1 : ℕ).toPNat' = 1 from rfl]
  · intro k _ hk
    simp [hk, teichmullerSumCoeff_cons_zeros (0 : R) {0} (by simp) le_rfl]
  · simp

/-- `f_1 = id` when `C(1, r)_{j,k} = δ_{r,1} δ_{j,k}`. -/
theorem frobenius_one (hC : ∀ r j k, C 1 r j k = if r = 1 ∧ j = k then 1 else 0)
    (x : CurveExpression R m C) : x.frobenius 1 = x := by
  ext s j
  unfold frobenius
  rw [normalize_coeff _ (fun N k ↦ x.coeffNat N k)]
  · exact dif_pos s.pos
  intro N hN k
  have h1 : (1 : ℕ).toPNat' = 1 := rfl
  apply sum_cons_zeros _ _ 1 (by simp)
  · apply sum_cons_zeros _ _ N (Finset.mem_filter.2 ⟨Nat.mem_divisors_self N hN.ne', by simp⟩)
    · apply sum_cons_zeros _ _ k (Finset.mem_univ _)
      · exact ⟨0, by simp [Nat.div_self hN, h1, hC], by simp⟩
      · intro q _ hq a ha
        rw [Multiset.eq_of_mem_replicate ha]
        simp [Nat.div_self hN, h1, hC, Ne.symm hq]
    · intro e he heN a ha
      obtain ⟨q, -, ha⟩ := Multiset.mem_sum.1 ha
      have he' := Nat.mem_divisors.1 (Finset.mem_filter.1 he).1
      rw [Multiset.eq_of_mem_replicate ha, PNat.one_coe, Nat.div_one, h1, hC, if_neg, mul_zero]
      rintro ⟨h, -⟩
      apply heN
      refine Nat.eq_of_dvd_of_div_eq_one he'.1 ?_
      have h' := congrArg PNat.val h
      rw [PNat.toPNat'_coe
        (Nat.div_pos (Nat.le_of_dvd hN he'.1) (Nat.pos_of_dvd_of_pos he'.1 hN))] at h'
      exact h'
  · intro d hd hd1
    exact absurd (by simpa using hd) hd1

end CurveExpression

namespace UniversalCurveRing

variable {m : ℕ}

/-- The convention for `n = 1`: `C(1, r)_{j,i} = δ_{r,1} δ_{j,i}` in `Lc`. -/
theorem structureConst_one (r : ℕ+) (j i : Fin m) :
    structureConst 1 r j i = if r = 1 ∧ j = i then 1 else 0 := by
  simp [structureConst]

/-- `C(n, r)_{j,i}` is homogeneous of degree `nr - 1` for the grading `weight` of `Lc`. -/
theorem isWeightedHomogeneous_structureConst (n r : ℕ+) (j i : Fin m) :
    (structureConst n r j i).IsWeightedHomogeneous weight ((n : ℕ) * r - 1) := by
  unfold structureConst
  split_ifs with hn h
  · subst hn
    rw [h.1]
    exact MvPolynomial.isWeightedHomogeneous_one ℤ weight
  · exact MvPolynomial.isWeightedHomogeneous_zero ℤ weight _
  · exact MvPolynomial.isWeightedHomogeneous_X ℤ weight _

/-- Remark (27.5.27): `Y_{1,l,s,j,i} = C(l, s)_{j,i}`, so `𝔞` is generated by the `l, n ≥ 2`
relations. -/
theorem frobeniusComp_one_left (l s : ℕ+) (j i : Fin m) :
    frobeniusComp 1 l s j i = structureConst l s j i := by
  unfold frobeniusComp
  rw [CurveExpression.frobenius_one structureConst_one, CurveExpression.frobenius_basis]

/-- An ideal of `Lc` containing every indeterminate contains `Y_{n,l,s,j,i}` for `l ≠ 1`. -/
private theorem frobeniusComp_mem {I : Ideal (UniversalCurveRing m)}
    (hI : ∀ v, MvPolynomial.X v ∈ I) (n : ℕ+) {l : ℕ+} (hl : l ≠ 1) (s : ℕ+) (j i : Fin m) :
    frobeniusComp n l s j i ∈ I := by
  have hC : ∀ n : ℕ+, n ≠ 1 → ∀ r (j k : Fin m), structureConst n r j k ∈ I :=
    fun n hn r j k ↦ by
      rw [structureConst, dif_neg hn]
      exact hI _
  exact CurveExpression.frobenius_coeff_mem hC n _ (fun s j ↦ by
    rw [CurveExpression.frobenius_basis]
    exact hC l hl s j i) s j

/-- The standard basis element `δ_1` of the universal curve module `𝔊e` for `m = 1`: an expression
over `Lc = ℤ[C(n, r)_{1,1} | n ≠ 1]` with the universal structure constants `C(n, r)_{1,1}`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16). -/
def curveModuleDelta : CurveExpression (UniversalCurveRing 1) 1 structureConst :=
  CurveExpression.basis 0

/-- `δ_1 = V_1⟨1⟩δ_1`: its `(1, 1)`-coefficient is `1`. -/
theorem curveModuleDelta_coeff_one : curveModuleDelta.coeff 1 0 = 1 := by
  simp [curveModuleDelta, CurveExpression.basis]

/-- (27.5.18) in `𝔊e`: the `V_1`-coefficient of `f_2δ_1` is the indeterminate `C(2, 1)_{1,1}`. -/
theorem curveModuleDelta_frobenius_two_coeff_one :
    (curveModuleDelta.frobenius 2).coeff 1 0 = MvPolynomial.X (⟨2, by decide⟩, 1, 0, 0) := by
  rw [curveModuleDelta, CurveExpression.frobenius_basis, structureConst, dif_neg (by decide)]

end UniversalCurveRing

namespace UniversalCartierRing

variable {m : ℕ}

/-- (27.5.28): in `L̄c`, `C(nl, t)_{j,i} = Y_{n,l,t,j,i}`. -/
theorem mk_structureConst_mul (n l t : ℕ+) (j i : Fin m) :
    Ideal.Quotient.mk (UniversalCurveRing.ideal m)
        (UniversalCurveRing.structureConst (n * l) t j i) =
      Ideal.Quotient.mk _ (UniversalCurveRing.frobeniusComp n l t j i) :=
  Ideal.Quotient.eq.2 (Ideal.subset_span ⟨(n, l, t, j, i), rfl⟩)

/-- For `m = 0` there are no generators: `L̄c = ℤ`, in particular `L̄c ≠ 0`. -/
theorem nontrivial_zero : Nontrivial (UniversalCartierRing 0) := by
  have h : UniversalCurveRing.ideal 0 = ⊥ := by
    rw [UniversalCurveRing.ideal, Set.range_eq_empty, Ideal.span_empty]
  exact Ideal.Quotient.nontrivial_iff.2 (by rw [h]; exact bot_ne_top)

/-- Remark (27.5.33): in `𝔊̄e`, `f_nδ_i = Σ V_s⟨C(n, s)_{j,i}⟩δ_j` with the classes in `L̄c`. -/
theorem cartierModule_frobenius_basis (n : ℕ+) (i : Fin m) (s : ℕ+) (j : Fin m) :
    ((CurveExpression.basis i : cartierModule m).frobenius n).coeff s j =
      Ideal.Quotient.mk _ (UniversalCurveRing.structureConst n s j i) :=
  CurveExpression.frobenius_basis n i s j

/-- In `𝔊̄e`, `f_1 = id`. -/
theorem cartierModule_frobenius_one (x : cartierModule m) : x.frobenius 1 = x :=
  CurveExpression.frobenius_one (fun r j k ↦ by
    rw [UniversalCurveRing.structureConst_one]; split_ifs <;> simp) x

end UniversalCartierRing

namespace InfiniteDimFormalGroup

open MvPowerSeries

variable {A : Type*} [CommRing A] {m : ℕ}

/-- (27.4.1): the V-expansion with the structure coefficients converges to `f_nδ_i`. -/
theorem structureCoeff_spec (F : InfiniteDimFormalGroup A (Fin m)) [F.IsComm]
    (D : F.CartierDieudonneModule) (hδ : F.IsVBasis (Curve.standard F)) (n : ℕ+) (i : Fin m) :
    Filter.Tendsto (fun s : Finset (ℕ+ × Fin m) ↦ s.toList.foldr
      (fun p σ ↦ (Curve.standard F p.2).reparam
        (C (F.structureCoeff D hδ n p.1 p.2 i) * X () ^ (p.1 : ℕ))
        (by simp only [map_mul, map_pow, constantCoeff_X, zero_pow p.1.ne_zero, mul_zero]) + σ) 0)
      Filter.atTop (nhds (D.frobenius n (Curve.standard F i))) :=
  (hδ _).exists.choose_spec

/-- (27.4.1): the structure coefficients are the only coefficients whose V-expansion converges to
`f_nδ_i`. -/
theorem structureCoeff_unique (F : InfiniteDimFormalGroup A (Fin m)) [F.IsComm]
    (D : F.CartierDieudonneModule) (hδ : F.IsVBasis (Curve.standard F)) (n : ℕ+) (i : Fin m)
    (a : ℕ+ → Fin m → A)
    (ha : Filter.Tendsto (fun s : Finset (ℕ+ × Fin m) ↦ s.toList.foldr
      (fun p σ ↦ (Curve.standard F p.2).reparam (C (a p.1 p.2) * X () ^ (p.1 : ℕ))
        (by simp only [map_mul, map_pow, constantCoeff_X, zero_pow p.1.ne_zero, mul_zero]) + σ) 0)
      Filter.atTop (nhds (D.frobenius n (Curve.standard F i)))) :
    a = fun r j ↦ F.structureCoeff D hδ n r j i :=
  (hδ _).unique ha (hδ _).exists.choose_spec

private theorem coeff_subst_X_pow {B : Type*} [CommRing B] (n : ℕ+) (f : MvPowerSeries Unit B)
    (k : ℕ) :
    coeff (Finsupp.single () ((n : ℕ) * k))
        (f.subst fun _ : Unit ↦ (X () : MvPowerSeries Unit B) ^ (n : ℕ)) =
      coeff (Finsupp.single () k) f := by
  classical
  have ha : HasSubst fun _ : Unit ↦ (X () ^ (n : ℕ) : MvPowerSeries Unit B) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  rw [coeff_subst ha]
  have hterm (d : Unit →₀ ℕ) : coeff (Finsupp.single () ((n : ℕ) * k))
      (d.prod fun _ e ↦ (X () ^ (n : ℕ)) ^ e : MvPowerSeries Unit B) =
        if d = Finsupp.single () k then 1 else 0 := by
    conv_lhs => rw [Finsupp.unique_single d, Finsupp.prod_single_index (by simp), ← pow_mul,
      coeff_X_pow]
    refine if_congr ?_ rfl rfl
    rw [(Finsupp.single_injective ()).eq_iff, Nat.mul_left_cancel_iff n.pos, eq_comm,
      Finsupp.unique_ext_iff]
    simp
  simp_rw [hterm]
  rw [finsum_eq_single _ (Finsupp.single () k)]
  · simp
  · intro d hd
    simp [hd]

private theorem algebraMap_cyclotomic_injective (n : ℕ+) :
    Function.Injective (algebraMap A (AdjoinRoot (Polynomial.cyclotomic (n : ℕ) A))) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Function.injective_of_subsingleton _
  have hm := Polynomial.cyclotomic.monic (n : ℕ) A
  have key (c : A) : AdjoinRoot.modByMonicHom hm (algebraMap A _ c) = Polynomial.C c := by
    rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, AdjoinRoot.modByMonicHom_mk,
      (Polynomial.modByMonic_eq_self_iff hm).2]
    exact lt_of_le_of_lt Polynomial.degree_C_le (Polynomial.degree_cyclotomic_pos _ A n.pos)
  intro a b h
  exact Polynomial.C_injective (by rw [← key, ← key, h])

/-- The coefficients of `f_n γ` are determined by `frobenius_spec`: the coefficient of `tᵏ` in
`(f_n γ)_i`, mapped to `A[ζ]`, is that of `t^{nk}` in `Σ^F_{k < n} γ(ζᵏ t)`. -/
private theorem algebraMap_coeff_frobenius {F : InfiniteDimFormalGroup A (Fin m)} [F.IsComm]
    (D : F.CartierDieudonneModule) (n : ℕ+) (γ : F.Curve) (i : Fin m) (k : ℕ) :
    algebraMap A (AdjoinRoot (Polynomial.cyclotomic (n : ℕ) A))
        (coeff (Finsupp.single () k) (Mor.toFun (D.frobenius n γ) i)) =
      coeff (Finsupp.single () ((n : ℕ) * k))
        ((List.range ((n : ℕ) - 1)).foldr (fun k σ ↦
          subst₂ (fun i ↦ map (algebraMap A (AdjoinRoot (Polynomial.cyclotomic (n : ℕ) A)))
            (F.law i)) (fun i ↦ rescale (fun _ ↦ AdjoinRoot.root _ ^ k)
              (map (algebraMap A _) (Mor.toFun γ i))) σ)
          (fun i ↦ rescale (fun _ ↦ AdjoinRoot.root _ ^ ((n : ℕ) - 1))
            (map (algebraMap A _) (Mor.toFun γ i))) i) := by
  have h := congrFun (D.frobenius_spec n γ) i
  dsimp only at h
  rw [← h, coeff_subst_X_pow, coeff_map]

/-- `f_1 = id` on the curves of any commutative `F`, from `frobenius_spec` at `n = 1`
(`Φ_1 = X - 1`). -/
theorem CartierDieudonneModule.frobenius_one_apply {F : InfiniteDimFormalGroup A (Fin m)} [F.IsComm]
    (D : F.CartierDieudonneModule) (γ : F.Curve) : D.frobenius 1 γ = γ := by
  refine Mor.ext (funext fun i ↦ MvPowerSeries.ext fun d ↦ ?_)
  obtain ⟨k, rfl⟩ : ∃ k, d = Finsupp.single () k := ⟨d (), Finsupp.unique_single d⟩
  apply algebraMap_cyclotomic_injective 1
  rw [algebraMap_coeff_frobenius]
  change coeff _ (rescale _ (map _ (Mor.toFun γ i))) = _
  rw [coeff_rescale, coeff_map, Finsupp.prod_single_index, PNat.one_coe, one_mul, Nat.sub_self,
    pow_zero, one_pow, one_mul]
  exact pow_zero _

/-- `f_n` is determined by `frobenius_spec`: two Cartier–Dieudonné modules of `F` have the same
`f_n`. -/
theorem CartierDieudonneModule.frobenius_eq_frobenius {F : InfiniteDimFormalGroup A (Fin m)}
    [F.IsComm] (D D' : F.CartierDieudonneModule) : D.frobenius = D'.frobenius := by
  funext n γ
  refine Mor.ext (funext fun i ↦ MvPowerSeries.ext fun d ↦ ?_)
  obtain ⟨k, rfl⟩ : ∃ k, d = Finsupp.single () k := ⟨d (), Finsupp.unique_single d⟩
  apply algebraMap_cyclotomic_injective n
  rw [algebraMap_coeff_frobenius, algebraMap_coeff_frobenius]

/-- `c(n, r, j, i)` does not depend on the Cartier–Dieudonné module `D` (the `generality_note`'s
claim): `frobenius_spec` determines `f_n`. -/
theorem structureCoeff_eq_structureCoeff (F : InfiniteDimFormalGroup A (Fin m)) [F.IsComm]
    (D D' : F.CartierDieudonneModule) (hδ : F.IsVBasis (Curve.standard F)) :
    F.structureCoeff D hδ = F.structureCoeff D' hδ := by
  exact congrArg (fun f : ℕ+ → F.Curve → F.Curve ↦ fun n r j i ↦
    (hδ (f n (Curve.standard F i))).exists.choose r j)
    (CartierDieudonneModule.frobenius_eq_frobenius D D')

private theorem subst₂_addLaw {I τ : Type*} (a b : I → MvPowerSeries τ A) :
    subst₂ (fun i ↦ (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) A)) a b = a + b := by
  funext i
  have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) A) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × I) A) :
        MvPowerSeries (Fin 2 × I) A) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  simp only [subst₂]
  rw [e, subst_coe]
  simp only [Fin.isValue, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

variable (A m) in
/-- The additive law `F(X, Y) = X + Y` with index set `Fin m` over `A` (a helper law). -/
def addLawFin : InfiniteDimFormalGroup A (Fin m) where
  law i := X (0, i) + X (1, i)
  modEqDegree_law _ _ _ := rfl
  hasSubst_law := by
    classical
    refine ⟨fun s ↦ ?_, fun d ↦ (d.support.finite_toSet.image Prod.snd).subset fun i hi ↦ ?_⟩
    · rw [map_add, constantCoeff_X, constantCoeff_X, add_zero]
      exact IsNilpotent.zero
    · by_contra hn
      apply hi
      rw [map_add, coeff_X, coeff_X, if_neg, if_neg, add_zero]
      · exact fun hd ↦ hn ⟨(1, i), by simp [hd], rfl⟩
      · exact fun hd ↦ hn ⟨(0, i), by simp [hd], rfl⟩
  assoc := by simp only [subst₂_addLaw, add_assoc]

instance : (addLawFin A m).IsComm :=
  ⟨by rw [addLawFin, subst₂_addLaw]; funext i; exact add_comm _ _⟩

/-- Convergence in `Mor(I, J)`: eventual agreement of each coefficient, uniformly in `j`. -/
private theorem Mor.tendsto_nhds_iff' {I J ι : Type*} {l : Filter ι} (u : ι → Mor A I J)
    (γ : Mor A I J) :
    Filter.Tendsto u l (nhds γ) ↔
      ∀ n : I →₀ ℕ, ∀ᶠ x in l, ∀ j, coeff n ((u x).toFun j) = coeff n (γ.toFun j) := by
  let : TopologicalSpace (J → A) := ⊥
  have : DiscreteTopology (J → A) := ⟨rfl⟩
  change Filter.Tendsto _ _ (@nhds _ (⨅ n : I →₀ ℕ, TopologicalSpace.induced
    (fun α : Mor A I J ↦ fun j ↦ coeff n (α.toFun j)) ⊥) γ) ↔ _
  rw [nhds_iInf, Filter.tendsto_iInf]
  refine forall_congr' fun n ↦ ?_
  rw [nhds_induced, nhds_discrete, Filter.tendsto_comap_iff, Filter.tendsto_pure]
  simp only [Function.comp_def, funext_iff]

private theorem toFun_add_addLawFin (γ δ : (addLawFin A m).Curve) :
    Mor.toFun (γ + δ) = Mor.toFun γ + Mor.toFun δ :=
  subst₂_addLaw (Mor.toFun γ) (Mor.toFun δ)

private theorem toFun_standard_reparam (i j : Fin m) (φ : MvPowerSeries Unit A)
    (hφ : φ.constantCoeff = 0) :
    Mor.toFun ((Curve.standard (addLawFin A m) i).reparam φ hφ) j = if j = i then φ else 0 := by
  have ha : HasSubst fun _ : Unit ↦ φ := hasSubst_of_constantCoeff_zero fun _ ↦ hφ
  change (if j = i then X () else 0 : MvPowerSeries Unit A).subst (fun _ : Unit ↦ φ) = _
  split_ifs
  · exact subst_X ha ()
  · rw [← coe_substAlgHom ha, map_zero]

/-- The `F`-sum `Σ^F_{(r, j) ∈ l} V_r⟨a_{r,j}⟩δ_j` in `𝒞(F; A)`, folded as in `IsVBasis`. -/
private abbrev vSum (a : ℕ+ → Fin m → A) (l : List (ℕ+ × Fin m)) : (addLawFin A m).Curve :=
  l.foldr (fun p σ ↦ (Curve.standard (addLawFin A m) p.2).reparam
    (C (a p.1 p.2) * X () ^ (p.1 : ℕ))
    (by simp only [map_mul, map_pow, constantCoeff_X, zero_pow p.1.ne_zero, mul_zero]) + σ) 0

private theorem toFun_vSum (a : ℕ+ → Fin m → A) (s : Finset (ℕ+ × Fin m)) (j : Fin m) :
    Mor.toFun (vSum a s.toList) j =
      ∑ p ∈ s, if j = p.2 then C (a p.1 p.2) * X () ^ (p.1 : ℕ) else 0 := by
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => rfl
  | cons p l ih =>
    refine (congrFun (toFun_add_addLawFin _ (vSum a l)) j).trans ?_
    rw [Pi.add_apply, ih, toFun_standard_reparam, List.map_cons, List.sum_cons]

private theorem coeff_toFun_vSum (a : ℕ+ → Fin m → A) (s : Finset (ℕ+ × Fin m)) (r : ℕ+)
    (j : Fin m) (hs : (r, j) ∈ s) :
    coeff (Finsupp.single () (r : ℕ)) (Mor.toFun (vSum a s.toList) j) = a r j := by
  classical
  rw [toFun_vSum, map_sum, Finset.sum_eq_single (r, j)]
  · rw [if_pos rfl, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · rintro ⟨k, u⟩ _ hk
    split_ifs with hu
    · subst hu
      rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
      intro h
      have hrk : (r : ℕ) = k := by simpa using congrArg (fun d : Unit →₀ ℕ ↦ d ()) h
      exact hk (Prod.ext (PNat.coe_inj.1 hrk).symm rfl)
    · exact map_zero _
  · exact fun h ↦ absurd hs h

private theorem coeff_zero_toFun_vSum (a : ℕ+ → Fin m → A) (s : Finset (ℕ+ × Fin m))
    (j : Fin m) : coeff 0 (Mor.toFun (vSum a s.toList) j) = 0 := by
  rw [toFun_vSum, coeff_zero_eq_constantCoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  split_ifs
  · simp only [map_mul, map_pow, constantCoeff_X, zero_pow p.1.ne_zero, mul_zero]
  · exact map_zero _

/-- For the additive law, the partial sums `Σ^F V_r⟨a_{r,j}⟩δ_j` converge to `γ` exactly when
`a_{r,j}` is the coefficient of `tʳ` in `γ_j`. -/
private theorem tendsto_vSum_iff (a : ℕ+ → Fin m → A) (γ : (addLawFin A m).Curve) :
    Filter.Tendsto (fun s : Finset (ℕ+ × Fin m) ↦ vSum a s.toList) Filter.atTop (nhds γ) ↔
      ∀ r j, a r j = coeff (Finsupp.single () (r : ℕ)) (Mor.toFun γ j) := by
  classical
  have hmem (r : ℕ+) : ∀ᶠ s in (Filter.atTop : Filter (Finset (ℕ+ × Fin m))),
      ∀ j, (r, j) ∈ s :=
    Filter.eventually_atTop.2 ⟨Finset.univ.image fun j ↦ (r, j), fun s hs j ↦
      hs (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  refine (Mor.tendsto_nhds_iff' (A := A) _ γ).trans ⟨fun h r j ↦ ?_, fun h d ↦ ?_⟩
  · obtain ⟨s, hs, hr⟩ := ((h (Finsupp.single () (r : ℕ))).and (hmem r)).exists
    rw [← coeff_toFun_vSum a s r j (hr j), ← hs j]
  · obtain ⟨k, rfl⟩ : ∃ k, d = Finsupp.single () k := ⟨d (), Finsupp.unique_single d⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine Filter.Eventually.of_forall fun s j ↦ ?_
      rw [Finsupp.single_zero, coeff_zero_toFun_vSum, coeff_zero_eq_constantCoeff_apply,
        Mor.constantCoeff_eq_zero γ j]
    · refine (hmem ⟨k, hk⟩).mono fun s hs j ↦ ?_
      exact (coeff_toFun_vSum a s ⟨k, hk⟩ j (hs j)).trans (h ⟨k, hk⟩ j)

/-- The standard curves `δ_j(t)` are a V-basis of `𝒞(F; A)` for the additive law. -/
theorem isVBasis_standard_addLawFin :
    (addLawFin A m).IsVBasis (Curve.standard (addLawFin A m)) := by
  intro γ
  refine ⟨fun r j ↦ coeff (Finsupp.single () (r : ℕ)) (Mor.toFun γ j), ?_, ?_⟩
  · have := (tendsto_vSum_iff (fun r j ↦ coeff (Finsupp.single () (r : ℕ)) (Mor.toFun γ j)) γ).2
      fun _ _ ↦ rfl
    exact this
  · intro a ha
    funext r j
    exact (tendsto_vSum_iff a γ).1 ha r j

/-- For the additive law, `c(n, r, j, i)` is the coefficient of `tʳ` in `(f_nδ_i)_j`. -/
private theorem structureCoeff_addLawFin (D : (addLawFin A m).CartierDieudonneModule)
    (hδ : (addLawFin A m).IsVBasis (Curve.standard (addLawFin A m))) (n r : ℕ+) (j i : Fin m) :
    (addLawFin A m).structureCoeff D hδ n r j i =
      coeff (Finsupp.single () (r : ℕ))
        (Mor.toFun (D.frobenius n (Curve.standard (addLawFin A m) i)) j) :=
  congrFun (congrFun ((hδ _).unique (hδ _).exists.choose_spec
    ((tendsto_vSum_iff _ _).2 fun _ _ ↦ rfl)) r) j

/-- For the additive law, `c(1, r, j, i) = δ_{r,1}δ_{j,i}` (`f_1 = id`): the convention
`C(1, r)_{j,i} = δ_{r,1}δ_{j,i}` of `Lc`. -/
theorem structureCoeff_addLawFin_one (D : (addLawFin A m).CartierDieudonneModule)
    (hδ : (addLawFin A m).IsVBasis (Curve.standard (addLawFin A m))) (r : ℕ+) (j i : Fin m) :
    (addLawFin A m).structureCoeff D hδ 1 r j i = if r = 1 ∧ j = i then 1 else 0 := by
  rw [structureCoeff_addLawFin, D.frobenius_one_apply]
  change coeff _ (if j = i then X () else 0 : MvPowerSeries Unit A) = _
  by_cases hj : j = i
  · rw [if_pos hj, coeff_X]
    by_cases hr : r = 1
    · simp [hr, hj]
    · rw [if_neg, if_neg (fun h ↦ hr h.1)]
      intro h
      have h1 : (r : ℕ) = 1 := by simpa using congrArg (fun d : Unit →₀ ℕ ↦ d ()) h
      exact hr (PNat.coe_eq_one_iff.1 h1)
  · rw [if_neg hj, if_neg (fun h ↦ hj h.2), map_zero]

private theorem foldr_add {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N : ℕ) (c : M) :
    (List.range N).foldr (fun k σ ↦ g k + σ) c = ∑ k ∈ Finset.range N, g k + c := by
  induction N generalizing c with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ih,
      Finset.sum_range_succ, add_assoc]

/-- Degenerate case: for the additive law, `c(n, r, j, i) = 0` for `n ≥ 2`, since
`f_nδ_i(tⁿ) = (Σ_{k < n} ζᵏ) t` has no term in `t^{nq}`. -/
theorem structureCoeff_addLawFin_of_two_le (D : (addLawFin A m).CartierDieudonneModule)
    (hδ : (addLawFin A m).IsVBasis (Curve.standard (addLawFin A m))) {n : ℕ+}
    (hn : 2 ≤ (n : ℕ)) (r : ℕ+) (j i : Fin m) :
    (addLawFin A m).structureCoeff D hδ n r j i = 0 := by
  classical
  rw [structureCoeff_addLawFin]
  apply algebraMap_cyclotomic_injective n
  rw [algebraMap_coeff_frobenius, map_zero]
  have hlaw : (fun i ↦ map (algebraMap A (AdjoinRoot (Polynomial.cyclotomic (n : ℕ) A)))
      ((addLawFin A m).law i)) = fun i ↦ (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) _) :=
    funext fun i ↦ by simp [addLawFin]
  rw [hlaw]
  simp only [subst₂_addLaw]
  rw [foldr_add, ← Finset.sum_range_succ, Nat.sub_add_cancel n.pos, Finset.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [coeff_rescale, coeff_map]
  change _ * algebraMap A _ (coeff _ (if j = i then X () else 0 : MvPowerSeries Unit A)) = 0
  split_ifs
  · rw [coeff_X, if_neg, map_zero, mul_zero]
    intro h
    have h1 : (n : ℕ) * r = 1 := by simpa using congrArg (fun d : Unit →₀ ℕ ↦ d ()) h
    have := Nat.eq_one_of_mul_eq_one_right h1
    omega
  · rw [map_zero, map_zero, mul_zero]

/-- Degenerate case of `η_F`: for the additive law, `Lc → A` sends `C(n, r)_{j,i}` to `0` for
`n ≥ 2`, so the image of `η_F` is the image of `ℤ`. -/
theorem structureCoeffHom_addLawFin_structureConst (D : (addLawFin A m).CartierDieudonneModule)
    (hδ : (addLawFin A m).IsVBasis (Curve.standard (addLawFin A m))) {n : ℕ+}
    (hn : 2 ≤ (n : ℕ)) (r : ℕ+) (j i : Fin m) :
    (addLawFin A m).structureCoeffHom D hδ (UniversalCurveRing.structureConst n r j i) = 0 := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at hn
  rw [UniversalCurveRing.structureConst, dif_neg hn1, structureCoeffHom,
    MvPolynomial.eval₂Hom_X']
  exact structureCoeff_addLawFin_of_two_le D hδ hn r j i

/-- `η_F` is constructible for the additive law, for every `m`: `Lc → A` kills `𝔞`. A generator
with `l = 1` is `0` (`f_1 = id`). For `l ≥ 2`, `C(nl, t)_{j,i}` and `Y_{n,l,t,j,i}` lie in the
ideal of the indeterminates (every term of `f_nf_lδ_i` carries a factor `C(k, ·)`, `k ≥ 2`), which
`Lc → A` kills (`structureCoeffHom_addLawFin_structureConst`). -/
theorem structureCoeffHom_addLawFin_of_mem_ideal (D : (addLawFin A m).CartierDieudonneModule)
    (hδ : (addLawFin A m).IsVBasis (Curve.standard (addLawFin A m))) :
    ∀ a ∈ UniversalCurveRing.ideal m, (addLawFin A m).structureCoeffHom D hδ a = 0 := by
  have hX : ∀ v, MvPolynomial.X v ∈ RingHom.ker ((addLawFin A m).structureCoeffHom D hδ) := by
    rintro ⟨⟨n, hn⟩, r, j, i⟩
    have hn2 : 2 ≤ (n : ℕ) := by
      have : (n : ℕ) ≠ 1 := fun h ↦ hn (PNat.coe_eq_one_iff.1 h)
      have := n.pos
      omega
    rw [RingHom.mem_ker, structureCoeffHom, MvPolynomial.eval₂Hom_X']
    exact structureCoeff_addLawFin_of_two_le D hδ hn2 r j i
  intro a ha
  unfold UniversalCurveRing.ideal at ha
  refine RingHom.mem_ker.1 ((Ideal.span_le.2 ?_) ha)
  rintro _ ⟨⟨n, l, t, j, i⟩, rfl⟩
  rw [SetLike.mem_coe]
  dsimp only
  by_cases hl : l = 1
  · subst hl
    unfold UniversalCurveRing.frobeniusComp
    rw [CurveExpression.frobenius_one UniversalCurveRing.structureConst_one,
      CurveExpression.frobenius_basis, mul_one, sub_self]
    exact Ideal.zero_mem _
  · have hnl : n * l ≠ 1 := fun h ↦ by
      have h' := congrArg PNat.val h
      rw [PNat.mul_coe, PNat.one_coe] at h'
      exact hl (PNat.coe_eq_one_iff.1 (Nat.eq_one_of_mul_eq_one_left h'))
    refine Ideal.sub_mem _ ?_ (UniversalCurveRing.frobeniusComp_mem hX n hl t j i)
    rw [UniversalCurveRing.structureConst, dif_neg hnl]
    exact hX _

/-- (27.5.34): `η_F(C(n, r)_{j,i}) = c(n, r)_{j,i}` for `n ≠ 1`. -/
theorem universalCartierHom_structureConst (F : InfiniteDimFormalGroup A (Fin m)) [F.IsComm]
    (D : F.CartierDieudonneModule) (hδ : F.IsVBasis (Curve.standard F))
    (h : ∀ a ∈ UniversalCurveRing.ideal m, F.structureCoeffHom D hδ a = 0) {n : ℕ+} (hn : n ≠ 1)
    (r : ℕ+) (j i : Fin m) :
    F.universalCartierHom D hδ h (Ideal.Quotient.mk _ (UniversalCurveRing.structureConst n r j i)) =
      F.structureCoeff D hδ n r j i := by
  rw [universalCartierHom, Ideal.Quotient.lift_mk, structureCoeffHom,
    UniversalCurveRing.structureConst, dif_neg hn, MvPolynomial.eval₂Hom_X']

/-- (27.5.34): `η_F(Y_{n,l,s,j,i}) = c(nl, s)_{j,i}` (for `nl ≠ 1`). -/
theorem universalCartierHom_frobeniusComp (F : InfiniteDimFormalGroup A (Fin m)) [F.IsComm]
    (D : F.CartierDieudonneModule) (hδ : F.IsVBasis (Curve.standard F))
    (h : ∀ a ∈ UniversalCurveRing.ideal m, F.structureCoeffHom D hδ a = 0) {n l : ℕ+}
    (hnl : n * l ≠ 1) (s : ℕ+) (j i : Fin m) :
    F.universalCartierHom D hδ h
        (Ideal.Quotient.mk _ (UniversalCurveRing.frobeniusComp n l s j i)) =
      F.structureCoeff D hδ (n * l) s j i := by
  rw [← UniversalCartierRing.mk_structureConst_mul, universalCartierHom_structureConst F D hδ h hnl]

end InfiniteDimFormalGroup

