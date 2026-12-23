import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.ChamberSupport
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Expansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationTransport
import Canon.Other.Proofs.Lemmas.QuantumGroup.ThetaSeries

/-!
# A criterion for theta series

The coefficient at `z^r`, `r = m + B n`, of a transported series does not change under factors of
zero pairing with `r`. So any point with the signs of `r` on the degrees below `n` computes it, in
particular `x = K r + p` with `p` positive and `K` large, and also `M x + q` for large `M`: an
interior point of a closed chamber containing `x`. So a series with the support of a chamber at
each such point is a theta series.

## Main results

* `Canon.QuantumSeed.transported_leftFactor_apply_eq`;
* `Canon.QuantumSeed.isThetaSeries_of_chamberSupports`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset
open scoped LaurentPolynomial

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

/-- The terms of a product of series with constant term one that involve lower degrees only. -/
private lemma seriesMul_sub_congr_lt {f f' g g' : (ex →₀ ℕ) → RatFunc ℚ} {k : ex →₀ ℕ}
    (hk : k ≠ 0) (hf : f 0 = 1) (hf' : f' 0 = 1) (hg : g 0 = 1) (hg' : g' 0 = 1)
    (hff : ∀ l < k, f l = f' l) (hgg : ∀ l < k, g l = g' l) :
    seriesMul B Λ f g k - (f k + g k) = seriesMul B Λ f' g' k - (f' k + g' k) := by
  classical
  have h : mulMiddle B Λ f g k = mulMiddle B Λ f' g' k := Finset.sum_congr rfl fun p hp => by
    simp only [mem_filter, mem_antidiagonal] at hp
    rw [hff _ (hp.1 ▸ lt_add_of_pos_right _ (pos_iff_ne_zero.2 hp.2.2)),
      hgg _ (hp.1 ▸ lt_add_of_pos_left _ (pos_iff_ne_zero.2 hp.2.1))]
  rw [seriesMul_apply B Λ _ _ hk, seriesMul_apply B Λ _ _ hk, h, hf, hf', hg, hg']
  ring

/-- A factorisation valid below a degree is the factorisation at the point there. -/
theorem eq_factors_of_le {x : ι → ℤ} {n : ex →₀ ℕ} {g a b c : (ex →₀ ℕ) → RatFunc ℚ}
    (hg : g 0 = 1) (ha : a 0 = 1) (hb : b 0 = 1) (hc : c 0 = 1)
    (ha' : ∀ k ≤ n, k ≠ 0 → a k ≠ 0 → seriesPairing B Λ k x < 0)
    (hb' : ∀ k ≤ n, k ≠ 0 → b k ≠ 0 → seriesPairing B Λ k x = 0)
    (hc' : ∀ k ≤ n, k ≠ 0 → c k ≠ 0 → 0 < seriesPairing B Λ k x)
    (heq : ∀ k ≤ n, g k = seriesMul B Λ (seriesMul B Λ a b) c k) :
    ∀ k ≤ n, a k = leftFactor B Λ x g k ∧ b k = middleFactor B Λ x g k ∧
      c k = rightFactor B Λ x g k := by
  have hf := isFactorizationAt_factors B Λ x hg
  intro k
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    intro hkn
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨ha.trans hf.left_zero.symm, hb.trans hf.middle_zero.symm,
        hc.trans hf.right_zero.symm⟩
    have h12 : ∀ l < k, seriesMul B Λ a b l =
        seriesMul B Λ (leftFactor B Λ x g) (middleFactor B Λ x g) l := fun l hl =>
      seriesMul_congr_le B Λ
        (fun i hi => (ih i (hi.trans_lt hl) (hi.trans (hl.le.trans hkn))).1)
        (fun i hi => (ih i (hi.trans_lt hl) (hi.trans (hl.le.trans hkn))).2.1)
    have e1 := seriesMul_sub_congr_lt B Λ hk (f := seriesMul B Λ a b) (g := c)
      (f' := seriesMul B Λ (leftFactor B Λ x g) (middleFactor B Λ x g))
      (g' := rightFactor B Λ x g) (by simp [seriesMul_zero_apply, ha, hb])
      (by simp [seriesMul_zero_apply, hf.left_zero, hf.middle_zero]) hc hf.right_zero h12
      fun l hl => (ih l hl (hl.le.trans hkn)).2.2
    have e2 := seriesMul_sub_congr_lt B Λ hk ha hf.left_zero hb hf.middle_zero
      (fun l hl => (ih l hl (hl.le.trans hkn)).1) fun l hl => (ih l hl (hl.le.trans hkn)).2.1
    rw [← heq k hkn, ← congrFun hf.eq_mul k] at e1
    have hsum : a k + b k + c k =
        leftFactor B Λ x g k + middleFactor B Λ x g k + rightFactor B Λ x g k := by
      linear_combination -e1 - e2
    have l1 := hf.left_neg k hk
    have m1 := hf.middle_eq k hk
    have r1 := hf.right_pos k hk
    have A := ha' k hkn hk
    have M := hb' k hkn hk
    have C := hc' k hkn hk
    rcases lt_trichotomy (seriesPairing B Λ k x) 0 with h0 | h0 | h0
    · have b0 : b k = 0 := by_contra fun h => by have := M h; omega
      have c0 : c k = 0 := by_contra fun h => by have := C h; omega
      have m0 : middleFactor B Λ x g k = 0 := by_contra fun h => by have := m1 h; omega
      have r0 : rightFactor B Λ x g k = 0 := by_contra fun h => by have := r1 h; omega
      simp only [b0, c0, m0, r0, add_zero] at hsum
      exact ⟨hsum, b0.trans m0.symm, c0.trans r0.symm⟩
    · have a0 : a k = 0 := by_contra fun h => by have := A h; omega
      have c0 : c k = 0 := by_contra fun h => by have := C h; omega
      have l0 : leftFactor B Λ x g k = 0 := by_contra fun h => by have := l1 h; omega
      have r0 : rightFactor B Λ x g k = 0 := by_contra fun h => by have := r1 h; omega
      simp only [a0, c0, l0, r0, add_zero, zero_add] at hsum
      exact ⟨a0.trans l0.symm, hsum, c0.trans r0.symm⟩
    · have a0 : a k = 0 := by_contra fun h => by have := A h; omega
      have b0 : b k = 0 := by_contra fun h => by have := M h; omega
      have l0 : leftFactor B Λ x g k = 0 := by_contra fun h => by have := l1 h; omega
      have m0 : middleFactor B Λ x g k = 0 := by_contra fun h => by have := m1 h; omega
      simp only [a0, b0, l0, m0, zero_add] at hsum
      exact ⟨a0.trans l0.symm, b0.trans m0.symm, hsum⟩

variable (m : ι → ℤ)

/-- At `z^(m + B n)` a series of zero pairing with that exponent commutes with everything. -/
private lemma seriesMul_twist_swap (hΛ : ∀ i j, Λ i j = -Λ j i) {n : ex →₀ ℕ}
    {f h : (ex →₀ ℕ) → RatFunc ℚ}
    (hf : ∀ k ≤ n, f k ≠ 0 → seriesPairing B Λ k (m + seriesExponent B n) = 0) :
    seriesMul B Λ (seriesTwist B Λ m f) h n = seriesMul B Λ h f n := by
  classical
  unfold seriesMul
  refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_)
    (fun p _ => rfl) (fun p _ => rfl) fun p hp => ?_
  · simpa [add_comm] using hp
  · simpa [add_comm] using hp
  rw [mem_antidiagonal] at hp
  simp only [Prod.fst_swap, Prod.snd_swap, seriesTwist]
  rcases eq_or_ne (f p.1) 0 with h0 | h0
  · simp [h0]
  have hz := hf p.1 (hp ▸ le_self_add) h0
  rw [← hp, seriesExponent_add, seriesPairing_add_right, seriesPairing_add_right,
    seriesPairing_self B Λ hΛ] at hz
  have hs := seriesPairing_exponent_comm B Λ hΛ p.1 p.2
  have he : seriesPairing B Λ p.2 (seriesExponent B p.1) + -2 * seriesPairing B Λ p.1 m =
      seriesPairing B Λ p.1 (seriesExponent B p.2) := by
    linear_combination hs - 2 * hz
  rw [← he, coe_qUnit_zpow_add]
  ring

/-- The coefficient at `z^r`, `r = m + B n`, of a transported series is computed at every point
with the strict signs of `r` below `n`. -/
theorem transported_leftFactor_apply_eq (hΛ : ∀ i j, Λ i j = -Λ j i) {x : ι → ℤ} {n : ex →₀ ℕ}
    {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : g 0 = 1) (P : (ex →₀ ℕ) → RatFunc ℚ)
    (hneg : ∀ k ≤ n, seriesPairing B Λ k (m + seriesExponent B n) < 0 →
      seriesPairing B Λ k x < 0)
    (hpos : ∀ k ≤ n, 0 < seriesPairing B Λ k (m + seriesExponent B n) →
      0 < seriesPairing B Λ k x) :
    transported B Λ m (leftFactor B Λ x g) P n =
      transported B Λ m (leftFactor B Λ (m + seriesExponent B n) g) P n := by
  set r := m + seriesExponent B n
  have hf := isFactorizationAt_factors B Λ r hg
  set a := leftFactor B Λ r g
  set b := middleFactor B Λ r g
  set c := rightFactor B Λ r g
  have hf₁ := isFactorizationAt_factors B Λ x hf.middle_zero
  set a₁ := leftFactor B Λ x b
  set b₁ := middleFactor B Λ x b
  set c₁ := rightFactor B Λ x b
  let Q : AddSubmonoid (ex →₀ ℕ) :=
    { carrier := {k | seriesPairing B Λ k r = 0}
      zero_mem' := seriesPairing_zero B Λ r
      add_mem' := fun {i j} (hi : _ = 0) (hj : _ = 0) =>
        show _ = 0 by rw [seriesPairing_add, hi, hj, add_zero] }
  have hbQ : IsSupportedIn Q b := fun k hk => by_contra fun h =>
    hk (hf.middle_eq k (fun h0 => hk (h0 ▸ Q.zero_mem)) h)
  have hsupp := hbQ.leftFactor (B := B) (Λ := Λ) x
  have haa : ∀ k ≤ n, k ≠ 0 → seriesMul B Λ a a₁ k ≠ 0 → seriesPairing B Λ k x < 0 :=
    fun k hk h0 h => by_contra fun hs => h (seriesMul_apply_eq_zero B Λ
      (fun i j hi hj => by rw [seriesPairing_add]; omega)
      (fun i hi hi0 hne => hneg i (hi.trans hk) (hf.left_neg i hi0 hne))
      (fun i _ hi0 hne => hf₁.left_neg i hi0 hne) h0 hs)
  have hcc : ∀ k ≤ n, k ≠ 0 → seriesMul B Λ c₁ c k ≠ 0 → 0 < seriesPairing B Λ k x :=
    fun k hk h0 h => by_contra fun hs => h (seriesMul_apply_eq_zero B Λ
      (fun i j hi hj => by rw [seriesPairing_add]; omega)
      (fun i _ hi0 hne => hf₁.right_pos i hi0 hne)
      (fun i hi hi0 hne => hpos i (hi.trans hk) (hf.right_pos i hi0 hne)) h0 hs)
  have hprod : g = seriesMul B Λ (seriesMul B Λ (seriesMul B Λ a a₁) b₁) (seriesMul B Λ c₁ c) := by
    rw [hf.eq_mul, hf₁.eq_mul]
    simp only [seriesMul_assoc]
  have hzero : seriesMul B Λ a a₁ 0 = 1 := by
    simp [seriesMul_zero_apply, hf.left_zero, hf₁.left_zero]
  have hleft := fun k hk => (eq_factors_of_le B Λ hg hzero hf₁.middle_zero
    (by simp [seriesMul_zero_apply, hf.right_zero, hf₁.right_zero]) haa
    (fun k _ h0 h => hf₁.middle_eq k h0 h) hcc (fun k _ => congrFun hprod k) k hk).1
  rw [← transported_congr_le B Λ m hzero (isFactorizationAt_factors B Λ x hg).left_zero hleft
    (fun _ _ => rfl) n le_rfl]
  set u := transported B Λ m a P
  obtain ⟨t, -, htt, -⟩ := exists_seriesMul_eq_one B Λ (f := seriesTwist B Λ m a₁)
    (by rw [seriesTwist_zero, hf₁.left_zero])
  obtain ⟨a₁', -, ha₁, ha₁'⟩ := exists_seriesMul_eq_one B Λ hf₁.left_zero
  set u' := seriesMul B Λ t (seriesMul B Λ u a₁)
  have hu' : u' = transported B Λ m (seriesMul B Λ a a₁) P := by
    refine eq_transported B Λ m hzero ?_
    rw [seriesTwist_mul, seriesMul_assoc, ← seriesMul_assoc B Λ _ t, htt, one_seriesMul,
      ← seriesMul_assoc, transported_spec B Λ m hf.left_zero, seriesMul_assoc]
  have hu : u = seriesMul B Λ (seriesTwist B Λ m a₁) (seriesMul B Λ u' a₁') := by
    rw [← seriesMul_assoc, ← seriesMul_assoc B Λ _ t, htt, one_seriesMul, seriesMul_assoc, ha₁,
      seriesMul_one]
  rw [← hu', hu, seriesMul_twist_swap B Λ m hΛ fun k hk h => ?_, seriesMul_assoc, ha₁',
    seriesMul_one]
  rcases eq_or_ne k 0 with rfl | h0
  · simp
  · exact hsupp.mem h

omit [Fintype ι] in
/-- Below a degree there are finitely many. -/
private lemma exists_bound (f : (ex →₀ ℕ) → ℤ) (n : ex →₀ ℕ) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ k ≤ n, |f k| < M := by
  classical
  refine ⟨∑ k ∈ (antidiagonal n).image Prod.fst, |f k| + 1,
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one, fun k hk => ?_⟩
  obtain ⟨l, hl⟩ := exists_add_of_le hk
  refine Int.lt_add_one_iff.2 (Finset.single_le_sum (f := fun k => |f k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_image.2 ⟨(k, l), mem_antidiagonal.2 hl.symm, rfl⟩))

/-- A large multiple decides the sign. -/
private lemma mul_add_neg_of_neg {a b c K M : ℤ} (ha : a < 0) (hb : 0 ≤ b) (hbK : b < K)
    (hc : |c| < M) : M * (K * a + b) + c < 0 := by
  have h1 : K * a ≤ -K := by nlinarith
  have h2 : M * (K * a + b) ≤ -M := by nlinarith [abs_nonneg c]
  linarith [(abs_lt.1 hc).2]

/-- A large multiple decides the sign. -/
private lemma mul_add_pos_of_pos {a b c K M : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hbK : b < K)
    (hc : |c| < M) : 0 < M * (K * a + b) + c := by
  have h1 : K ≤ K * a := by nlinarith
  have h2 : M ≤ M * (K * a + b) := by nlinarith [abs_nonneg c]
  linarith [(abs_lt.1 hc).1]

section Chamber

variable {B Λ m}

/-- If at every point `M x + q`, `x = K (m + B n) + p`, a series has the support of a chamber seen
from `x`, its coefficient at `z^(m + B n)` vanishes. -/
theorem transported_apply_eq_zero_of_chamberSupports (hΛ : ∀ i j, Λ i j = -Λ j i)
    {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : g 0 = 1) (P : (ex →₀ ℕ) → RatFunc ℚ) {n : ex →₀ ℕ}
    (hn : n ≠ 0) {K : ℤ} {p q : ι → ℤ}
    (hp : ∀ j, 0 < seriesPairing B Λ (Finsupp.single j 1) p) (hK : seriesPairing B Λ n p < K)
    (h : ∀ M : ℤ, 0 ≤ M → ∃ n₀,
      IsChamberSupport B Λ m (K • (m + seriesExponent B n) + p) n₀
        (transported B Λ m
          (leftFactor B Λ (M • (K • (m + seriesExponent B n) + p) + q) g) P)) :
    transported B Λ m (leftFactor B Λ (m + seriesExponent B n) g) P n = 0 := by
  have hp0 : ∀ k, 0 ≤ seriesPairing B Λ k p := seriesPairing_nonneg B Λ fun j => (hp j).le
  have hp1 : ∀ k : ex →₀ ℕ, k ≠ 0 → 0 < seriesPairing B Λ k p := fun k hk => by
    obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra! h
      exact hk (Finsupp.ext h)
    obtain ⟨l, rfl⟩ := exists_add_of_le (a := Finsupp.single j 1) (b := k)
      (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))
    rw [seriesPairing_add]
    linarith [hp j, hp0 l]
  obtain ⟨M, hM0, hM⟩ := exists_bound (fun k => seriesPairing B Λ k q) n
  obtain ⟨n₀, h⟩ := h M hM0
  have hle : ∀ k ≤ n, seriesPairing B Λ k p < K := fun k hk => by
    obtain ⟨l, rfl⟩ := exists_add_of_le hk
    rw [seriesPairing_add] at hK
    linarith [hp0 l]
  rw [← transported_leftFactor_apply_eq B Λ m hΛ hg P
    (x := M • (K • (m + seriesExponent B n) + p) + q) (fun k hk hneg => ?_) fun k hk hpos => ?_]
  · exact h.apply_eq_zero hΛ hp0 hp1 hK hn
  · rw [seriesPairing_smul_add, seriesPairing_smul_add]
    exact mul_add_neg_of_neg hneg (hp0 k) (hle k hk) (hM k hk)
  · rw [seriesPairing_smul_add, seriesPairing_smul_add]
    exact mul_add_pos_of_pos hpos (hp0 k) (hle k hk) (hM k hk)

end Chamber

/-- A series with constant term one which at every degree `n` has supports of chambers at the
points `M x + q`, `x = K (m + B n) + p`, is the theta series of `m`. -/
theorem isThetaSeries_of_chamberSupports (hΛ : ∀ i j, Λ i j = -Λ j i)
    {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : IsScatteringSeries B Λ g)
    {P : (ex →₀ ℕ) → RatFunc ℚ} (hP : P 0 = 1)
    (h : ∀ n, n ≠ 0 → ∃ (K : ℤ) (p q : ι → ℤ),
      (∀ j, 0 < seriesPairing B Λ (Finsupp.single j 1) p) ∧ seriesPairing B Λ n p < K ∧
      ∀ M : ℤ, 0 ≤ M → ∃ n₀, IsChamberSupport B Λ m (K • (m + seriesExponent B n) + p) n₀
        (transported B Λ m
          (leftFactor B Λ (M • (K • (m + seriesExponent B n) + p) + q) g) P)) :
    IsThetaSeries B Λ m P := by
  refine (isThetaSeries_iff B Λ m hΛ hg P).2 fun n => ?_
  rw [thetaStep]
  suffices hun : transported B Λ m (leftFactor B Λ (m + seriesExponent B n) g) P n = seriesOne n by
    rw [hun]; ring
  rcases eq_or_ne n 0 with rfl | hn
  · have ha := (isFactorizationAt_factors B Λ (m + seriesExponent B 0) hg.1).left_zero
    have := congrFun (transported_spec B Λ m ha P) 0
    simp only [seriesMul_zero_apply, seriesTwist_zero, ha, one_mul, mul_one, hP] at this
    simpa [seriesOne] using this
  · obtain ⟨K, p, q, hp, hK, hsupp⟩ := h n hn
    rw [transported_apply_eq_zero_of_chamberSupports hΛ hg.1 P hn hp hK hsupp]
    simp [seriesOne, hn]

section Seed

variable {κ : Type*} [DecidableEq κ] [Fintype κ] {ex' : Finset κ} {k : Type*} [CommRing k]
  {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]

/-- A pointed expansion with supports of chambers at every degree is a theta function. -/
theorem IsPointedExpansion.isThetaFunction_of_chamberSupports {S : QuantumSeed v F ex'}
    {m : κ → ℤ} {P : (ex' →₀ ℕ) → ℤ[T;T⁻¹]} {f : F} (hf : S.IsPointedExpansion m P f)
    {g : (ex' →₀ ℕ) → RatFunc ℚ} (hg : IsScatteringSeries S.B S.Λ g)
    (h : ∀ n, n ≠ 0 → ∃ (K : ℤ) (p q : κ → ℤ),
      (∀ j, 0 < seriesPairing S.B S.Λ (Finsupp.single j 1) p) ∧
      seriesPairing S.B S.Λ n p < K ∧
      ∀ M : ℤ, 0 ≤ M → ∃ n₀, IsChamberSupport S.B S.Λ m
        (K • (m + seriesExponent S.B n) + p) n₀
        (transported S.B S.Λ m
          (leftFactor S.B S.Λ (M • (K • (m + seriesExponent S.B n) + p) + q) g) (ratSeries P))) :
    S.IsThetaFunction m f :=
  hf.isThetaFunction (isThetaSeries_of_chamberSupports S.B S.Λ m S.Λ_skew hg
    (by simp [ratSeries, hf.1]) h)

end Seed

end Canon.QuantumSeed
