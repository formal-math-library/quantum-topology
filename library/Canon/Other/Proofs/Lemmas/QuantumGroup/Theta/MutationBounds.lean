import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationAxis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationTransport

/-!
# The two factors of the scattering series beside a wall

Write the scattering series `g` as `a * E` and as `E * c`, where `E` is its restriction to the axis
of `k`. At `B n` the middle factor of `g` is that of `a` or that of `c` according to the sign of
the entry at `k`, so both obey the rule of the scattering series off the axis, and it follows by
induction on the degree off the axis that their degrees along it are bounded.

## Main statements

* `Canon.QuantumSeed.IsScatteringSeries.seriesLog_middleFactor_right`,
  `Canon.QuantumSeed.IsScatteringSeries.seriesLog_middleFactor_left`;
* `Canon.QuantumSeed.IsScatteringSeries.isSupportedIn_boundedDegrees`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset PowerSeries

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ}

/-- A term of a product comes from terms of the factors. -/
lemma exists_of_seriesMul_ne_zero {f g : (ex →₀ ℕ) → RatFunc ℚ} {p : ex →₀ ℕ}
    (h : seriesMul B Λ f g p ≠ 0) : ∃ q r, q + r = p ∧ f q ≠ 0 ∧ g r ≠ 0 := by
  classical
  obtain ⟨⟨q, r⟩, hqr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨q, r, mem_antidiagonal.1 hqr, fun e => hne (by simp [e]), fun e => hne (by simp [e])⟩

/-- Conjugation by a series of pairing zero keeps a series of non-zero pairing of one sign. -/
lemma seriesPairing_conj {x : ι → ℤ} {P : ℤ → Prop} {w w' f : (ex →₀ ℕ) → RatFunc ℚ}
    (hw : ∀ p, w p ≠ 0 → seriesPairing B Λ p x = 0)
    (hw' : ∀ p, w' p ≠ 0 → seriesPairing B Λ p x = 0) (hww : seriesMul B Λ w' w = seriesOne)
    (hf0 : f 0 = 1) (hf : ∀ p, p ≠ 0 → f p ≠ 0 → P (seriesPairing B Λ p x)) {p : ex →₀ ℕ}
    (hp0 : p ≠ 0) (hp : seriesMul B Λ (seriesMul B Λ w' f) w p ≠ 0) :
    P (seriesPairing B Λ p x) := by
  classical
  have e : seriesMul B Λ (seriesMul B Λ w' f) w =
      seriesMul B Λ (seriesMul B Λ w' (f - seriesOne)) w + seriesOne := by
    conv_lhs => rw [← sub_add_cancel f seriesOne, seriesMul_add, seriesMul_one, add_seriesMul,
      hww]
  rw [e, Pi.add_apply, seriesOne, if_neg hp0, add_zero] at hp
  obtain ⟨q, r, hqr, hq, hr⟩ := exists_of_seriesMul_ne_zero hp
  obtain ⟨q', s, hqs, hq', hs⟩ := exists_of_seriesMul_ne_zero hq
  have hs0 : s ≠ 0 := fun h => hs (by simp [h, hf0, seriesOne])
  rw [← hqr, ← hqs, seriesPairing_add, seriesPairing_add, hw' _ hq', hw _ hr, zero_add, add_zero]
  exact hf s hs0 fun h => hs (by simp [h, hs0, seriesOne])

variable {x : ι → ℤ} {u w : (ex →₀ ℕ) → RatFunc ℚ}

/-- A factor of positive pairing on the right keeps the middle factor. -/
lemma middleFactor_mul_right_pos (hu : u 0 = 1) (hw0 : w 0 = 1)
    (hw : ∀ p, p ≠ 0 → w p ≠ 0 → 0 < seriesPairing B Λ p x) :
    middleFactor B Λ x (seriesMul B Λ u w) = middleFactor B Λ x u := by
  have hf := isFactorizationAt_factors B Λ x hu
  have H : IsFactorizationAt B Λ x (seriesMul B Λ u w) (leftFactor B Λ x u)
      (middleFactor B Λ x u) (seriesMul B Λ (rightFactor B Λ x u) w) :=
    ⟨hf.left_zero, hf.middle_zero, by rw [seriesMul_zero_apply, hf.right_zero, hw0, one_mul],
      hf.left_neg, hf.middle_eq, fun p hp h => by
        by_contra hn
        exact h (seriesMul_apply_eq_zero B Λ (s := fun p => 0 < seriesPairing B Λ p x)
          (fun a b ha hb => by simp only [seriesPairing_add]; omega)
          (fun q _ => hf.right_pos q) (fun q _ => hw q) hp hn),
      by rw [← seriesMul_assoc, ← hf.eq_mul]⟩
  exact (H.eq_factors B Λ).2.1.symm

/-- A factor of pairing zero on the right multiplies the middle factor. -/
lemma middleFactor_mul_right_zero (hu : u 0 = 1) (hw0 : w 0 = 1)
    (hw : ∀ p, w p ≠ 0 → seriesPairing B Λ p x = 0) {w' : (ex →₀ ℕ) → RatFunc ℚ} (hw'0 : w' 0 = 1)
    (hw' : ∀ p, w' p ≠ 0 → seriesPairing B Λ p x = 0) (h1 : seriesMul B Λ w w' = seriesOne)
    (h2 : seriesMul B Λ w' w = seriesOne) :
    middleFactor B Λ x (seriesMul B Λ u w) = seriesMul B Λ (middleFactor B Λ x u) w := by
  have hf := isFactorizationAt_factors B Λ x hu
  have H : IsFactorizationAt B Λ x (seriesMul B Λ u w) (leftFactor B Λ x u)
      (seriesMul B Λ (middleFactor B Λ x u) w)
      (seriesMul B Λ (seriesMul B Λ w' (rightFactor B Λ x u)) w) :=
    ⟨hf.left_zero, by rw [seriesMul_zero_apply, hf.middle_zero, hw0, one_mul],
      by simp [seriesMul_zero_apply, hf.right_zero, hw0, hw'0], hf.left_neg,
      fun p _ h => by
        obtain ⟨q, r, rfl, hq, hr⟩ := exists_of_seriesMul_ne_zero h
        rw [seriesPairing_add, hw r hr]
        rcases eq_or_ne q 0 with rfl | hq0
        · simp
        · rw [hf.middle_eq q hq0 hq, zero_add],
      fun p => seriesPairing_conj (P := fun z => 0 < z) hw hw' h2 hf.right_zero hf.right_pos,
      by
        conv_lhs => rw [hf.eq_mul]
        simp only [seriesMul_assoc]
        rw [← seriesMul_assoc B Λ w w', h1, one_seriesMul]⟩
  exact (H.eq_factors B Λ).2.1.symm

/-- A factor of negative pairing on the left keeps the middle factor. -/
lemma middleFactor_mul_left_neg (hu : u 0 = 1) (hw0 : w 0 = 1)
    (hw : ∀ p, p ≠ 0 → w p ≠ 0 → seriesPairing B Λ p x < 0) :
    middleFactor B Λ x (seriesMul B Λ w u) = middleFactor B Λ x u := by
  have hf := isFactorizationAt_factors B Λ x hu
  have H : IsFactorizationAt B Λ x (seriesMul B Λ w u) (seriesMul B Λ w (leftFactor B Λ x u))
      (middleFactor B Λ x u) (rightFactor B Λ x u) :=
    ⟨by rw [seriesMul_zero_apply, hf.left_zero, hw0, one_mul], hf.middle_zero, hf.right_zero,
      fun p hp h => by
        by_contra hn
        exact h (seriesMul_apply_eq_zero B Λ (s := fun p => seriesPairing B Λ p x < 0)
          (fun a b ha hb => by simp only [seriesPairing_add]; omega)
          (fun q _ => hw q) (fun q _ => hf.left_neg q) hp hn),
      hf.middle_eq, hf.right_pos,
      by rw [seriesMul_assoc, seriesMul_assoc, ← seriesMul_assoc B Λ (leftFactor B Λ x u),
        ← hf.eq_mul]⟩
  exact (H.eq_factors B Λ).2.1.symm

/-- A factor of pairing zero on the left multiplies the middle factor. -/
lemma middleFactor_mul_left_zero (hu : u 0 = 1) (hw0 : w 0 = 1)
    (hw : ∀ p, w p ≠ 0 → seriesPairing B Λ p x = 0) {w' : (ex →₀ ℕ) → RatFunc ℚ} (hw'0 : w' 0 = 1)
    (hw' : ∀ p, w' p ≠ 0 → seriesPairing B Λ p x = 0) (h1 : seriesMul B Λ w w' = seriesOne)
    (h2 : seriesMul B Λ w' w = seriesOne) :
    middleFactor B Λ x (seriesMul B Λ w u) = seriesMul B Λ w (middleFactor B Λ x u) := by
  have hf := isFactorizationAt_factors B Λ x hu
  have H : IsFactorizationAt B Λ x (seriesMul B Λ w u)
      (seriesMul B Λ (seriesMul B Λ w (leftFactor B Λ x u)) w')
      (seriesMul B Λ w (middleFactor B Λ x u)) (rightFactor B Λ x u) :=
    ⟨by simp [seriesMul_zero_apply, hf.left_zero, hw0, hw'0],
      by rw [seriesMul_zero_apply, hf.middle_zero, hw0, one_mul], hf.right_zero,
      fun p => seriesPairing_conj (P := fun z => z < 0) hw' hw h1 hf.left_zero hf.left_neg,
      fun p _ h => by
        obtain ⟨q, r, rfl, hq, hr⟩ := exists_of_seriesMul_ne_zero h
        rw [seriesPairing_add, hw q hq]
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · rw [hf.middle_eq r hr0 hr, zero_add],
      hf.right_pos,
      by
        conv_lhs => rw [hf.eq_mul]
        simp only [seriesMul_assoc]
        rw [← seriesMul_assoc B Λ w' w, h2, one_seriesMul]⟩
  exact (H.eq_factors B Λ).2.1.symm

variable {k : ex}

section Compatible

variable [DecidableEq ι]

lemma seriesPairing_axis (hcol : ∀ i, (Λ * B) i k = if i = k then compatCoeff B Λ k else 0)
    (x : ι → ℤ) : seriesPairing B Λ (Finsupp.single k 1) x = compatCoeff B Λ k * x k := by
  classical
  rw [seriesPairing, seriesExponent, Matrix.mulVec_mulVec, dotProduct, Finset.sum_eq_single (k : ι)]
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
    · rw [Finsupp.single_eq_same, Nat.cast_one, mul_one, hcol, if_pos rfl, mul_comm]
    · intro j _ hj; simp [hj]
    · simp
  · intro i _ hi
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k, hcol, if_neg hi]
    · ring
    · intro j _ hj; simp [hj]
    · simp
  · simp

/-- The principal entry at a compatible index vanishes. -/
lemma exchange_self_eq_zero (hΛ : ∀ i j, Λ i j = -Λ j i) (hd : 0 < compatCoeff B Λ k)
    (hcol : ∀ i, (Λ * B) i k = if i = k then compatCoeff B Λ k else 0) : B k k = 0 := by
  classical
  have h := seriesPairing_self B Λ hΛ (Finsupp.single k 1)
  rw [seriesPairing_axis hcol, seriesExponent, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)] at h
  simpa [hd.ne'] using h

end Compatible

omit [Fintype ι] in
/-- The two bounds differ by the entry at `k` of the exponent. -/
lemma axisBound_sub_axisBound (n : ex →₀ ℕ) :
    (axisBound (fun j => B k j) n : ℤ) - axisBound (fun j => -B k j) n =
      seriesExponent B n k := by
  simp only [axisBound_apply, seriesExponent, Matrix.mulVec, dotProduct, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [← sub_mul, Int.toNat_sub_toNat_neg]

lemma incomingLog_eq_zero {n : ex →₀ ℕ} (hk : n k ≠ 0) (h : offAxisDegree k n ≠ 0) :
    incomingLog B Λ n = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ => if_neg fun e => ?_
  rcases eq_or_ne j k with rfl | hj
  · exact h (by rw [e, offAxisDegree_single])
  · exact hk (by rw [e, Finsupp.single_eq_of_ne (Ne.symm hj)])

variable {g E a c : (ex →₀ ℕ) → RatFunc ℚ} {n : ex →₀ ℕ}

/-- The data used at a degree `n` where the axis pairs to zero with `B n`. -/
lemma axisPart_central (hg : g 0 = 1)
    (hs : seriesPairing B Λ (Finsupp.single k 1) (seriesExponent B n) = 0) :
    ∃ E', E' 0 = 1 ∧ seriesMul B Λ (axisPart k g) E' = seriesOne ∧
      seriesMul B Λ E' (axisPart k g) = seriesOne ∧
      IsCentralFor B Λ n (axisPart k g) ∧ IsCentralFor B Λ n E' := by
  have hE : IsSupportedIn (AddMonoidHom.mker (offAxisDegree k)) (axisPart k g) := fun p hp => by
    by_contra h
    exact hp (by rw [AddMonoidHom.mem_mker, eq_single_of_axisPart_ne_zero h,
      offAxisDegree_single k])
  have h0 : axisPart k g 0 = 1 := by rw [axisPart_zero, hg]
  obtain ⟨E', h1, h2, h3⟩ := exists_seriesMul_eq_one B Λ h0
  have key : ∀ p ∈ AddMonoidHom.mker (offAxisDegree k),
      seriesPairing B Λ p (seriesExponent B n) = 0 := fun p hp => by
    rw [AddMonoidHom.mem_mker] at hp
    rw [(offAxisDegree_eq_zero k).1 hp, seriesPairing_single, hs, mul_zero]
  exact ⟨E', h1, h2, h3, fun p hp => key p (hE.mem hp),
    fun p hp => key p ((hE.inverse h0 h3).mem hp)⟩

lemma seriesLog_axisPart_eq_zero (hn : offAxisDegree k n ≠ 0) :
    seriesLog B Λ (axisPart k g) n = 0 :=
  IsSupportedIn.seriesLog (Q := AddMonoidHom.mker (offAxisDegree k)) (fun p hp => by
    by_contra h
    exact hp (by rw [AddMonoidHom.mem_mker, eq_single_of_axisPart_ne_zero h,
      offAxisDegree_single k]))
    n (by rwa [AddMonoidHom.mem_mker])

/-- Off the axis the right quotient by the wall obeys the scattering rule where the entry at `k`
is non-negative. -/
theorem IsScatteringSeries.seriesLog_middleFactor_right (hg : IsScatteringSeries B Λ g)
    (hΛ : ∀ i j, Λ i j = -Λ j i) (ha0 : a 0 = 1) (ha : g = seriesMul B Λ a (axisPart k g))
    (hn : offAxisDegree k n ≠ 0)
    (hs : 0 ≤ seriesPairing B Λ (Finsupp.single k 1) (seriesExponent B n)) :
    seriesLog B Λ (middleFactor B Λ (seriesExponent B n) a) n = incomingLog B Λ n := by
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  obtain ⟨α, β, γ, hf, hl⟩ := hg.2 n hn0
  rw [(hf.eq_factors B Λ).2.1] at hl
  rw [← hl]
  have hE0 : axisPart k g 0 = 1 := by rw [axisPart_zero, hg.1]
  conv_rhs => rw [ha]
  rcases hs.lt_or_eq with hs | hs
  · rw [middleFactor_mul_right_pos ha0 hE0 fun p hp h => seriesPairing_axis_gt B Λ hs hp h]
  · obtain ⟨E', h1, h2, h3, hc, hc'⟩ := axisPart_central hg.1 hs.symm
    have hm : IsCentralFor B Λ n (middleFactor B Λ (seriesExponent B n) a) := fun p hp => by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · exact (isFactorizationAt_factors B Λ _ ha0).middle_eq p hp0 hp
    obtain ⟨m', -, -, hm'⟩ := exists_seriesMul_eq_one B Λ
      (f := middleFactor B Λ (seriesExponent B n) a) (seriesSector_zero _ _)
    rw [middleFactor_mul_right_zero ha0 hE0 hc h1 hc' h2 h3,
      seriesLog_seriesMul hΛ hn hm (seriesSector_zero _ _) hm' hc hE0 h3 h2,
      seriesLog_axisPart_eq_zero hn, add_zero]

/-- Off the axis the left quotient by the wall obeys the scattering rule where the entry at `k`
is non-positive. -/
theorem IsScatteringSeries.seriesLog_middleFactor_left (hg : IsScatteringSeries B Λ g)
    (hΛ : ∀ i j, Λ i j = -Λ j i) (hc0 : c 0 = 1) (hc : g = seriesMul B Λ (axisPart k g) c)
    (hn : offAxisDegree k n ≠ 0)
    (hs : seriesPairing B Λ (Finsupp.single k 1) (seriesExponent B n) ≤ 0) :
    seriesLog B Λ (middleFactor B Λ (seriesExponent B n) c) n = incomingLog B Λ n := by
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  obtain ⟨α, β, γ, hf, hl⟩ := hg.2 n hn0
  rw [(hf.eq_factors B Λ).2.1] at hl
  rw [← hl]
  have hE0 : axisPart k g 0 = 1 := by rw [axisPart_zero, hg.1]
  conv_rhs => rw [hc]
  rcases hs.lt_or_eq with hs | hs
  · rw [middleFactor_mul_left_neg hc0 hE0 fun p hp h => seriesPairing_axis_lt B Λ hs hp h]
  · obtain ⟨E', h1, h2, h3, hcE, hc'⟩ := axisPart_central hg.1 hs
    have hm : IsCentralFor B Λ n (middleFactor B Λ (seriesExponent B n) c) := fun p hp => by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · exact (isFactorizationAt_factors B Λ _ hc0).middle_eq p hp0 hp
    obtain ⟨m', -, hm2, hm'⟩ := exists_seriesMul_eq_one B Λ
      (f := middleFactor B Λ (seriesExponent B n) c) (seriesSector_zero _ _)
    rw [middleFactor_mul_left_zero hc0 hE0 hcE h1 hc' h2 h3,
      seriesLog_seriesMul hΛ hn hcE hE0 h3 hm (seriesSector_zero _ _) hm' hm2,
      seriesLog_axisPart_eq_zero hn, zero_add]

/-- A series obeying the rule vanishes at a degree outside the bound if it does so below. -/
lemma apply_eq_zero_of_rule (hΛ : ∀ i j, Λ i j = -Λ j i) {r : ex → ℤ} (hr : r k = 0)
    {n : ex →₀ ℕ} (hnk : n k = 0) (hl : offAxisDegree k n ≠ 0) {t : ℕ}
    (hlow : ∀ p, offAxisDegree k p < offAxisDegree k n → p ∉ boundedDegrees k r → u p = 0)
    (hin : ∀ s < t, axisBound r n < s → u (n + Finsupp.single k s) = 0)
    (ht : axisBound r n < t)
    (hrule : seriesLog B Λ (middleFactor B Λ (seriesExponent B (n + Finsupp.single k t)) u)
      (n + Finsupp.single k t) = 0) : u (n + Finsupp.single k t) = 0 := by
  classical
  set p := n + Finsupp.single k t with hp
  set l := offAxisDegree k n
  let Q : AddSubmonoid (ex →₀ ℕ) :=
    { carrier := {q | q ∈ boundedDegrees k r ∨
        (l ≤ offAxisDegree k q ∧ ∃ j, j ≠ k ∧ q j ≠ n j)}
      zero_mem' := Or.inl (boundedDegrees k r).zero_mem
      add_mem' := by
        intro q q' hq hq'
        by_cases hb : q ∈ boundedDegrees k r ∧ q' ∈ boundedDegrees k r
        · exact Or.inl ((boundedDegrees k r).add_mem hb.1 hb.2)
        · have hz : ∀ s ∈ boundedDegrees k r, offAxisDegree k s = 0 → s = 0 := fun s hs h0 => by
            have e := (offAxisDegree_eq_zero k).1 h0
            rw [mem_boundedDegrees, e, axisBound_single_eq_zero hr, Finsupp.single_eq_same] at hs
            rw [e, Nat.le_zero.1 hs, Finsupp.single_zero]
          wlog hqb : q ∉ boundedDegrees k r generalizing q q'
          · rw [add_comm]
            exact this hq' hq (fun h => hb h.symm) fun h => hb ⟨not_not.1 hqb, h⟩
          obtain ⟨h1, h2⟩ := hq.resolve_left hqb
          by_cases h0 : offAxisDegree k q' = 0
          · have : q' = 0 := hz q' (hq'.resolve_right fun h => by omega) h0
            exact Or.inr ⟨by rw [this, add_zero]; exact h1, by rwa [this, add_zero]⟩
          · refine Or.inr ⟨by rw [map_add]; omega, ?_⟩
            by_contra h
            push Not at h
            have e : offAxisDegree k (q + q') = l := by
              rw [offAxisDegree_apply]
              exact Finset.sum_congr rfl fun j hj => h j (Finset.ne_of_mem_erase hj)
            rw [map_add] at e
            omega }
  have hpt : p k = t := by simp [hp, hnk]
  have hpl : offAxisDegree k p = l := by simp [hp, offAxisDegree_single, l]
  have hpQ : p ∉ Q := by
    rintro (h | ⟨-, j, hj, hne⟩)
    · rw [mem_boundedDegrees, hpt, hp, map_add, axisBound_single_eq_zero hr] at h
      omega
    · exact hne (by simp [hp, hj])
  let u' : (ex →₀ ℕ) → RatFunc ℚ := fun q => if q ∈ Q then u q else 0
  have hu' : IsSupportedIn Q u' := fun q hq => if_neg hq
  have hp0 : p ≠ 0 := fun h => hpQ (h ▸ Q.zero_mem)
  have e := scatteringStep_congr B Λ hΛ u u' p fun q hq => by
    by_cases h : q ∈ Q
    · simp [u', h]
    simp only [u', h, if_false]
    have hb : q ∉ boundedDegrees k r := fun h' => h (Or.inl h')
    by_cases hlt : offAxisDegree k q < l
    · exact hlow q hlt hb
    have hq' : q = n + Finsupp.single k (q k) := by
      ext j
      rcases eq_or_ne j k with rfl | hj
      · simp [hnk]
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_zero]
        by_contra hne
        exact h (Or.inr ⟨by omega, j, hj, hne⟩)
    rw [hq', seriesDegree_add, hp, seriesDegree_add] at hq
    rw [mem_boundedDegrees, hq', map_add, axisBound_single_eq_zero hr] at hb
    simp only [Finsupp.add_apply, hnk, Finsupp.single_eq_same, zero_add, add_zero, not_le] at hb
    have hs : seriesDegree (Finsupp.single k (q k)) < seriesDegree (Finsupp.single k t) := by omega
    simp [seriesDegree, Finsupp.single_apply] at hs
    rw [hq']
    exact hin _ hs hb
  simp only [scatteringStep, if_neg hp0, hrule, sub_zero, hu' p hpQ,
    (hu'.middleFactor _).seriesLog p hpQ, sub_self, add_zero] at e
  linear_combination e

variable [DecidableEq ι]

/-- The two layers of a wall differ by the polynomial of the wall. -/
theorem axisLayer_eq_mul_wallPolynomial (hΛ : ∀ i j, Λ i j = -Λ j i)
    (hcol : ∀ i, (Λ * B) i k = if i = k then compatCoeff B Λ k else 0)
    (hE : ∀ p, E p ≠ 0 → p = Finsupp.single k (p k)) (hE0 : E 0 = 1)
    (hG : rescale (wallUnit B Λ k ^ 2) (axisSeries k E) =
      (1 + PowerSeries.C (wallUnit B Λ k) * X) * axisSeries k E)
    (h : seriesMul B Λ a E = seriesMul B Λ E c) {n : ex →₀ ℕ} (hn : n k = 0) :
    (∀ σ : ℕ, seriesExponent B n k = σ → axisLayer k n c = axisLayer k n a *
        (wallPolynomial (qUnit ^ compatCoeff B Λ k) σ : PowerSeries (RatFunc ℚ))) ∧
      ∀ σ : ℕ, seriesExponent B n k = -σ → axisLayer k n a = axisLayer k n c *
        (wallPolynomial (qUnit ^ compatCoeff B Λ k) σ : PowerSeries (RatFunc ℚ)) := by
  have hl := congrArg (axisLayer k n) h
  rw [axisLayer_mul_axis B Λ k hΛ hn hE, axisLayer_axis_mul B Λ k hΛ hn hE,
    seriesPairing_axis hcol] at hl
  have hne : ∀ r : RatFunc ℚ, rescale r (axisSeries k E) ≠ 0 := fun r h0 => by
    have := congrArg (coeff 0) h0
    simp [coeff_rescale, coeff_axisSeries, hE0] at this
  have hP := rescale_eq_wallPolynomial_mul (qUnit ^ compatCoeff B Λ k) hG
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · rw [hσ, ← mul_neg, zpow_mul, zpow_mul, hP σ, ← mul_assoc] at hl
    exact (mul_right_cancel₀ (hne _) hl).symm
  · rw [hσ, ← mul_neg, neg_neg, zpow_mul, zpow_mul, hP σ, ← mul_assoc] at hl
    exact mul_right_cancel₀ (hne _) hl

omit [Fintype ι] in
/-- The degree bound of a product with the polynomial of a wall. -/
lemma coeff_mul_wallPolynomial_eq_zero {A : PowerSeries (RatFunc ℚ)} {L : ℕ} (v : (RatFunc ℚ)ˣ)
    (σ : ℕ) (hA : ∀ t, L < t → coeff t A = 0) {t : ℕ} (ht : L + σ < t) :
    coeff t (A * (wallPolynomial v σ : PowerSeries (RatFunc ℚ))) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  by_cases h : L < p.1
  · rw [hA _ h, zero_mul]
  · rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_wallPolynomial_le v σ).trans_lt (by omega)), mul_zero]

/-- The quotients by the wall have no other term on the axis and are bounded along it: by the sum
of the `max (-B k j) 0 * n j` on the right, of the `max (B k j) 0 * n j` on the left. -/
theorem IsScatteringSeries.isSupportedIn_boundedDegrees (hg : IsScatteringSeries B Λ g)
    (hΛ : ∀ i j, Λ i j = -Λ j i) (hd : 0 < compatCoeff B Λ k)
    (hcol : ∀ i, (Λ * B) i k = if i = k then compatCoeff B Λ k else 0)
    (ha : g = seriesMul B Λ a (axisPart k g)) (hc : g = seriesMul B Λ (axisPart k g) c) :
    IsSupportedIn (boundedDegrees k fun j => -B k j) a ∧
      IsSupportedIn (boundedDegrees k fun j => B k j) c := by
  classical
  have hkk := exchange_self_eq_zero hΛ hd hcol
  have hE0 : axisPart k g 0 = 1 := by rw [axisPart_zero, hg.1]
  have ha0 : a 0 = 1 := by simpa [seriesMul_zero_apply, hE0, hg.1] using (congrFun ha 0).symm
  have hc0 : c 0 = 1 := by simpa [seriesMul_zero_apply, hE0, hg.1] using (congrFun hc 0).symm
  have hGne : axisSeries k g ≠ 0 := fun h => by
    simpa [coeff_axisSeries, hg.1] using congrArg (coeff 0) h
  have haxis : ∀ u, axisSeries k u * axisSeries k g = axisSeries k g →
      ∀ t : ℕ, 0 < t → u (Finsupp.single k t) = 0 := fun u hu t ht => by
    rw [← coeff_axisSeries k u, (mul_eq_right₀ hGne).1 hu, PowerSeries.coeff_one, if_neg ht.ne']
  have hla : axisSeries k a * axisSeries k g = axisSeries k g := by
    conv_rhs => rw [ha, axisSeries_mul B Λ k hΛ, axisSeries_axisPart]
  have hlc : axisSeries k c * axisSeries k g = axisSeries k g := by
    conv_rhs => rw [hc, axisSeries_mul B Λ k hΛ, axisSeries_axisPart, mul_comm]
  have hG : rescale (wallUnit B Λ k ^ 2) (axisSeries k (axisPart k g)) =
      (1 + PowerSeries.C (wallUnit B Λ k) * X) * axisSeries k (axisPart k g) := by
    rw [axisSeries_axisPart]; exact rescale_axisSeries B Λ k hΛ hd.ne' hg
  suffices key : ∀ l (n : ex →₀ ℕ), n k = 0 → offAxisDegree k n = l → ∀ t,
      (axisBound (fun j => -B k j) n < t → a (n + Finsupp.single k t) = 0) ∧
      (axisBound (fun j => B k j) n < t → c (n + Finsupp.single k t) = 0) by
    have split : ∀ p : ex →₀ ℕ, p = p.erase k + Finsupp.single k (p k) := fun p =>
      (Finsupp.erase_add_single k p).symm
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    all_goals
      rw [mem_boundedDegrees, split p, map_add, axisBound_single_eq_zero (by simp [hkk])] at hp
      rw [split p]
      have := key _ (p.erase k) (Finsupp.erase_same) rfl (p k)
    · exact this.1 (by simpa using hp)
    · exact this.2 (by simpa using hp)
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro n hnk hl
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · have e := (offAxisDegree_eq_zero k).1 hl
      rw [hnk, Finsupp.single_zero] at e
      subst e
      intro t
      simp only [map_zero, zero_add]
      exact ⟨haxis a hla t, haxis c hlc t⟩
    have hlow : ∀ (r : ex → ℤ) (u : (ex →₀ ℕ) → RatFunc ℚ), r k = 0 →
        (∀ q t, q k = 0 → offAxisDegree k q < l → axisBound r q < t →
          u (q + Finsupp.single k t) = 0) →
        ∀ p, offAxisDegree k p < offAxisDegree k n → p ∉ boundedDegrees k r → u p = 0 := by
      intro r u hr h p hp hpb
      rw [mem_boundedDegrees, ← Finsupp.erase_add_single k p, map_add,
        axisBound_single_eq_zero hr] at hpb
      rw [← Finsupp.erase_add_single k p, map_add, offAxisDegree_single k] at hp
      rw [← Finsupp.erase_add_single k p]
      exact h _ _ Finsupp.erase_same (by omega) (by simpa using hpb)
    have hz : ∀ t, 0 < t → incomingLog B Λ (n + Finsupp.single k t) = 0 := fun t ht =>
      incomingLog_eq_zero (k := k) (by
        rw [Finsupp.add_apply, hnk, Finsupp.single_eq_same]; omega)
        (by rw [map_add, offAxisDegree_single, hl]; omega)
    have hP := axisLayer_eq_mul_wallPolynomial hΛ hcol
      (fun p hp => eq_single_of_axisPart_ne_zero hp) hE0 hG (ha.symm.trans hc) hnk
    have hsum := axisBound_sub_axisBound (B := B) (k := k) n
    have hne : ∀ t, offAxisDegree k (n + Finsupp.single k t) ≠ 0 := fun t => by
      rw [map_add, offAxisDegree_single, hl]; omega
    have hsign : ∀ t, seriesPairing B Λ (Finsupp.single k 1)
        (seriesExponent B (n + Finsupp.single k t)) =
          compatCoeff B Λ k * seriesExponent B n k := fun t => by
      rw [seriesPairing_single_layer B Λ k hΛ, seriesPairing_axis hcol, Nat.cast_one, one_mul]
    intro t
    rcases le_or_gt 0 (seriesExponent B n k) with hs | hs
    · obtain ⟨σ, hσ⟩ := Int.eq_ofNat_of_zero_le hs
      have hA : ∀ t, axisBound (fun j => -B k j) n < t → a (n + Finsupp.single k t) = 0 := by
        intro t
        induction t using Nat.strong_induction_on with
        | _ t iht =>
          intro ht
          refine apply_eq_zero_of_rule (B := B) hΛ (by simp [hkk]) hnk (by omega)
            (hlow _ a (by simp [hkk]) fun q s hq hql hqs =>
              (ih _ hql q hq rfl s).1 hqs) iht ht ?_
          rw [hg.seriesLog_middleFactor_right hΛ ha0 ha (hne t)
            (by rw [hsign]; exact mul_nonneg hd.le hs), hz t (by omega)]
      refine ⟨hA t, fun ht => ?_⟩
      rw [← coeff_axisLayer k n c, hP.1 σ hσ]
      exact coeff_mul_wallPolynomial_eq_zero _ σ
        (fun s hs => by rw [coeff_axisLayer]; exact hA s hs) (by omega)
    · obtain ⟨σ, hσ⟩ := Int.exists_eq_neg_ofNat hs.le
      have hC : ∀ t, axisBound (fun j => B k j) n < t → c (n + Finsupp.single k t) = 0 := by
        intro t
        induction t using Nat.strong_induction_on with
        | _ t iht =>
          intro ht
          refine apply_eq_zero_of_rule (B := B) hΛ hkk hnk (by omega)
            (hlow _ c hkk fun q s hq hql hqs => (ih _ hql q hq rfl s).2 hqs) iht ht ?_
          rw [hg.seriesLog_middleFactor_left hΛ hc0 hc (hne t)
            (by rw [hsign]; exact mul_nonpos_of_nonneg_of_nonpos hd.le hs.le), hz t (by omega)]
      refine ⟨fun ht => ?_, hC t⟩
      rw [← coeff_axisLayer k n a, hP.2 σ hσ]
      exact coeff_mul_wallPolynomial_eq_zero _ σ
        (fun s hs => by rw [coeff_axisLayer]; exact hC s hs) (by omega)

end Canon.QuantumSeed
