import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Criterion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationDegree

/-!
# Invariance of the scattering series under mutation

Let `S'` be the mutation of `S` at `i`. In each layer one of the two series `a`, `c` with
`g = a * E = E * c` is fixed by the rule of the scattering series, and the flip of degrees carries
this rule to that of the mutated seed. Hence the flip carries `c` and `a` to the corresponding
series `a'` and `c'` of the mutated seed.

## Main statements

* `Canon.QuantumSeed.eq_of_seriesLog_middleFactor_eq`;
* `Canon.QuantumSeed.IsMutationAt.transportSeries_eq_of_rules`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ}

lemma seriesPow_congr_le {f f' : (ex →₀ ℕ) → RatFunc ℚ} (k : ℕ) :
    ∀ n, (∀ p ≤ n, f p = f' p) → seriesPow B Λ f k n = seriesPow B Λ f' k n := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    exact fun n h => seriesMul_congr_le B Λ
      (fun p hp => ih p fun q hq => h q (hq.trans hp)) h

/-- The rule at `n` only sees the coefficient at `n` and those componentwise below. -/
lemma seriesLog_middleFactor_sub_congr (hΛ : ∀ i j, Λ i j = -Λ j i) {n : ex →₀ ℕ} (hn : n ≠ 0)
    {f f' : (ex →₀ ℕ) → RatFunc ℚ} (hf' : f' 0 = 1) (h : ∀ p < n, f p = f' p) :
    f n - seriesLog B Λ (middleFactor B Λ (seriesExponent B n) f) n =
      f' n - seriesLog B Λ (middleFactor B Λ (seriesExponent B n) f') n := by
  classical
  set x := seriesExponent B n
  set g : (ex →₀ ℕ) → RatFunc ℚ := fun p => if p ≤ n then f' p else f p
  have hg : g 0 = 1 := (if_pos zero_le).trans hf'
  have hF := isFactorizationAt_factors B Λ x hf'
  have hmid := fun p hp => (eq_factors_of_le B Λ (g := g) hg hF.left_zero hF.middle_zero
    hF.right_zero (fun k _ => hF.left_neg k) (fun k _ => hF.middle_eq k)
    (fun k _ => hF.right_pos k) (fun k hk => (if_pos hk).trans (congrFun hF.eq_mul k)) p hp).2.1
  have hlog : seriesLog B Λ (middleFactor B Λ x f') n =
      seriesLog B Λ (middleFactor B Λ x g) n := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact seriesPow_congr_le k n fun p hp => by rw [Pi.sub_apply, Pi.sub_apply, hmid p hp]
  have hstep := scatteringStep_congr B Λ hΛ f g n fun p hp => by
    by_cases hpn : p ≤ n
    · simp only [g, if_pos hpn]
      exact h p (lt_of_le_of_ne hpn fun e => by subst e; omega)
    · simp only [g, if_neg hpn]
  simp only [scatteringStep, if_neg hn] at hstep
  rw [hlog, show f' n = g n from (if_pos le_rfl).symm]
  linear_combination hstep

/-- In a layer of positive degree two series with the same rule are equal, once they are equal in
the layers of smaller degree. -/
theorem eq_of_seriesLog_middleFactor_eq (hΛ : ∀ i j, Λ i j = -Λ j i)
    {deg : (ex →₀ ℕ) →+ ℕ} {d : ℕ} (hd : d ≠ 0) {P : (ex →₀ ℕ) → Prop}
    (hP : ∀ n p, p ≤ n → deg n = d → deg p = d → P n → P p)
    {f f' : (ex →₀ ℕ) → RatFunc ℚ} (hf' : f' 0 = 1)
    (hlow : ∀ p, deg p < d → f p = f' p)
    (hrule : ∀ n, deg n = d → P n →
      seriesLog B Λ (middleFactor B Λ (seriesExponent B n) f) n =
        seriesLog B Λ (middleFactor B Λ (seriesExponent B n) f') n) :
    ∀ n, deg n = d → P n → f n = f' n := by
  intro n
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    intro hn hPn
    have hn0 : n ≠ 0 := by rintro rfl; exact hd (hn.symm.trans (map_zero deg))
    have e := seriesLog_middleFactor_sub_congr (B := B) hΛ hn0 hf' fun p hp => by
      obtain ⟨q, hq⟩ := exists_add_of_le hp.le
      have hdeg : deg p ≤ d := by rw [← hn, hq, map_add]; omega
      rcases hdeg.lt_or_eq with h | h
      · exact hlow p h
      · exact ih p hp h (hP n p hp.le hn h hPn)
    linear_combination e + hrule n hn hPn

/-- An additive involution read in the other direction. -/
theorem IsDegreeInvolution.symm {B' : Matrix ι ex ℤ} {Λ' : Matrix ι ι ℤ}
    {Q : AddSubmonoid (ex →₀ ℕ)} {ψ : (ex →₀ ℕ) → (ex →₀ ℕ)}
    (h : IsDegreeInvolution B Λ B' Λ' Q ψ) : IsDegreeInvolution B' Λ' B Λ Q ψ where
  mem := h.mem
  involutive := h.involutive
  map_add := h.map_add
  map_pairing p hp q hq := by
    have e := h.map_pairing _ (h.mem p hp) _ (h.mem q hq)
    rw [h.involutive p hp, h.involutive q hq] at e
    exact e.symm

/-- The rule of `f` gives that of its transport. -/
theorem IsDegreeInvolution.seriesLog_middleFactor_transport {B' : Matrix ι ex ℤ}
    {Λ' : Matrix ι ι ℤ} {Q : AddSubmonoid (ex →₀ ℕ)} {ψ : (ex →₀ ℕ) → (ex →₀ ℕ)}
    (h : IsDegreeInvolution B Λ B' Λ' Q ψ) (hΛ : ∀ i j, Λ i j = -Λ j i)
    (hΛ' : ∀ i j, Λ' i j = -Λ' j i) {deg : (ex →₀ ℕ) →+ ℕ}
    (hdeg : ∀ p ∈ Q, deg (ψ p) = deg p) {n : ex →₀ ℕ} (hd : deg n ≠ 0)
    {f : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsSupportedIn Q f) (hf0 : f 0 = 1) :
    seriesLog B' Λ' (middleFactor B' Λ' (seriesExponent B' n) (transportSeries Q ψ f)) n =
      transportSeries Q ψ
        (fun p => seriesLog B Λ (middleFactor B Λ (seriesExponent B p) f) p) n := by
  by_cases hn : n ∈ Q
  · rw [transportSeries_apply _ hn]
    have e := h.seriesLog_middleFactor hΛ hΛ' hdeg (h.mem n hn) (by rwa [hdeg n hn]) hf hf0
    rwa [h.involutive n hn] at e
  · rw [isSupportedIn_transportSeries _ n hn]
    exact ((isSupportedIn_transportSeries f).middleFactor _).seriesLog n hn

section Seed

variable [DecidableEq ι] {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F]
  [Algebra k F] {S S' : QuantumSeed v F ex} {i : ex}

lemma seriesExponent_apply_congr (S : QuantumSeed v F ex) {p q : ex →₀ ℕ}
    (h : ∀ j, j ≠ i → p j = q j) :
    seriesExponent S.B p i = seriesExponent S.B q i := by
  simp only [seriesExponent, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp
  · rw [h j hj]

omit [Fintype ι] [DecidableEq ι] in
lemma eq_off_axis_of_le {p q : ex →₀ ℕ} (h : p ≤ q)
    (hd : offAxisDegree i p = offAxisDegree i q) : ∀ j, j ≠ i → p j = q j := by
  classical
  intro j hj
  rw [offAxisDegree_apply, offAxisDegree_apply] at hd
  exact (Finset.sum_eq_sum_iff_of_le fun l _ => h l).1 hd j
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- The rule of a series of `S` off the axis where `(B n) i ≤ 0` moves to that of its transport
where `(B' n) i ≥ 0`. -/
theorem IsMutationAt.rule_transportSeries (h : IsMutationAt i S S') {f : (ex →₀ ℕ) → RatFunc ℚ}
    (hf : IsSupportedIn (boundedDegrees i (S.B i)) f) (hf0 : f 0 = 1)
    (hrule : ∀ n, offAxisDegree i n ≠ 0 → seriesExponent S.B n i ≤ 0 →
      seriesLog S.B S.Λ (middleFactor S.B S.Λ (seriesExponent S.B n) f) n =
        incomingLog S.B S.Λ n)
    {n : ex →₀ ℕ} (hn : n ∈ boundedDegrees i (S.B i)) (hd : offAxisDegree i n ≠ 0)
    (hs : 0 ≤ seriesExponent S'.B n i) :
    seriesLog S'.B S'.Λ (middleFactor S'.B S'.Λ (seriesExponent S'.B n)
        (transportSeries (boundedDegrees i (S.B i)) (flipDegree i (axisBound (S.B i))) f)) n =
      incomingLog S'.B S'.Λ n := by
  have H := h.isDegreeInvolution
  rw [H.seriesLog_middleFactor_transport S.Λ_skew S'.Λ_skew
    (deg := offAxisDegree i) (fun p _ => offAxisDegree_flipDegree i _ p) hd hf hf0,
    transportSeries_apply _ hn]
  have hd' : offAxisDegree i (flipDegree i (axisBound (S.B i)) n) ≠ 0 := by
    rwa [offAxisDegree_flipDegree]
  have hs' : seriesExponent S.B (flipDegree i (axisBound (S.B i)) n) i ≤ 0 := by
    have e := congrFun (h.seriesExponent_flipDegree (H.mem n hn)) i
    rw [H.involutive n hn, exchangeMap_apply_self] at e
    omega
  rw [hrule _ hd' hs']
  have e := h.incomingLog_flipDegree (H.mem n hn) hd' hs'
  rwa [H.involutive n hn, eq_comm] at e

/-- If `a`, `c` and `a'`, `c'` obey the rules of the scattering series of a seed and of its
mutation at `i`, and the moved series obey the same relation with the wall `E'` as `a'` and `c'`,
then the flip of degrees carries `c` to `a'` and `a` to `c'`. -/
theorem IsMutationAt.transportSeries_eq_of_rules (h : IsMutationAt i S S')
    {a c a' c' E' : (ex →₀ ℕ) → RatFunc ℚ}
    (ha : IsSupportedIn (boundedDegrees i (S'.B i)) a)
    (hc : IsSupportedIn (boundedDegrees i (S.B i)) c)
    (ha'Q : IsSupportedIn (boundedDegrees i (S.B i)) a')
    (hc'Q : IsSupportedIn (boundedDegrees i (S'.B i)) c')
    (ha0 : a 0 = 1) (hc0 : c 0 = 1) (ha'0 : a' 0 = 1) (hc'0 : c' 0 = 1)
    (hra : ∀ n, offAxisDegree i n ≠ 0 → 0 ≤ seriesExponent S.B n i →
      seriesLog S.B S.Λ (middleFactor S.B S.Λ (seriesExponent S.B n) a) n =
        incomingLog S.B S.Λ n)
    (hrc : ∀ n, offAxisDegree i n ≠ 0 → seriesExponent S.B n i ≤ 0 →
      seriesLog S.B S.Λ (middleFactor S.B S.Λ (seriesExponent S.B n) c) n =
        incomingLog S.B S.Λ n)
    (hra' : ∀ n, offAxisDegree i n ≠ 0 → 0 ≤ seriesExponent S'.B n i →
      seriesLog S'.B S'.Λ (middleFactor S'.B S'.Λ (seriesExponent S'.B n) a') n =
        incomingLog S'.B S'.Λ n)
    (hrc' : ∀ n, offAxisDegree i n ≠ 0 → seriesExponent S'.B n i ≤ 0 →
      seriesLog S'.B S'.Λ (middleFactor S'.B S'.Λ (seriesExponent S'.B n) c') n =
        incomingLog S'.B S'.Λ n)
    (hE : ∀ p, E' p ≠ 0 → p = Finsupp.single i (p i)) (hE0 : E' 0 = 1)
    (hT : seriesMul S'.B S'.Λ
        (transportSeries (boundedDegrees i (S.B i)) (flipDegree i (axisBound (S.B i))) c) E' =
      seriesMul S'.B S'.Λ E'
        (transportSeries (boundedDegrees i (S'.B i)) (flipDegree i (axisBound (S'.B i))) a))
    (hE' : seriesMul S'.B S'.Λ a' E' = seriesMul S'.B S'.Λ E' c') :
    transportSeries (boundedDegrees i (S.B i)) (flipDegree i (axisBound (S.B i))) c = a' ∧
      transportSeries (boundedDegrees i (S'.B i)) (flipDegree i (axisBound (S'.B i))) a = c' := by
  classical
  set T := transportSeries (boundedDegrees i (S.B i)) (flipDegree i (axisBound (S.B i))) c
    with hTdef
  set U := transportSeries (boundedDegrees i (S'.B i)) (flipDegree i (axisBound (S'.B i))) a
    with hUdef
  have H := h.isDegreeInvolution
  have H' := h.symm.isDegreeInvolution.symm
  have hT0 : T 0 = 1 := (H.transportSeries_zero c).trans hc0
  have hU0 : U 0 = 1 := (H'.transportSeries_zero a).trans ha0
  suffices key : ∀ d n, offAxisDegree i n = d → T n = a' n ∧ U n = c' n from
    ⟨funext fun n => (key _ n rfl).1, funext fun n => (key _ n rfl).2⟩
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro n hn
    obtain hn' : n = Finsupp.single i (n i) := (offAxisDegree_eq_zero i).1 hn
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨hT0.trans ha'0.symm, hU0.trans hc'0.symm⟩
    have hout : ∀ W : QuantumSeed v F ex, n ∉ boundedDegrees i (W.B i) := fun W hm => by
      rw [mem_boundedDegrees, hn', axisBound_single, B_self, Finsupp.single_eq_same] at hm
      exact hn0 (hn'.trans (by rw [show n i = 0 by simpa using hm, Finsupp.single_zero]))
    exact ⟨(isSupportedIn_transportSeries c n (hout S)).trans (ha'Q n (hout S)).symm,
      (isSupportedIn_transportSeries a n (hout S')).trans (hc'Q n (hout S')).symm⟩
  have hP : ∀ n p, p ≤ n → offAxisDegree i n = d → offAxisDegree i p = d →
      seriesExponent S'.B p i = seriesExponent S'.B n i := fun n p hle hn hp =>
    seriesExponent_apply_congr S' (eq_off_axis_of_le hle (hp.trans hn.symm))
  have hA : ∀ n, offAxisDegree i n = d → 0 ≤ seriesExponent S'.B n i → T n = a' n := by
    refine eq_of_seriesLog_middleFactor_eq (B := S'.B) S'.Λ_skew hd.ne'
      (fun n p hle hn hp hs => by rwa [hP n p hle hn hp]) ha'0
      (fun p hp => (ih _ hp p rfl).1) fun n hn hs => ?_
    by_cases hnQ : n ∈ boundedDegrees i (S.B i)
    · rw [h.rule_transportSeries hc hc0 hrc hnQ (by omega) hs, hra' n (by omega) hs]
    · rw [((isSupportedIn_transportSeries c).middleFactor _).seriesLog n hnQ,
        (ha'Q.middleFactor _).seriesLog n hnQ]
  have hC : ∀ n, offAxisDegree i n = d → seriesExponent S'.B n i ≤ 0 → U n = c' n := by
    refine eq_of_seriesLog_middleFactor_eq (B := S'.B) S'.Λ_skew hd.ne'
      (fun n p hle hn hp hs => by rwa [hP n p hle hn hp]) hc'0
      (fun p hp => (ih _ hp p rfl).2) fun n hn hs => ?_
    by_cases hnQ : n ∈ boundedDegrees i (S'.B i)
    · rw [hrc' n (by omega) hs, H'.seriesLog_middleFactor_transport S.Λ_skew S'.Λ_skew
        (deg := offAxisDegree i) (fun p _ => offAxisDegree_flipDegree i _ p) (by omega) ha ha0,
        transportSeries_apply _ hnQ]
      have e := congrFun (h.symm.seriesExponent_flipDegree hnQ) i
      rw [exchangeMap_apply_self] at e
      rw [hra _ (by rw [offAxisDegree_flipDegree]; omega) (by omega),
        h.symm.incomingLog_flipDegree hnQ (by omega) hs]
    · rw [((isSupportedIn_transportSeries a).middleFactor _).seriesLog n hnQ,
        (hc'Q.middleFactor _).seriesLog n hnQ]
  intro n hn
  set n₀ := n.erase i with hn₀
  have hn₀i : n₀ i = 0 := Finsupp.erase_same
  have hsplit : n₀ + Finsupp.single i (n i) = n := Finsupp.erase_add_single i n
  have hmem : ∀ t, offAxisDegree i (n₀ + Finsupp.single i t) = d ∧
      seriesExponent S'.B (n₀ + Finsupp.single i t) i = seriesExponent S'.B n i := fun t => by
    refine ⟨?_, seriesExponent_apply_congr S' fun j hj => ?_⟩
    · have h0 : ∀ u, offAxisDegree i (Finsupp.single i u) = 0 := fun u =>
        (offAxisDegree_eq_zero i).2 (by simp)
      rw [← hn]
      conv_rhs => rw [← hsplit]
      rw [map_add, map_add, h0, h0]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_zero, hn₀, Finsupp.erase_ne hj]
  set σ := seriesPairing S'.B S'.Λ (Finsupp.single i 1) (seriesExponent S'.B n₀)
  have hunit : ∀ u : RatFunc ℚ,
      PowerSeries.rescale u (axisSeries i E') ≠ 0 := fun u h0 => one_ne_zero (α := RatFunc ℚ) <| by
    have e := congrArg (PowerSeries.coeff 0) h0
    simp [coeff_axisSeries, hE0] at e
  have eT := congrArg (axisLayer i n₀) hT
  have eE := congrArg (axisLayer i n₀) hE'
  rw [axisLayer_mul_axis _ _ i S'.Λ_skew hn₀i hE, axisLayer_axis_mul _ _ i S'.Λ_skew hn₀i hE]
    at eT eE
  rcases le_total 0 (seriesExponent S'.B n i) with hs | hs
  · refine ⟨hA n hn hs, ?_⟩
    have hlayer : axisLayer i n₀ T = axisLayer i n₀ a' := PowerSeries.ext fun t => by
      rw [coeff_axisLayer, coeff_axisLayer]
      exact hA _ (hmem t).1 ((hmem t).2.symm ▸ hs)
    rw [hlayer, eE] at eT
    have := congrArg (PowerSeries.coeff (n i)) (mul_right_cancel₀ (hunit _) eT)
    rw [coeff_axisLayer, coeff_axisLayer, hsplit] at this
    exact this.symm
  · refine ⟨?_, hC n hn hs⟩
    have hlayer : axisLayer i n₀ U = axisLayer i n₀ c' := PowerSeries.ext fun t => by
      rw [coeff_axisLayer, coeff_axisLayer]
      exact hC _ (hmem t).1 ((hmem t).2.symm ▸ hs)
    rw [hlayer, ← eE] at eT
    have := congrArg (PowerSeries.coeff (n i)) (mul_right_cancel₀ (hunit _) eT)
    rwa [coeff_axisLayer, coeff_axisLayer, hsplit] at this

end Seed

end Canon.QuantumSeed
