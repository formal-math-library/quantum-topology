import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationTrace

/-!
# Series supported in an additive set of degrees

The series supported in an additive submonoid of the degrees are closed under products, inverses,
factorisation and logarithms. An involution of the submonoid which is additive and respects the
pairings of two pairs of matrices carries all of these from one pair to the other.

## Main statements

* `Canon.QuantumSeed.IsSupportedIn.middleFactor`, `Canon.QuantumSeed.IsSupportedIn.seriesLog`;
* `Canon.QuantumSeed.IsDegreeInvolution.seriesLog_middleFactor`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

/-- The series lives in the degrees of `Q`. -/
def IsSupportedIn (Q : AddSubmonoid (ex →₀ ℕ)) (f : (ex →₀ ℕ) → RatFunc ℚ) : Prop :=
  ∀ p, p ∉ Q → f p = 0

variable {B Λ} {Q : AddSubmonoid (ex →₀ ℕ)}

omit [Fintype ι] in
lemma IsSupportedIn.mem {f : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsSupportedIn Q f) {p : ex →₀ ℕ}
    (hp : f p ≠ 0) : p ∈ Q :=
  by_contra fun h => hp (hf p h)

omit [Fintype ι] in
lemma IsSupportedIn.one : IsSupportedIn Q (seriesOne : (ex →₀ ℕ) → RatFunc ℚ) := fun p hp => by
  classical
  simp [seriesOne, show p ≠ 0 by rintro rfl; exact hp Q.zero_mem]

omit [Fintype ι] in
lemma IsSupportedIn.sub {f g : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsSupportedIn Q f)
    (hg : IsSupportedIn Q g) : IsSupportedIn Q (f - g) := fun p hp => by
  simp [hf p hp, hg p hp]

lemma IsSupportedIn.mul {f g : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsSupportedIn Q f)
    (hg : IsSupportedIn Q g) : IsSupportedIn Q (seriesMul B Λ f g) := fun _ hp =>
  seriesMul_apply_eq_zero B Λ (s := (· ∈ Q)) (fun _ _ => Q.add_mem) (fun _ _ _ h => hf.mem h)
    (fun _ _ _ h => hg.mem h) (fun h => hp (h ▸ Q.zero_mem)) hp

lemma IsSupportedIn.pow {f : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsSupportedIn Q f) (k : ℕ) :
    IsSupportedIn Q (seriesPow B Λ f k) := by
  induction k with
  | zero => exact IsSupportedIn.one
  | succ k ih => exact ih.mul hf

lemma IsSupportedIn.seriesLog {f : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsSupportedIn Q f) :
    IsSupportedIn Q (seriesLog B Λ f) := fun p hp =>
  Finset.sum_eq_zero fun k _ => by rw [(hf.sub IsSupportedIn.one).pow k p hp, mul_zero]

omit [Fintype ι] in
lemma IsSupportedIn.derivation {deg : (ex →₀ ℕ) →+ ℕ} {f : (ex →₀ ℕ) → RatFunc ℚ}
    (hf : IsSupportedIn Q f) : IsSupportedIn Q (degreeDerivation deg f) := fun p hp => by
  simp [degreeDerivation, hf p hp]

omit [Fintype ι] in
lemma IsSupportedIn.sector {f : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsSupportedIn Q f)
    (s : (ex →₀ ℕ) → Prop) : IsSupportedIn Q (seriesSector s f) := fun p hp => by
  classical
  simp [seriesSector, hf p hp, show p ≠ 0 by rintro rfl; exact hp Q.zero_mem]

lemma IsSupportedIn.factorData {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : IsSupportedIn Q g)
    (x : ι → ℤ) : IsSupportedIn Q (factorData B Λ x g) := by
  classical
  suffices ∀ d p, seriesDegree p < d → p ∉ Q → QuantumSeed.factorData B Λ x g p = 0 from
    fun p hp => this _ p (Nat.lt_succ_self _) hp
  intro d
  induction d with
  | zero => intro p hp; omega
  | succ d ih =>
    intro p hp hpQ
    have hp0 : p ≠ 0 := fun h => hpQ (h ▸ Q.zero_mem)
    let h' : (ex →₀ ℕ) → RatFunc ℚ := fun q => if q ∈ Q then
      QuantumSeed.factorData B Λ x g q else 0
    have hh' : IsSupportedIn Q h' := fun q hq => if_neg hq
    have e : sectorProduct B Λ x h' p = 0 := ((hh'.sector _).mul (hh'.sector _)).mul
      (hh'.sector _) p hpQ
    have := sectorProduct_sub_congr B Λ x hp0 (h := QuantumSeed.factorData B Λ x g) (h' := h')
      fun q hq => by
        by_cases hqQ : q ∈ Q
        · simp [h', hqQ]
        · simp [h', hqQ, ih q (by omega) hqQ]
    rw [factorData_spec, factorStep, if_neg hp0, this, e, hg p hpQ, hh' p hpQ]
    ring

lemma IsSupportedIn.leftFactor {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : IsSupportedIn Q g)
    (x : ι → ℤ) : IsSupportedIn Q (leftFactor B Λ x g) :=
  (hg.factorData x).sector _

lemma IsSupportedIn.middleFactor {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : IsSupportedIn Q g)
    (x : ι → ℤ) : IsSupportedIn Q (middleFactor B Λ x g) :=
  (hg.factorData x).sector _

lemma IsSupportedIn.rightFactor {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : IsSupportedIn Q g)
    (x : ι → ℤ) : IsSupportedIn Q (rightFactor B Λ x g) :=
  (hg.factorData x).sector _

/-- The inverse of a supported series is supported. -/
lemma IsSupportedIn.inverse {f i : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsSupportedIn Q f)
    (hf0 : f 0 = 1) (hi : seriesMul B Λ i f = seriesOne) : IsSupportedIn Q i := by
  classical
  suffices ∀ d p, seriesDegree p < d → p ∉ Q → i p = 0 from
    fun p hp => this _ p (Nat.lt_succ_self _) hp
  intro d
  induction d with
  | zero => intro p hp; omega
  | succ d ih =>
    intro p hp hpQ
    have hp0 : p ≠ 0 := fun h => hpQ (h ▸ Q.zero_mem)
    have e := congrFun hi p
    have hm : mulMiddle B Λ i f p = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      simp only [mem_filter, mem_antidiagonal] at hq
      by_cases h2 : q.2 ∈ Q
      · have h1 : q.1 ∉ Q := fun h => hpQ (hq.1 ▸ Q.add_mem h h2)
        have := seriesDegree_add q.1 q.2
        rw [hq.1] at this
        have := seriesDegree_eq_zero.not.2 hq.2.2
        rw [ih q.1 (by omega) h1, mul_zero, zero_mul]
      · rw [hf _ h2, mul_zero]
    rw [seriesMul_apply B Λ _ _ hp0, hm, hf0, hf p hpQ, seriesOne, if_neg hp0] at e
    linear_combination e

variable (B Λ)
variable (B' : Matrix ι ex ℤ) (Λ' : Matrix ι ι ℤ)

/-- An additive involution of `Q` which carries the pairing of `(B, Λ)` to that of
`(B', Λ')`. -/
structure IsDegreeInvolution (Q : AddSubmonoid (ex →₀ ℕ))
    (ψ : (ex →₀ ℕ) → (ex →₀ ℕ)) : Prop where
  /-- The map preserves `Q`. -/
  mem : ∀ p ∈ Q, ψ p ∈ Q
  /-- The map is an involution on `Q`. -/
  involutive : ∀ p ∈ Q, ψ (ψ p) = p
  /-- The map is additive on `Q`. -/
  map_add : ∀ p ∈ Q, ∀ q ∈ Q, ψ (p + q) = ψ p + ψ q
  /-- The map respects the pairings. -/
  map_pairing : ∀ p ∈ Q, ∀ q ∈ Q, seriesPairing B' Λ' (ψ p) (seriesExponent B' (ψ q)) =
    seriesPairing B Λ p (seriesExponent B q)

open Classical in
/-- The series `f` moved along `ψ`. -/
def transportSeries (Q : AddSubmonoid (ex →₀ ℕ)) (ψ : (ex →₀ ℕ) → (ex →₀ ℕ))
    (f : (ex →₀ ℕ) → RatFunc ℚ) (p : ex →₀ ℕ) : RatFunc ℚ :=
  if p ∈ Q then f (ψ p) else 0

variable {B Λ B' Λ'} {ψ : (ex →₀ ℕ) → (ex →₀ ℕ)}

omit [Fintype ι] in
lemma isSupportedIn_transportSeries (f : (ex →₀ ℕ) → RatFunc ℚ) :
    IsSupportedIn Q (transportSeries Q ψ f) := fun _ hp => if_neg hp

omit [Fintype ι] in
lemma transportSeries_apply (f : (ex →₀ ℕ) → RatFunc ℚ) {p : ex →₀ ℕ} (hp : p ∈ Q) :
    transportSeries Q ψ f p = f (ψ p) :=
  if_pos hp

lemma IsDegreeInvolution.map_zero (h : IsDegreeInvolution B Λ B' Λ' Q ψ) : ψ 0 = 0 := by
  have := h.map_add 0 Q.zero_mem 0 Q.zero_mem
  rw [add_zero] at this
  exact left_eq_add.1 this

lemma IsDegreeInvolution.ne_zero (h : IsDegreeInvolution B Λ B' Λ' Q ψ) {p : ex →₀ ℕ}
    (hp : p ∈ Q) (h0 : p ≠ 0) : ψ p ≠ 0 := fun e =>
  h0 (by rw [← h.involutive p hp, e, h.map_zero])

lemma IsDegreeInvolution.transportSeries_zero (h : IsDegreeInvolution B Λ B' Λ' Q ψ)
    (f : (ex →₀ ℕ) → RatFunc ℚ) : transportSeries Q ψ f 0 = f 0 := by
  rw [transportSeries_apply _ Q.zero_mem, h.map_zero]

lemma IsDegreeInvolution.transportSeries_one (h : IsDegreeInvolution B Λ B' Λ' Q ψ) :
    transportSeries Q ψ seriesOne = seriesOne := by
  classical
  ext p
  by_cases hp : p ∈ Q
  · rw [transportSeries_apply _ hp]
    rcases eq_or_ne p 0 with rfl | h0
    · rw [h.map_zero]
    · simp [seriesOne, h0, h.ne_zero hp h0]
  · rw [isSupportedIn_transportSeries _ p hp, IsSupportedIn.one p hp]

omit [Fintype ι] in
lemma transportSeries_derivation
    {deg : (ex →₀ ℕ) →+ ℕ} (hdeg : ∀ p ∈ Q, deg (ψ p) = deg p)
    (f : (ex →₀ ℕ) → RatFunc ℚ) :
    transportSeries Q ψ (degreeDerivation deg f) =
      degreeDerivation deg (transportSeries Q ψ f) := by
  ext p
  by_cases hp : p ∈ Q <;> simp [transportSeries, degreeDerivation, hp, hdeg]

theorem IsDegreeInvolution.transportSeries_mul (h : IsDegreeInvolution B Λ B' Λ' Q ψ)
    {f g : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsSupportedIn Q f) (hg : IsSupportedIn Q g) :
    seriesMul B' Λ' (transportSeries Q ψ f) (transportSeries Q ψ g) =
      transportSeries Q ψ (seriesMul B Λ f g) := by
  classical
  ext n
  by_cases hn : n ∈ Q
  swap
  · rw [isSupportedIn_transportSeries _ n hn]
    exact (isSupportedIn_transportSeries f).mul (isSupportedIn_transportSeries g) n hn
  rw [transportSeries_apply _ hn, seriesMul, seriesMul]
  rw [← Finset.sum_filter_of_ne (p := fun q : (ex →₀ ℕ) × (ex →₀ ℕ) => q.1 ∈ Q ∧ q.2 ∈ Q),
    ← Finset.sum_filter_of_ne (s := antidiagonal (ψ n))
      (p := fun q : (ex →₀ ℕ) × (ex →₀ ℕ) => q.1 ∈ Q ∧ q.2 ∈ Q)]
  rotate_left
  · intro q _ hne
    exact ⟨hf.mem fun e => hne (by simp [e]), hg.mem fun e => hne (by simp [e])⟩
  · intro q _ hne
    exact ⟨(isSupportedIn_transportSeries (ψ := ψ) f).mem fun e => hne (by simp [e]),
      (isSupportedIn_transportSeries (ψ := ψ) g).mem fun e => hne (by simp [e])⟩
  refine Finset.sum_nbij' (fun q => (ψ q.1, ψ q.2)) (fun q => (ψ q.1, ψ q.2)) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro q hq
    simp only [mem_filter, mem_antidiagonal] at hq ⊢
    obtain ⟨hsum, h1, h2⟩ := hq
  · exact ⟨by rw [← h.map_add _ h1 _ h2, hsum], h.mem _ h1, h.mem _ h2⟩
  · exact ⟨by rw [← h.map_add _ h1 _ h2, hsum, h.involutive n hn], h.mem _ h1, h.mem _ h2⟩
  · rw [h.involutive _ h1, h.involutive _ h2]
  · rw [h.involutive _ h1, h.involutive _ h2]
  · have e := h.map_pairing _ (h.mem _ h2) _ (h.mem _ h1)
    rw [h.involutive _ h1, h.involutive _ h2] at e
    rw [transportSeries_apply _ h1, transportSeries_apply _ h2, e]

/-- The factorisation of a supported series moves along `ψ` to every point with the corresponding
pairings. -/
theorem IsDegreeInvolution.isFactorizationAt_transportSeries
    (h : IsDegreeInvolution B Λ B' Λ' Q ψ) {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : IsSupportedIn Q g)
    (hg0 : g 0 = 1) {x y : ι → ℤ}
    (hxy : ∀ p ∈ Q, seriesPairing B' Λ' (ψ p) y = seriesPairing B Λ p x) :
    IsFactorizationAt B' Λ' y (transportSeries Q ψ g)
      (transportSeries Q ψ (QuantumSeed.leftFactor B Λ x g))
      (transportSeries Q ψ (QuantumSeed.middleFactor B Λ x g))
      (transportSeries Q ψ (QuantumSeed.rightFactor B Λ x g)) := by
  have hF := isFactorizationAt_factors B Λ x hg0
  have key : ∀ (f : (ex →₀ ℕ) → RatFunc ℚ) p, p ≠ 0 → transportSeries Q ψ f p ≠ 0 →
      f (ψ p) ≠ 0 ∧ ψ p ≠ 0 ∧ seriesPairing B' Λ' p y = seriesPairing B Λ (ψ p) x :=
    fun f p h0 hp => by
      have hpQ := (isSupportedIn_transportSeries f).mem hp
      rw [transportSeries_apply _ hpQ] at hp
      have e := hxy _ (h.mem _ hpQ)
      rw [h.involutive _ hpQ] at e
      exact ⟨hp, h.ne_zero hpQ h0, e⟩
  refine ⟨by rw [h.transportSeries_zero, hF.left_zero],
    by rw [h.transportSeries_zero, hF.middle_zero],
    by rw [h.transportSeries_zero, hF.right_zero], fun p h0 hp => ?_, fun p h0 hp => ?_,
    fun p h0 hp => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := key _ p h0 hp
    rw [h3]; exact hF.left_neg _ h2 h1
  · obtain ⟨h1, h2, h3⟩ := key _ p h0 hp
    rw [h3]; exact hF.middle_eq _ h2 h1
  · obtain ⟨h1, h2, h3⟩ := key _ p h0 hp
    rw [h3]; exact hF.right_pos _ h2 h1
  · rw [h.transportSeries_mul (hg.leftFactor x) (hg.middleFactor x),
      h.transportSeries_mul ((hg.leftFactor x).mul (hg.middleFactor x)) (hg.rightFactor x),
      ← hF.eq_mul]

/-- The middle factor of a supported series moves along `ψ`. -/
theorem IsDegreeInvolution.middleFactor_transportSeries (h : IsDegreeInvolution B Λ B' Λ' Q ψ)
    {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : IsSupportedIn Q g) (hg0 : g 0 = 1) {n : ex →₀ ℕ}
    (hn : n ∈ Q) :
    middleFactor B' Λ' (seriesExponent B' (ψ n)) (transportSeries Q ψ g) =
      transportSeries Q ψ (middleFactor B Λ (seriesExponent B n) g) :=
  ((h.isFactorizationAt_transportSeries hg hg0
    fun p hp => h.map_pairing p hp n hn).eq_factors B' Λ').2.1.symm

/-- The logarithm at `n` of a central supported series moves along `ψ`. -/
theorem IsDegreeInvolution.seriesLog_transportSeries (h : IsDegreeInvolution B Λ B' Λ' Q ψ)
    (hΛ : ∀ i j, Λ i j = -Λ j i) (hΛ' : ∀ i j, Λ' i j = -Λ' j i) {deg : (ex →₀ ℕ) →+ ℕ}
    (hdeg : ∀ p ∈ Q, deg (ψ p) = deg p) {n : ex →₀ ℕ} (hn : n ∈ Q) (hd : deg n ≠ 0)
    {f : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsSupportedIn Q f) (hf0 : f 0 = 1)
    (hc : IsCentralFor B Λ n f) :
    seriesLog B' Λ' (transportSeries Q ψ f) (ψ n) = seriesLog B Λ f n := by
  obtain ⟨i, -, -, hi⟩ := exists_seriesMul_eq_one B Λ hf0
  have hc' : IsCentralFor B' Λ' (ψ n) (transportSeries Q ψ f) := fun p hp => by
    have hpQ := (isSupportedIn_transportSeries f).mem hp
    rw [transportSeries_apply _ hpQ] at hp
    have e := h.map_pairing _ (h.mem _ hpQ) n hn
    rw [h.involutive _ hpQ] at e
    rw [e, hc _ hp]
  have hiQ := hf.inverse hf0 hi
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hd : (deg n : RatFunc ℚ) ≠ 0) ?_
  rw [degree_mul_seriesLog hΛ hc hf0 hi]
  conv_lhs => rw [← hdeg n hn]
  rw [degree_mul_seriesLog hΛ' hc' ((h.transportSeries_zero f).trans hf0)
      (i := transportSeries Q ψ i)
      (by rw [h.transportSeries_mul hiQ hf, hi, h.transportSeries_one]),
    ← transportSeries_derivation hdeg, h.transportSeries_mul hiQ hf.derivation,
    transportSeries_apply _ (h.mem _ hn), h.involutive _ hn]

/-- The rule of the scattering series at a degree moves along `ψ`. -/
theorem IsDegreeInvolution.seriesLog_middleFactor (h : IsDegreeInvolution B Λ B' Λ' Q ψ)
    (hΛ : ∀ i j, Λ i j = -Λ j i) (hΛ' : ∀ i j, Λ' i j = -Λ' j i) {deg : (ex →₀ ℕ) →+ ℕ}
    (hdeg : ∀ p ∈ Q, deg (ψ p) = deg p) {n : ex →₀ ℕ} (hn : n ∈ Q) (hd : deg n ≠ 0)
    {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : IsSupportedIn Q g) (hg0 : g 0 = 1) :
    seriesLog B' Λ' (middleFactor B' Λ' (seriesExponent B' (ψ n)) (transportSeries Q ψ g)) (ψ n) =
      seriesLog B Λ (middleFactor B Λ (seriesExponent B n) g) n := by
  rw [h.middleFactor_transportSeries hg hg0 hn]
  refine h.seriesLog_transportSeries hΛ hΛ' hdeg hn hd (hg.middleFactor _)
    (seriesSector_zero _ _) fun p hp => ?_
  rcases eq_or_ne p 0 with rfl | h0
  · simp
  · exact (isFactorizationAt_factors B Λ _ hg0).middle_eq p h0 hp

end Canon.QuantumSeed
