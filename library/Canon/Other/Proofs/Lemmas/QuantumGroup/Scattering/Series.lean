import Canon.Other.Proofs.QuantumGroup.Cluster.ThetaFunction

/-!
# Series in the completed quantum torus of a compatible pair

Equations which are triangular for the total degree have unique solutions. It follows that every
series factors uniquely at every point, that the scattering series of a compatible pair exists and
is unique, and that every exponent has a unique theta series.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

/-- The total degree. -/
def seriesDegree (n : ex →₀ ℕ) : ℕ := ∑ j, n j

omit [Fintype ι] in
lemma seriesDegree_add (a b : ex →₀ ℕ) :
    seriesDegree (a + b) = seriesDegree a + seriesDegree b := by
  simp [seriesDegree, Finset.sum_add_distrib]

omit [Fintype ι] in
lemma seriesDegree_eq_zero {a : ex →₀ ℕ} : seriesDegree a = 0 ↔ a = 0 := by
  simp [seriesDegree, Finsupp.ext_iff]

omit [Fintype ι] in
@[simp] lemma seriesDegree_zero : seriesDegree (0 : ex →₀ ℕ) = 0 := seriesDegree_eq_zero.2 rfl

omit [Fintype ι] in
@[simp] lemma seriesExponent_zero : seriesExponent B (0 : ex →₀ ℕ) = 0 := by
  ext i; simp [seriesExponent, Matrix.mulVec, dotProduct]

omit [Fintype ι] in
lemma seriesExponent_add (a b : ex →₀ ℕ) :
    seriesExponent B (a + b) = seriesExponent B a + seriesExponent B b := by
  simp only [seriesExponent, ← Matrix.mulVec_add]
  congr 1

@[simp] lemma seriesPairing_zero (x : ι → ℤ) : seriesPairing B Λ 0 x = 0 := by
  simp [seriesPairing]

lemma seriesPairing_add (a b : ex →₀ ℕ) (x : ι → ℤ) :
    seriesPairing B Λ (a + b) x = seriesPairing B Λ a x + seriesPairing B Λ b x := by
  simp [seriesPairing, seriesExponent_add, Matrix.mulVec_add, dotProduct_add]

lemma seriesPairing_add_right (n : ex →₀ ℕ) (x y : ι → ℤ) :
    seriesPairing B Λ n (x + y) = seriesPairing B Λ n x + seriesPairing B Λ n y :=
  add_dotProduct _ _ _

lemma seriesPairing_zero_right (n : ex →₀ ℕ) : seriesPairing B Λ n 0 = 0 :=
  zero_dotProduct _

/-- For a skew-symmetric matrix a degree pairs to zero with its own exponent. -/
lemma seriesPairing_self (hΛ : ∀ i j, Λ i j = -Λ j i) (n : ex →₀ ℕ) :
    seriesPairing B Λ n (seriesExponent B n) = 0 := by
  have hT : Λᵀ = -Λ := by ext i j; exact hΛ j i
  have h : seriesExponent B n ⬝ᵥ Λ *ᵥ seriesExponent B n =
      -(seriesExponent B n ⬝ᵥ Λ *ᵥ seriesExponent B n) := by
    conv_lhs => rw [dotProduct_comm, ← Matrix.vecMul_transpose, ← dotProduct_mulVec, hT,
      Matrix.neg_mulVec, dotProduct_neg]
  unfold seriesPairing
  omega

open Classical in
/-- The terms of a product in which both factors have positive degree. -/
def mulMiddle (f g : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) : RatFunc ℚ :=
  ∑ p ∈ (antidiagonal n).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0,
    ((qUnit ^ seriesPairing B Λ p.2 (seriesExponent B p.1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      f p.1 * g p.2

lemma seriesMul_zero_apply (f g : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesMul B Λ f g 0 = f 0 * g 0 := by
  classical
  simp [seriesMul]

open Classical in
lemma seriesMul_apply (f g : (ex →₀ ℕ) → RatFunc ℚ) {n : ex →₀ ℕ} (hn : n ≠ 0) :
    seriesMul B Λ f g n = f n * g 0 + f 0 * g n + mulMiddle B Λ f g n := by
  unfold seriesMul mulMiddle
  rw [← Finset.sum_filter_add_sum_filter_not (antidiagonal n) fun p => p.1 ≠ 0 ∧ p.2 ≠ 0,
    add_comm]
  congr 1
  rw [show ((antidiagonal n).filter fun p : (ex →₀ ℕ) × (ex →₀ ℕ) => ¬(p.1 ≠ 0 ∧ p.2 ≠ 0)) =
      {(n, 0), (0, n)} by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_antidiagonal, mem_insert, mem_singleton, Prod.mk.injEq, not_and_or,
      not_not]
    constructor
    · rintro ⟨h, rfl | rfl⟩
      · exact Or.inr ⟨rfl, by simpa using h⟩
      · exact Or.inl ⟨by simpa using h, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp]
  rw [Finset.sum_pair (by simp [hn])]
  simp [seriesPairing_zero_right]

lemma mulMiddle_congr {f f' g g' : (ex →₀ ℕ) → RatFunc ℚ} {n : ex →₀ ℕ}
    (hf : ∀ k, k ≠ 0 → seriesDegree k < seriesDegree n → f k = f' k)
    (hg : ∀ k, k ≠ 0 → seriesDegree k < seriesDegree n → g k = g' k) :
    mulMiddle B Λ f g n = mulMiddle B Λ f' g' n := by
  classical
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [mem_filter, mem_antidiagonal] at hp
  obtain ⟨hp, h1, h2⟩ := hp
  have hd := seriesDegree_add p.1 p.2
  rw [hp] at hd
  have := seriesDegree_eq_zero.not.2 h1
  have := seriesDegree_eq_zero.not.2 h2
  rw [hf _ h1 (by omega), hg _ h2 (by omega)]

lemma seriesMul_congr {f f' g g' : (ex →₀ ℕ) → RatFunc ℚ} {n : ex →₀ ℕ}
    (hf : ∀ k, seriesDegree k ≤ seriesDegree n → f k = f' k)
    (hg : ∀ k, seriesDegree k ≤ seriesDegree n → g k = g' k) :
    seriesMul B Λ f g n = seriesMul B Λ f' g' n := by
  classical
  refine Finset.sum_congr rfl fun p hp => ?_
  have hd := seriesDegree_add p.1 p.2
  rw [mem_antidiagonal.1 hp] at hd
  rw [hf _ (by omega), hg _ (by omega)]

lemma one_seriesMul (f : (ex →₀ ℕ) → RatFunc ℚ) : seriesMul B Λ seriesOne f = f := by
  classical
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [seriesMul_zero_apply, seriesOne]
  · rw [seriesMul_apply B Λ _ _ hn, mulMiddle, Finset.sum_eq_zero]
    · simp [seriesOne, hn]
    · intro p hp; simp [seriesOne, (mem_filter.1 hp).2.1]

omit [Fintype ι] in
/-- An equation triangular for the degree has exactly one solution. -/
lemma existsUnique_triangular (F : ((ex →₀ ℕ) → RatFunc ℚ) → (ex →₀ ℕ) → RatFunc ℚ)
    (hF : ∀ h h' n, (∀ k, seriesDegree k < seriesDegree n → h k = h' k) → F h n = F h' n) :
    ∃! h, ∀ n, h n = F h n := by
  have key : ∀ i j n, seriesDegree n < i → seriesDegree n < j → F^[i] 0 n = F^[j] 0 n := by
    intro i
    induction i with
    | zero => intro j n h; omega
    | succ i ih =>
      rintro (_ | j) n hi hj
      · omega
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hF _ _ n fun k hk => ih j k (by omega) (by omega)
  refine ⟨fun n => F^[seriesDegree n + 1] 0 n, fun n => ?_, fun h hh => ?_⟩
  · show F^[seriesDegree n + 1] 0 n = _
    rw [Function.iterate_succ_apply']
    exact hF _ _ n fun k hk => key _ _ k hk (by omega)
  · have : ∀ i n, seriesDegree n < i → h n = F^[i] 0 n := by
      intro i
      induction i with
      | zero => intro n hn; omega
      | succ i ih =>
        intro n hn
        rw [hh n, Function.iterate_succ_apply']
        exact hF _ _ n fun k hk => ih k (by omega)
    exact funext fun n => this _ n (by omega)

open Classical in
/-- The part of a series in the degrees with a property, completed by the constant term one. -/
def seriesSector (s : (ex →₀ ℕ) → Prop) (h : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) :
    RatFunc ℚ :=
  if n = 0 then 1 else if s n then h n else 0

omit [Fintype ι] in
lemma seriesSector_zero (s : (ex →₀ ℕ) → Prop) (h : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesSector s h 0 = 1 := if_pos rfl

/-- The product of the three parts of `h` at the point `x`. -/
def sectorProduct (x : ι → ℤ) (h : (ex →₀ ℕ) → RatFunc ℚ) : (ex →₀ ℕ) → RatFunc ℚ :=
  seriesMul B Λ (seriesMul B Λ (seriesSector (fun n => seriesPairing B Λ n x < 0) h)
    (seriesSector (fun n => seriesPairing B Λ n x = 0) h))
    (seriesSector (fun n => 0 < seriesPairing B Λ n x) h)

lemma sectorProduct_sub_congr (x : ι → ℤ) {h h' : (ex →₀ ℕ) → RatFunc ℚ} {n : ex →₀ ℕ}
    (hn : n ≠ 0) (hh : ∀ k, seriesDegree k < seriesDegree n → h k = h' k) :
    sectorProduct B Λ x h n - h n = sectorProduct B Λ x h' n - h' n := by
  classical
  have hs : ∀ (s : (ex →₀ ℕ) → Prop) k, seriesDegree k < seriesDegree n →
      seriesSector s h k = seriesSector s h' k := fun s k hk => by
    unfold seriesSector; rw [hh k hk]
  have hab : ∀ k, k ≠ 0 → seriesDegree k < seriesDegree n →
      seriesMul B Λ (seriesSector (fun n => seriesPairing B Λ n x < 0) h)
        (seriesSector (fun n => seriesPairing B Λ n x = 0) h) k =
      seriesMul B Λ (seriesSector (fun n => seriesPairing B Λ n x < 0) h')
        (seriesSector (fun n => seriesPairing B Λ n x = 0) h') k := fun k _ hk =>
    seriesMul_congr B Λ (fun l hl => hs _ l (by omega)) (fun l hl => hs _ l (by omega))
  unfold sectorProduct
  simp only [seriesMul_apply B Λ _ _ hn, seriesMul_zero_apply, seriesSector_zero, mul_one, one_mul,
    mulMiddle_congr B Λ (fun k _ hk => hs (fun n => seriesPairing B Λ n x < 0) k hk)
      (fun k _ hk => hs (fun n => seriesPairing B Λ n x = 0) k hk),
    mulMiddle_congr B Λ hab (fun k _ hk => hs (fun n => 0 < seriesPairing B Λ n x) k hk)]
  rcases lt_trichotomy (seriesPairing B Λ n x) 0 with h0 | h0 | h0
  · simp [seriesSector, hn, h0, h0.not_gt, h0.ne]; ring
  · simp [seriesSector, hn, h0]; ring
  · simp [seriesSector, hn, h0, h0.not_gt, h0.ne']; ring

open Classical in
/-- The triangular equation of the factorisation at `x`. -/
def factorStep (x : ι → ℤ) (g h : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) : RatFunc ℚ :=
  if n = 0 then 0 else g n - (sectorProduct B Λ x h n - h n)

lemma factorStep_congr (x : ι → ℤ) (g : (ex →₀ ℕ) → RatFunc ℚ) :
    ∀ h h' n, (∀ k, seriesDegree k < seriesDegree n → h k = h' k) →
      factorStep B Λ x g h n = factorStep B Λ x g h' n := fun h h' n hh => by
  unfold factorStep
  split_ifs with hn
  · rfl
  · rw [sectorProduct_sub_congr B Λ x hn hh]

/-- The three factors at `x`, joined into one series. -/
def factorData (x : ι → ℤ) (g : (ex →₀ ℕ) → RatFunc ℚ) : (ex →₀ ℕ) → RatFunc ℚ :=
  (existsUnique_triangular _ (factorStep_congr B Λ x g)).exists.choose

lemma factorData_spec (x : ι → ℤ) (g : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) :
    factorData B Λ x g n = factorStep B Λ x g (factorData B Λ x g) n :=
  (existsUnique_triangular _ (factorStep_congr B Λ x g)).exists.choose_spec n

/-- The left factor at `x`. -/
def leftFactor (x : ι → ℤ) (g : (ex →₀ ℕ) → RatFunc ℚ) : (ex →₀ ℕ) → RatFunc ℚ :=
  seriesSector (fun n => seriesPairing B Λ n x < 0) (factorData B Λ x g)

/-- The middle factor at `x`. -/
def middleFactor (x : ι → ℤ) (g : (ex →₀ ℕ) → RatFunc ℚ) : (ex →₀ ℕ) → RatFunc ℚ :=
  seriesSector (fun n => seriesPairing B Λ n x = 0) (factorData B Λ x g)

/-- The right factor at `x`. -/
def rightFactor (x : ι → ℤ) (g : (ex →₀ ℕ) → RatFunc ℚ) : (ex →₀ ℕ) → RatFunc ℚ :=
  seriesSector (fun n => 0 < seriesPairing B Λ n x) (factorData B Λ x g)

lemma isFactorizationAt_factors (x : ι → ℤ) {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : g 0 = 1) :
    IsFactorizationAt B Λ x g (leftFactor B Λ x g) (middleFactor B Λ x g)
      (rightFactor B Λ x g) := by
  classical
  refine ⟨seriesSector_zero _ _, seriesSector_zero _ _, seriesSector_zero _ _, fun n hn h => ?_,
    fun n hn h => ?_, fun n hn h => ?_, funext fun n => ?_⟩
  all_goals try (simp only [leftFactor, middleFactor, rightFactor, seriesSector, hn, if_false] at h
                 by_contra h'; exact h (if_neg h'))
  rcases eq_or_ne n 0 with rfl | hn
  · simp [seriesMul_zero_apply, leftFactor, middleFactor, rightFactor, seriesSector_zero, hg]
  · have := factorData_spec B Λ x g n
    simp only [factorStep, if_neg hn] at this
    show g n = sectorProduct B Λ x (factorData B Λ x g) n
    linear_combination -this

lemma IsFactorizationAt.eq_factors {x : ι → ℤ} {g a b c : (ex →₀ ℕ) → RatFunc ℚ}
    (h : IsFactorizationAt B Λ x g a b c) :
    a = leftFactor B Λ x g ∧ b = middleFactor B Λ x g ∧ c = rightFactor B Λ x g := by
  classical
  let d : (ex →₀ ℕ) → RatFunc ℚ := fun n => if n = 0 then 0 else a n + b n + c n
  have h' : ∀ n, n ≠ 0 → (seriesPairing B Λ n x < 0 → b n = 0 ∧ c n = 0) ∧
      (seriesPairing B Λ n x = 0 → a n = 0 ∧ c n = 0) ∧
      (0 < seriesPairing B Λ n x → a n = 0 ∧ b n = 0) := fun n hn => by
    have := h.left_neg n hn
    have := h.middle_eq n hn
    have := h.right_pos n hn
    refine ⟨fun h0 => ⟨?_, ?_⟩, fun h0 => ⟨?_, ?_⟩, fun h0 => ⟨?_, ?_⟩⟩ <;>
      by_contra <;> first | (have := h.left_neg n hn ‹_›; omega) |
        (have := h.middle_eq n hn ‹_›; omega) | (have := h.right_pos n hn ‹_›; omega)
  have ha : a = seriesSector (fun n => seriesPairing B Λ n x < 0) d := funext fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [seriesSector_zero, h.left_zero]
    · simp only [seriesSector, d, hn, if_false]
      split_ifs with h0
      · simp [((h' n hn).1 h0).1, ((h' n hn).1 h0).2]
      · by_contra h1; exact h0 (h.left_neg n hn h1)
  have hb : b = seriesSector (fun n => seriesPairing B Λ n x = 0) d := funext fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [seriesSector_zero, h.middle_zero]
    · simp only [seriesSector, d, hn, if_false]
      split_ifs with h0
      · simp [((h' n hn).2.1 h0).1, ((h' n hn).2.1 h0).2]
      · by_contra h1; exact h0 (h.middle_eq n hn h1)
  have hc : c = seriesSector (fun n => 0 < seriesPairing B Λ n x) d := funext fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [seriesSector_zero, h.right_zero]
    · simp only [seriesSector, d, hn, if_false]
      split_ifs with h0
      · simp [((h' n hn).2.2 h0).1, ((h' n hn).2.2 h0).2]
      · by_contra h1; exact h0 (h.right_pos n hn h1)
  have hd : d = factorData B Λ x g := by
    refine (existsUnique_triangular _ (factorStep_congr B Λ x g)).unique (fun n => ?_)
      (factorData_spec B Λ x g)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [d, factorStep]
    · have e := congrFun h.eq_mul n
      rw [ha, hb, hc] at e
      change g n = sectorProduct B Λ x d n at e
      simp only [factorStep, if_neg hn]
      linear_combination -e
  rw [hd] at ha hb hc
  exact ⟨ha, hb, hc⟩

lemma factorData_congr (x : ι → ℤ) {g g' : (ex →₀ ℕ) → RatFunc ℚ} :
    ∀ (d : ℕ), (∀ k, seriesDegree k < d → g k = g' k) →
      ∀ k, seriesDegree k < d → factorData B Λ x g k = factorData B Λ x g' k := by
  intro d hd
  induction d with
  | zero => intro k hk; omega
  | succ d ih =>
    intro k hk
    have ih' := ih fun l hl => hd l (by omega)
    rw [factorData_spec, factorData_spec]
    unfold factorStep
    split_ifs with hk0
    · rfl
    · rw [hd k hk, sectorProduct_sub_congr B Λ x hk0 fun l hl => ih' l (by omega)]

lemma seriesPow_zero_apply (h : (ex →₀ ℕ) → RatFunc ℚ) (h0 : h 0 = 0) (k : ℕ) :
    seriesPow B Λ h (k + 1) 0 = 0 := by
  simp [seriesPow, seriesMul_zero_apply, h0]

lemma seriesPow_congr {h h' : (ex →₀ ℕ) → RatFunc ℚ} (k : ℕ) :
    ∀ n, (∀ l, seriesDegree l ≤ seriesDegree n → h l = h' l) →
      seriesPow B Λ h k n = seriesPow B Λ h' k n := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro n hl
    exact seriesMul_congr B Λ (fun l hl' => ih l fun l' hl'' => hl l' (hl''.trans hl')) hl

lemma seriesLog_sub_congr {f f' : (ex →₀ ℕ) → RatFunc ℚ} {n : ex →₀ ℕ} (hn : n ≠ 0)
    (h0 : f 0 = 1) (h0' : f' 0 = 1) (hf : ∀ k, seriesDegree k < seriesDegree n → f k = f' k) :
    seriesLog B Λ f n - f n = seriesLog B Λ f' n - f' n := by
  have hpos : 1 ≤ seriesDegree n := Nat.one_le_iff_ne_zero.2 (seriesDegree_eq_zero.not.2 hn)
  have key : ∀ φ : (ex →₀ ℕ) → RatFunc ℚ, φ 0 = 1 → seriesLog B Λ φ n - φ n =
      ∑ k ∈ Finset.Icc 2 (seriesDegree n),
        ((-1) ^ (k + 1) / (k : RatFunc ℚ)) * seriesPow B Λ (φ - seriesOne) k n := fun φ hφ => by
    rw [seriesLog, show Finset.Icc 1 (∑ j, n j) = insert 1 (Finset.Icc 2 (seriesDegree n)) by
        ext; simp [seriesDegree] at hpos ⊢; omega, Finset.sum_insert (by simp)]
    simp [seriesPow, one_seriesMul, seriesOne, hn]
  rw [key f h0, key f' h0']
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by simp at hk; omega⟩
  congr 1
  have e : ∀ l : ex →₀ ℕ, seriesDegree l < seriesDegree n →
      (f - seriesOne : (ex →₀ ℕ) → RatFunc ℚ) l = (f' - seriesOne : (ex →₀ ℕ) → RatFunc ℚ) l :=
    fun l hl => by simp [Pi.sub_apply, hf l hl]
  show seriesMul B Λ (seriesPow B Λ (f - seriesOne) (j + 1)) (f - seriesOne) n =
    seriesMul B Λ (seriesPow B Λ (f' - seriesOne) (j + 1)) (f' - seriesOne) n
  rw [seriesMul_apply B Λ _ _ hn, seriesMul_apply B Λ _ _ hn,
    seriesPow_zero_apply B Λ (f - seriesOne) (by simp [h0, seriesOne]),
    seriesPow_zero_apply B Λ (f' - seriesOne) (by simp [h0', seriesOne]),
    mulMiddle_congr B Λ (fun l _ hl => seriesPow_congr B Λ (j + 1) l fun l' hl' => e l' (by omega))
      (fun l _ hl => e l hl)]
  simp [h0, h0', seriesOne]

open Classical in
/-- The triangular equation of the scattering series. -/
def scatteringStep (g : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) : RatFunc ℚ :=
  if n = 0 then 1 else incomingLog B Λ n +
    (g n - seriesLog B Λ (middleFactor B Λ (seriesExponent B n) g) n)

lemma scatteringStep_congr (hΛ : ∀ i j, Λ i j = -Λ j i) :
    ∀ g g' n, (∀ k, seriesDegree k < seriesDegree n → g k = g' k) →
      scatteringStep B Λ g n = scatteringStep B Λ g' n := fun g g' n hg => by
  unfold scatteringStep
  split_ifs with hn
  · rfl
  congr 1
  set x := seriesExponent B n
  have hx : seriesPairing B Λ n x = 0 := seriesPairing_self B Λ hΛ n
  have hd := factorData_congr B Λ x _ hg
  have hlog := seriesLog_sub_congr B Λ (f := middleFactor B Λ x g) (f' := middleFactor B Λ x g')
    hn (seriesSector_zero _ _) (seriesSector_zero _ _) fun k hk => by
      unfold middleFactor seriesSector; rw [hd k hk]
  have hp := sectorProduct_sub_congr B Λ x hn hd
  have e : ∀ φ, middleFactor B Λ x φ n = factorData B Λ x φ n := fun φ => by
    simp [middleFactor, seriesSector, hn, hx]
  have e1 := factorData_spec B Λ x g n
  have e2 := factorData_spec B Λ x g' n
  simp only [factorStep, if_neg hn] at e1 e2
  rw [e, e] at hlog
  linear_combination -e1 + e2 + hp - hlog

theorem isScatteringSeries_iff (g : (ex →₀ ℕ) → RatFunc ℚ) :
    IsScatteringSeries B Λ g ↔ ∀ n, g n = scatteringStep B Λ g n := by
  constructor
  · rintro ⟨h0, h⟩ n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [scatteringStep, h0]
    · obtain ⟨a, b, c, hf, hl⟩ := h n hn
      rw [scatteringStep, if_neg hn, ← (hf.eq_factors B Λ).2.1, hl]
      ring
  · intro h
    have h0 : g 0 = 1 := (h 0).trans (if_pos rfl)
    refine ⟨h0, fun n hn => ⟨_, _, _, isFactorizationAt_factors B Λ _ h0, ?_⟩⟩
    have := h n
    rw [scatteringStep, if_neg hn] at this
    linear_combination this

theorem existsUnique_isScatteringSeries (hΛ : ∀ i j, Λ i j = -Λ j i) :
    ∃! g, IsScatteringSeries B Λ g := by
  simpa only [isScatteringSeries_iff] using
    existsUnique_triangular _ (scatteringStep_congr B Λ hΛ)

variable (m : ι → ℤ)

lemma seriesTwist_zero (a : (ex →₀ ℕ) → RatFunc ℚ) : seriesTwist B Λ m a 0 = a 0 := by
  simp [seriesTwist]

/-- The triangular equation of the transported series, with left factor `a`. -/
def transportStep (a P u : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) : RatFunc ℚ :=
  seriesMul B Λ P a n - (seriesMul B Λ (seriesTwist B Λ m a) u n - u n)

lemma transportStep_congr (a : (ex →₀ ℕ) → RatFunc ℚ) (ha : a 0 = 1)
    (P : (ex →₀ ℕ) → RatFunc ℚ) :
    ∀ u u' n, (∀ k, seriesDegree k < seriesDegree n → u k = u' k) →
      transportStep B Λ m a P u n = transportStep B Λ m a P u' n := fun u u' n hu => by
  unfold transportStep
  rcases eq_or_ne n 0 with rfl | hn
  · simp [seriesMul_zero_apply, seriesTwist_zero, ha]
  · rw [seriesMul_apply B Λ _ u hn, seriesMul_apply B Λ _ u' hn,
      mulMiddle_congr B Λ (fun _ _ _ => rfl) (fun k _ hk => hu k hk)]
    have := seriesDegree_eq_zero.not.2 hn
    rw [hu 0 (by simp; omega), seriesTwist_zero, ha]
    ring

/-- The series `u` with `a' u = P a`. -/
def transported (a : (ex →₀ ℕ) → RatFunc ℚ) (P : (ex →₀ ℕ) → RatFunc ℚ) :
    (ex →₀ ℕ) → RatFunc ℚ :=
  open Classical in
  if ha : a 0 = 1 then (existsUnique_triangular _ (transportStep_congr B Λ m a ha P)).exists.choose
  else 0

lemma transported_spec {a : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1)
    (P : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesMul B Λ (seriesTwist B Λ m a) (transported B Λ m a P) = seriesMul B Λ P a := by
  have h : ∀ n, transported B Λ m a P n = transportStep B Λ m a P (transported B Λ m a P) n := by
    simp only [transported, dif_pos ha]
    exact (existsUnique_triangular _ (transportStep_congr B Λ m a ha P)).exists.choose_spec
  funext n
  have := h n
  rw [transportStep] at this
  linear_combination this

lemma eq_transported {a P u : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1)
    (h : seriesMul B Λ (seriesTwist B Λ m a) u = seriesMul B Λ P a) :
    u = transported B Λ m a P := by
  have hu := existsUnique_triangular _ (transportStep_congr B Λ m a ha P)
  simp only [transported, dif_pos ha]
  refine hu.unique (fun n => ?_) hu.exists.choose_spec
  unfold transportStep
  rw [h]; ring

lemma transported_sub_congr {a : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1)
    {P P' : (ex →₀ ℕ) → RatFunc ℚ} :
    ∀ (d : ℕ), (∀ k, seriesDegree k < d → P k = P' k) → ∀ n, seriesDegree n ≤ d →
      transported B Λ m a P n - P n = transported B Λ m a P' n - P' n := by
  intro d hd n hn
  induction d using Nat.strong_induction_on generalizing n with
  | _ d ih =>
    have e := congrFun (transported_spec B Λ m ha P) n
    have e' := congrFun (transported_spec B Λ m ha P') n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [seriesMul_zero_apply, seriesTwist_zero, ha, one_mul, mul_one] at e e'
      rw [e, e']; ring
    · have hdn := seriesDegree_eq_zero.not.2 hn0
      have hlow : ∀ k, seriesDegree k < seriesDegree n →
          transported B Λ m a P k = transported B Λ m a P' k := fun k hk => by
        have := ih (seriesDegree k) (by omega) (fun l hl => hd l (by omega)) k le_rfl
        rw [hd k (by omega)] at this
        linear_combination this
      rw [seriesMul_apply B Λ _ _ hn0, seriesMul_apply B Λ _ _ hn0, seriesTwist_zero, ha,
        one_mul, mul_one, hlow 0 (by simp; omega), hd 0 (by simp; omega),
        mulMiddle_congr B Λ (f := P) (f' := P') (g := a) (g' := a) (n := n)
          (fun k _ hk => hd k (by omega)) (fun _ _ _ => rfl),
        mulMiddle_congr B Λ (f := seriesTwist B Λ m a) (f' := seriesTwist B Λ m a)
          (g := transported B Λ m a P) (g' := transported B Λ m a P') (n := n)
          (fun _ _ _ => rfl) (fun k _ hk => hlow k hk)] at e
      rw [seriesMul_apply B Λ _ _ hn0, seriesMul_apply B Λ _ _ hn0, seriesTwist_zero, ha,
        one_mul, mul_one] at e'
      linear_combination e - e'

/-- The triangular equation of the theta series. -/
def thetaStep (g P : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) : RatFunc ℚ :=
  seriesOne n -
    (transported B Λ m (leftFactor B Λ (m + seriesExponent B n) g) P n - P n)

theorem isThetaSeries_iff {g : (ex →₀ ℕ) → RatFunc ℚ} (hΛ : ∀ i j, Λ i j = -Λ j i)
    (hg : IsScatteringSeries B Λ g) (P : (ex →₀ ℕ) → RatFunc ℚ) :
    IsThetaSeries B Λ m P ↔ ∀ n, P n = thetaStep B Λ m g P n := by
  constructor
  · rintro ⟨g', hg', h⟩ n
    obtain rfl := (existsUnique_isScatteringSeries B Λ hΛ).unique hg hg'
    obtain ⟨a, b, c, u, hf, hu, hun⟩ := h n
    rw [eq_transported B Λ m hf.left_zero hu, (hf.eq_factors B Λ).1] at hun
    rw [thetaStep, hun]; ring
  · intro h
    refine ⟨g, hg, fun n => ⟨_, _, _, _, isFactorizationAt_factors B Λ _ hg.1,
      transported_spec B Λ m (a := leftFactor B Λ (m + seriesExponent B n) g)
        (seriesSector_zero _ _) P, ?_⟩⟩
    have := h n
    rw [thetaStep] at this
    linear_combination this

theorem existsUnique_isThetaSeries (hΛ : ∀ i j, Λ i j = -Λ j i) :
    ∃! P, IsThetaSeries B Λ m P := by
  obtain ⟨g, hg, -⟩ := existsUnique_isScatteringSeries B Λ hΛ
  simp only [isThetaSeries_iff B Λ m hΛ hg]
  refine existsUnique_triangular _ fun P P' n h => ?_
  unfold thetaStep
  rw [transported_sub_congr B Λ m (a := leftFactor B Λ (m + seriesExponent B n) g)
    (seriesSector_zero _ _) (seriesDegree n) h n le_rfl]

end Canon.QuantumSeed
