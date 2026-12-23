import Canon.Lemmas.Links3.QuantumCluster.Factorization
import Canon.Published3.QuantumCluster.ScatteringSeries

/-!
# Tests for the scattering series of a compatible pair

Ordered factorisations exist and are unique; at a point that is positive, zero or negative on all
exponents only the third, second or first factor is not `1`.

The logarithm of the functions of the incoming walls has its terms on the axes, and solves the
difference equation of the quantum dilogarithm.

The scattering series exists and is unique; its coefficient at a variable is `1 / (q - q⁻¹)`. For
two exchangeable indices it is the product of the functions of the two incoming walls, in the order
that the form prescribes.
-/

namespace Published3.QuantumCluster.ScatteringSeriesSanity

open QuantumPowerSeries Matrix

section Factorization

variable {R : Type*} [CommRing R] {σ : Type*} {q : Rˣ} {ω : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ}

/-- Every series with constant coefficient `1` has exactly one ordered factorisation at a point. -/
theorem existsUnique_factors (x : (σ →₀ ℕ) →+ ℝ) {g : QuantumPowerSeries R q ω}
    (hg : coeff 0 g = 1) :
    ∃! t : QuantumPowerSeries R q ω × QuantumPowerSeries R q ω × QuantumPowerSeries R q ω,
      IsFactorizationAt x g t.1 t.2.1 t.2.2 :=
  existsUnique_isFactorizationAt x hg

/-- The coefficients of the unit series. -/
theorem coeff_one_of_ne_zero {n : σ →₀ ℕ} (hn : n ≠ 0) :
    coeff n (1 : QuantumPowerSeries R q ω) = 0 := by
  classical
  exact (coeff_X 0 n).trans (if_neg hn)

/-- The constant coefficient of the unit series. -/
theorem coeff_zero_one : coeff 0 (1 : QuantumPowerSeries R q ω) = 1 := by
  classical
  exact (coeff_X 0 0).trans (if_pos rfl)

/-- At a point that is negative on all exponents the first factor is the series. -/
theorem isFactorizationAt_neg {x : (σ →₀ ℕ) →+ ℝ} (hx : ∀ n ≠ 0, x n < 0)
    {g : QuantumPowerSeries R q ω} (hg : coeff 0 g = 1) : IsFactorizationAt x g g 1 1 :=
  ⟨by simp, ⟨hg, coeff_zero_one, coeff_zero_one⟩, fun n hn _ => hx n hn,
    fun _ hn h => absurd (coeff_one_of_ne_zero hn) h, fun _ hn h => absurd (coeff_one_of_ne_zero hn) h⟩

/-- At the origin the second factor is the series. -/
theorem isFactorizationAt_zero {g : QuantumPowerSeries R q ω} (hg : coeff 0 g = 1) :
    IsFactorizationAt 0 g 1 g 1 :=
  ⟨by simp, ⟨coeff_zero_one, hg, coeff_zero_one⟩,
    fun _ hn h => absurd (coeff_one_of_ne_zero hn) h, fun _ _ _ => rfl,
    fun _ hn h => absurd (coeff_one_of_ne_zero hn) h⟩

/-- At a point that is positive on all exponents the third factor is the series. -/
theorem isFactorizationAt_pos {x : (σ →₀ ℕ) →+ ℝ} (hx : ∀ n ≠ 0, 0 < x n)
    {g : QuantumPowerSeries R q ω} (hg : coeff 0 g = 1) : IsFactorizationAt x g 1 1 g :=
  ⟨by simp, ⟨coeff_zero_one, coeff_zero_one, hg⟩,
    fun _ hn h => absurd (coeff_one_of_ne_zero hn) h,
    fun _ hn h => absurd (coeff_one_of_ne_zero hn) h, fun n hn _ => hx n hn⟩

/-- The factor with negative exponents stands before the factor with positive exponents. -/
theorem isFactorizationAt_mul {x : (σ →₀ ℕ) →+ ℝ} {a c : QuantumPowerSeries R q ω}
    (ha : coeff 0 a = 1) (hc : coeff 0 c = 1) (hax : ∀ n ≠ 0, coeff n a ≠ 0 → x n < 0)
    (hcx : ∀ n ≠ 0, coeff n c ≠ 0 → 0 < x n) : IsFactorizationAt x (a * c) a 1 c :=
  ⟨by simp, ⟨ha, coeff_zero_one, hc⟩, hax, fun _ hn h => absurd (coeff_one_of_ne_zero hn) h, hcx⟩

end Factorization

section Scattering

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {k : Type*} [Field k] {v : kˣ}
  {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ}

/-- The logarithm of the incoming walls at a multiple of a basis vector. -/
theorem coeff_single_incomingLog (j : ex) {m : ℕ} (hm : m ≠ 0) :
    coeff (.single j m) (incomingLog v B Λ) = (-1) ^ (m + 1) /
      (m * ((v : k) ^ ((Λ * B) j j * m) - (v : k) ^ (-((Λ * B) j j * m)))) := by
  classical
  rw [coeff_incomingLog, Finset.sum_eq_single j]
  · simp [hm]
  · intro i _ hij
    simp [Finsupp.single_eq_of_ne hij]
  · simp

/-- The logarithm of the incoming walls has its terms on the axes. -/
theorem coeff_incomingLog_eq_zero {n : ex →₀ ℕ} {i j : ex} (hij : i ≠ j) (hi : n i ≠ 0)
    (hj : n j ≠ 0) : coeff n (incomingLog v B Λ) = 0 := by
  classical
  rw [coeff_incomingLog]
  refine Finset.sum_eq_zero fun l _ => if_neg fun h => ?_
  rcases eq_or_ne l i with rfl | hl
  · exact hj (by rw [h.1]; exact Finsupp.single_eq_of_ne hij.symm)
  · exact hi (by rw [h.1]; exact Finsupp.single_eq_of_ne hl.symm)

/-- The difference equation `Ψ_q(q ^ 2 x) = (1 + q x) Ψ_q(x)` of the quantum dilogarithm, for the
coefficients of its logarithm: here `q = v ^ d` for the entry `d` of `Λ * B`. -/
theorem coeff_incomingLog_difference [CharZero k] (j : ex) {m : ℕ} (hm : m ≠ 0)
    (hv : (v : k) ^ (2 * ((Λ * B) j j * m)) ≠ 1) :
    ((v : k) ^ (2 * ((Λ * B) j j * m)) - 1) * coeff (.single j m) (incomingLog v B Λ) =
      (-1) ^ (m + 1) * (v : k) ^ ((Λ * B) j j * m) / m := by
  rw [coeff_single_incomingLog j hm]
  have h1 : (m : k) ≠ 0 := Nat.cast_ne_zero.2 hm
  obtain ⟨w, hw⟩ : ∃ w, w = (v : k) ^ ((Λ * B) j j * m) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := hw ▸ zpow_ne_zero _ v.ne_zero
  rw [two_mul, zpow_add₀ v.ne_zero, ← hw] at hv ⊢
  rw [zpow_neg, ← hw]
  have h2 : w * w - 1 ≠ 0 := sub_ne_zero.2 hv
  have h3 : w - w⁻¹ = (w * w - 1) / w := by field_simp
  rw [h3]
  field_simp
  rw [pow_two, div_self h2]

/-- The logarithm of the unit series is `0`. -/
theorem seriesLog_one : seriesLog (1 : QuantumPowerSeries k v (pairForm B Λ)) = 0 := by
  ext n
  rw [coeff_seriesLog, map_zero]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [sub_self, zero_pow (by have := (Finset.mem_Icc.1 hj).1; omega), map_zero, mul_zero]

/-- The coefficients of the logarithm of `1 + X a`. -/
theorem coeff_seriesLog_one_add_X {σ : Type*} {ω : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ} {a : σ →₀ ℕ} (ha : a ≠ 0)
    (hω : ω a a = 0) {m : ℕ} (hm : m ≠ 0) :
    coeff (m • a) (seriesLog (1 + X a : QuantumPowerSeries k v ω)) = (-1) ^ (m + 1) / m := by
  classical
  have hpow (j : ℕ) : (X a : QuantumPowerSeries k v ω) ^ j = X (j • a) := by
    induction j with
    | zero => rw [pow_zero, zero_smul]; rfl
    | succ j ih =>
      ext n
      rw [pow_succ, ih, coeff_mul, coeff_X, Finset.sum_congr rfl fun p _ => show _ =
        if p = (j • a, a) then (1 : k) else 0 by
          by_cases h₁ : p.1 = j • a <;> by_cases h₂ : p.2 = a <;>
            simp [coeff_X, h₁, h₂, Prod.ext_iff, factor, hω]]
      simp [succ_nsmul, eq_comm]
  have ha' : 0 < a.degree := Nat.pos_of_ne_zero fun h => ha ((Finsupp.degree_eq_zero_iff a).1 h)
  rw [coeff_seriesLog, add_sub_cancel_left, Finset.sum_eq_single_of_mem m]
  · rw [hpow, coeff_X, if_pos rfl, mul_one]
  · rw [map_nsmul, Finset.mem_Icc, smul_eq_mul]
    exact ⟨Nat.one_le_iff_ne_zero.2 hm, Nat.le_mul_of_pos_right _ ha'⟩
  · intro j _ hj
    rw [hpow, coeff_X, if_neg, mul_zero]
    intro h
    have h1 := congrArg Finsupp.degree h
    rw [map_nsmul, map_nsmul, smul_eq_mul, smul_eq_mul] at h1
    exact hj (Nat.eq_of_mul_eq_mul_right ha' h1).symm

/-- The scattering series exists and is unique, for every skew-symmetric compatibility matrix. -/
theorem existsUnique_scatteringSeries (hΛ : ∀ i j, Λ i j = -Λ j i) :
    ∃! E : QuantumPowerSeries k v (pairForm B Λ), IsScatteringSeries E :=
  existsUnique_isScatteringSeries hΛ

/-- The scattering series has the coefficient `1 / (q - q⁻¹)` at the variable of the index `j`,
where `q = v ^ d` for the entry `d` of `Λ * B`. -/
theorem coeff_single_one (hΛ : ∀ i j, Λ i j = -Λ j i) {E : QuantumPowerSeries k v (pairForm B Λ)}
    (hE : IsScatteringSeries E) (j : ex) :
    coeff (.single j 1) E = 1 / ((v : k) ^ (Λ * B) j j - (v : k) ^ (-(Λ * B) j j)) := by
  have hj : (Finsupp.single j 1 : ex →₀ ℕ) ≠ 0 := by simp
  obtain ⟨a, b, c, h, h'⟩ := hE.2 _ hj
  have h0 : ((Int.castAddHom ℝ).comp (pairForm B Λ (.single j 1))) (.single j 1) = 0 := by
    simp [pairForm_self hΛ]
  have hone : IsFactorizationAt ((Int.castAddHom ℝ).comp (pairForm B Λ (.single j 1)))
      (1 : QuantumPowerSeries k v (pairForm B Λ)) 1 1 1 :=
    ⟨by simp, ⟨coeff_zero_one, coeff_zero_one, coeff_zero_one⟩,
      fun _ hn h => absurd (coeff_one_of_ne_zero hn) h,
      fun _ hn h => absurd (coeff_one_of_ne_zero hn) h,
      fun _ hn h => absurd (coeff_one_of_ne_zero hn) h⟩
  have hlow {f : QuantumPowerSeries k v (pairForm B Λ)} (hf : coeff 0 f = 1) : IsHigh 1 (f - 1) := by
    intro n hn
    obtain rfl : n = 0 := (Finsupp.degree_eq_zero_iff n).1 (Nat.lt_one_iff.1 hn)
    rw [map_sub, hf, coeff_zero_one, sub_self]
  have hd : (Finsupp.single j 1 : ex →₀ ℕ).degree ≤ 1 := by simp
  have h1 := coeff_mul_mul_sub hone.coeff_zero.1 h.coeff_zero.2.1 hone.coeff_zero.2.1
    h.coeff_zero.2.2 (hlow h.coeff_zero.1) (hlow h.coeff_zero.2.1) (hlow h.coeff_zero.2.2) hd
  have h2 := coeff_seriesLog_sub h.coeff_zero.2.1 coeff_zero_one (hlow h.coeff_zero.2.1) hd
  have h3 := h' 1
  rw [one_smul, coeff_single_incomingLog j one_ne_zero] at h3
  have h4 : coeff (.single j 1) a = 0 := by_contra fun hn => (h.neg _ hj hn).ne h0
  have h5 : coeff (.single j 1) c = 0 := by_contra fun hn => (h.pos _ hj hn).ne' h0
  rw [seriesLog_one, map_zero, h3, coeff_one_of_ne_zero hj] at h2
  rw [← h.eq_mul, one_mul, one_mul, coeff_one_of_ne_zero hj, h4, h5] at h1
  have h6 : coeff (.single j 1) E = coeff (.single j 1) b := by linear_combination h1
  rw [h6]
  simpa using h2.symm

/-- The values of the form for two exchangeable indices `i`, `j`. -/
theorem pairForm_rankTwo (hΛ : ∀ i j, Λ i j = -Λ j i) {i j : ex} (hij : i ≠ j)
    (h : ∀ l, l = i ∨ l = j) (n m : ex →₀ ℕ) :
    pairForm B Λ n m = pairForm B Λ (.single i 1) (.single j 1) * (n i * m j - n j * m i) := by
  classical
  have hn (n : ex →₀ ℕ) : n = n i • .single i 1 + n j • .single j 1 := by
    ext l
    rcases h l with rfl | rfl
    · simp [Finsupp.single_eq_of_ne hij]
    · simp [Finsupp.single_eq_of_ne hij.symm]
  have h1 : pairForm B Λ (.single j 1) (.single i 1) = -pairForm B Λ (.single i 1) (.single j 1) := by
    have h2 := pairForm_self hΛ (B := B) (.single i 1 + .single j 1)
    simp only [map_add, AddMonoidHom.add_apply, pairForm_self hΛ] at h2
    linear_combination h2
  conv_lhs => rw [hn n, hn m]
  simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, pairForm_self hΛ, h1]
  simp
  ring

/-- **Two exchangeable indices.** If `Λ(B (e i), B (e j)) > 0`, the scattering series is the product
of a series in the variable `X i` alone and a series in the variable `X j` alone, in this order,
whose logarithms are those of the two incoming walls. -/
theorem eq_mul_rankTwo (hΛ : ∀ i j, Λ i j = -Λ j i) {i j : ex} (hij : i ≠ j)
    (h : ∀ l, l = i ∨ l = j) (hpos : 0 < pairForm B Λ (.single i 1) (.single j 1))
    {E : QuantumPowerSeries k v (pairForm B Λ)} (hE : IsScatteringSeries E) :
    ∃ a b, E = a * b ∧ (∀ n, coeff n a ≠ 0 → n j = 0) ∧ (∀ n, coeff n b ≠ 0 → n i = 0) ∧
      (∀ m, coeff (.single i m) (seriesLog a) = coeff (.single i m) (incomingLog v B Λ)) ∧
      ∀ m, coeff (.single j m) (seriesLog b) = coeff (.single j m) (incomingLog v B Λ) := by
  obtain ⟨_, a, _, ha, hla⟩ := hE.2 (.single i 1) (by simp)
  obtain ⟨_, b, _, hb, hlb⟩ := hE.2 (.single j 1) (by simp)
  have hform (n m : ex →₀ ℕ) : (Int.castAddHom ℝ).comp (pairForm B Λ n) m =
      pairForm B Λ (.single i 1) (.single j 1) * (n i * m j - n j * m i) := by
    simpa using congrArg (Int.cast : ℤ → ℝ) (pairForm_rankTwo hΛ hij h n m)
  obtain ⟨d, hd, hd0⟩ : ∃ d : ℝ, (pairForm B Λ (.single i 1) (.single j 1) : ℝ) = d ∧ 0 < d :=
    ⟨_, rfl, Int.cast_pos.2 hpos⟩
  rw [hd] at hform
  have hext {n : ex →₀ ℕ} (hi : n i = 0) (hj : n j = 0) : n = 0 := by
    ext l
    rcases h l with rfl | rfl <;> assumption
  have ha' (n : ex →₀ ℕ) (hn : coeff n a ≠ 0) : n j = 0 := by
    by_contra hj
    have h1 := ha.zero n (by rintro rfl; exact hj rfl) hn
    rw [hform] at h1
    simp [hd0.ne', hij.symm, hj] at h1
  have hb' (n : ex →₀ ℕ) (hn : coeff n b ≠ 0) : n i = 0 := by
    by_contra hi
    have h1 := hb.zero n (by rintro rfl; exact hi rfl) hn
    rw [hform] at h1
    simp [hd0.ne', hij, hi] at h1
  have hla' (m : ℕ) : coeff (.single i m) (seriesLog a) = coeff (.single i m) (incomingLog v B Λ) := by
    simpa using hla m
  have hlb' (m : ℕ) : coeff (.single j m) (seriesLog b) = coeff (.single j m) (incomingLog v B Λ) := by
    simpa using hlb m
  refine ⟨a, b, (existsUnique_isScatteringSeries hΛ).unique hE ⟨?_, fun n hn => ?_⟩, ha', hb', hla', hlb'⟩
  · rw [coeff_zero_mul, ha.coeff_zero.2.1, hb.coeff_zero.2.1, one_mul]
  have h1 {p : (ex →₀ ℕ) → Prop} (m : ex →₀ ℕ) (hm : m ≠ 0)
      (h1 : coeff m (1 : QuantumPowerSeries k v (pairForm B Λ)) ≠ 0) : p m :=
    absurd (coeff_one_of_ne_zero hm) h1
  have hnat {m : ℕ} (hm : m ≠ 0) : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  by_cases hj : n j = 0
  · have hi : n i ≠ 0 := fun hi => hn (hext hi hj)
    refine ⟨1, a, b, ⟨by rw [one_mul], ⟨coeff_zero_one, ha.coeff_zero.2.1, hb.coeff_zero.2.1⟩,
      h1, fun m hm hma => ?_, fun m hm hmb => ?_⟩, fun m => ?_⟩
    · simp [hform, hj, ha' m hma]
    · have hmj : m j ≠ 0 := fun h0 => hm (hext (hb' m hmb) h0)
      have := mul_pos hd0 (mul_pos (hnat hi) (hnat hmj))
      simpa [hform, hj] using this
    · have h2 : m • n = .single i (m * n i) := by
        ext l
        rcases h l with rfl | rfl
        · simp
        · simp [hj, Finsupp.single_eq_of_ne hij.symm]
      rw [h2, hla']
  · by_cases hi : n i = 0
    · refine ⟨a, b, 1, ⟨by rw [mul_one], ⟨ha.coeff_zero.2.1, hb.coeff_zero.2.1, coeff_zero_one⟩,
        fun m hm hma => ?_, fun m hm hmb => ?_, h1⟩, fun m => ?_⟩
      · have hmi : m i ≠ 0 := fun h0 => hm (hext h0 (ha' m hma))
        have := mul_pos hd0 (mul_pos (hnat hj) (hnat hmi))
        simpa [hform, hi] using this
      · simp [hform, hi, hb' m hmb]
      · have h2 : m • n = .single j (m * n j) := by
          ext l
          rcases h l with rfl | rfl
          · simp [hi, Finsupp.single_eq_of_ne hij]
          · simp
        rw [h2, hlb']
    · refine ⟨a, 1, b, ⟨by rw [mul_one], ⟨ha.coeff_zero.2.1, coeff_zero_one, hb.coeff_zero.2.1⟩,
        fun m hm hma => ?_, h1, fun m hm hmb => ?_⟩, fun m => ?_⟩
      · have hmi : m i ≠ 0 := fun h0 => hm (hext h0 (ha' m hma))
        have := mul_pos hd0 (mul_pos (hnat hj) (hnat hmi))
        simpa [hform, ha' m hma] using this
      · have hmj : m j ≠ 0 := fun h0 => hm (hext (hb' m hmb) h0)
        have := mul_pos hd0 (mul_pos (hnat hi) (hnat hmj))
        simpa [hform, hb' m hmb] using this
      · rw [seriesLog_one, map_zero]
        rcases eq_or_ne m 0 with rfl | hm
        · rw [zero_smul, coeff_zero_incomingLog]
        · exact (coeff_incomingLog_eq_zero hij (by simp [hm, hi]) (by simp [hm, hj])).symm

/-- The exchange matrix `(0, -1; 1, 0)` of type `A₂`, both indices being exchangeable. -/
def typeA₂ : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ :=
  Matrix.of fun i j => !![0, -1; 1, 0] i j

/-- In type `A₂` with the compatibility matrix `(0, 1; -1, 0)` the first variable comes first, as
`Λ(B (e 0), B (e 1)) = 1`, and both diagonal entries of `Λ * B` are `1`. -/
theorem pairForm_typeA₂ :
    pairForm typeA₂ !![0, 1; -1, 0] (.single ⟨0, Finset.mem_univ 0⟩ 1)
        (.single ⟨1, Finset.mem_univ 1⟩ 1) = 1 ∧
      ∀ j : (Finset.univ : Finset (Fin 2)), ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * typeA₂) j j = 1 := by
  constructor
  · have h (j : (Finset.univ : Finset (Fin 2))) :
        Cluster.wallExponent typeA₂ (.single j 1) = fun i => typeA₂ i j := by
      ext i
      simp [Cluster.wallExponent, Matrix.mulVec, dotProduct, Finsupp.single_apply]
    change Cluster.wallExponent typeA₂ _ ⬝ᵥ _ *ᵥ Cluster.wallExponent typeA₂ _ = 1
    rw [h, h]
    decide
  · decide

end Scattering

end Published3.QuantumCluster.ScatteringSeriesSanity
