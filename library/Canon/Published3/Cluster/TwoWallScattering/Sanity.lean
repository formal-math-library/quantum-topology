import Canon.Lemmas.Links3.Cluster.ElementaryCoefficients
import Canon.Published3.Cluster.ElementaryAutomorphism.Sanity
import Canon.Published3.Cluster.TwoWallScattering
import Canon.Published3.Cluster.WallCrossing

/-!
# Tests of the scattering of two walls

* In type `A₂` there is one ray, with the function `1 + z ^ p*(e₁ + e₂)`, to every order; without it
  the two composites do not agree to the order two.
* Two walls that commute have no rays.
* The exponents of the rays of `n₁ + n₂` add up to the number given by `d₁`, `d₂` and the pairing of
  `n₁` and `n₂`; with the two walls exchanged there are no rays that complete them.
* The factor of one entry is the wall-crossing automorphism of a wall with this function.
-/

namespace Published3.TwoWallScatteringSanity

open _root_.Cluster hiding wallAutomorphism
open Finset Published3.Cluster

section General

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} [CommRing k] [Algebra ℚ k]
  {B : Matrix ι ex ℤ}

/-- The exponent of the elementary automorphism for the function `(1 + z ^ p*(n)) ^ c`. -/
noncomputable def rate (n : ex →₀ ℕ) (c : ℕ) : ℚ := (c : ℚ) / (univ.gcd ⇑n : ℕ)

theorem powerProduct_concat (l : List ((ex →₀ ℕ) × ℕ)) (n : ex →₀ ℕ) (c : ℕ) :
    powerProduct k B (l ++ [(n, c)]) =
      crossingComp B (elementaryAutomorphism k n (rate n c)) (powerProduct k B l) := by
  simp [powerProduct, rate]

theorem powerProduct_singleton (n : ex →₀ ℕ) (c : ℕ) :
    powerProduct k B [(n, c)] = elementaryAutomorphism k n (rate n c) := by
  have h := powerProduct_concat (k := k) (B := B) [] n c
  rw [List.nil_append] at h
  rw [h]
  exact crossingComp_one_right _

/-- The pairing of `n₁` and `n₂`. -/
noncomputable def pairing (B : Matrix ι ex ℤ) (n₁ n₂ : ex →₀ ℕ) : ℤ :=
  wallHeight n₂ (wallExponent B n₁)

omit [DecidableEq ι] in
theorem wallHeight_add_left (n n' : ex →₀ ℕ) (m : ι → ℤ) :
    wallHeight (n + n') m = wallHeight n m + wallHeight n' m := by
  simp only [wallHeight, dotProduct_wallNormal_eq, Finsupp.add_apply, Nat.cast_add, mul_add,
    sum_add_distrib]

omit [DecidableEq ι] in
theorem wallHeight_add_right (n : ex →₀ ℕ) (m m' : ι → ℤ) :
    wallHeight n (m + m') = wallHeight n m + wallHeight n m' := by
  simp [wallHeight, add_dotProduct]

omit [DecidableEq ι] in
theorem pairing_comm (hB : ∀ i j : ex, B i j = -B j i) (n₁ n₂ : ex →₀ ℕ) :
    pairing B n₂ n₁ = -pairing B n₁ n₂ := by
  have h (n : ex →₀ ℕ) : wallHeight n (wallExponent B n) = 0 :=
    wallExponent_dotProduct_wallNormal hB n
  have h12 := h (n₁ + n₂)
  rw [wallExponent_add, wallHeight_add_right, wallHeight_add_left, wallHeight_add_left, h, h] at h12
  rw [pairing, pairing]
  linarith

theorem coeff_zero_powerProduct (l : List ((ex →₀ ℕ) × ℕ)) (m : ι → ℤ) :
    MvPowerSeries.coeff 0 (powerProduct k B l m) = 1 := by
  induction l using List.reverseRecOn with
  | nil => exact MvPowerSeries.coeff_zero_one
  | append_singleton l x ih =>
    obtain ⟨n, c⟩ := x
    rw [powerProduct_concat, coeff_crossingComp, Finsupp.antidiagonal_zero, sum_singleton, ih,
      coeff_zero_elementaryAutomorphism, one_mul]

/-- The sum of the exponents of the rays of `n₁ + n₂`. -/
def firstExponent (l : List (ℕ × ℕ × ℕ)) : ℕ :=
  (l.map fun x => if x.1 = 1 ∧ x.2.1 = 1 then x.2.2 else 0).sum

variable {n₁ n₂ : ex →₀ ℕ}

/-- The coefficients at `n₂` and at `n₁ + n₂` after the second wall and the rays. -/
theorem coeff_rays (h₁ : ¬ n₁ ≤ n₂) (h₂ : ¬ n₂ ≤ n₁) (d₂ : ℕ) (m : ι → ℤ)
    (l : List (ℕ × ℕ × ℕ)) (hl : ∀ x ∈ l, 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2) :
    MvPowerSeries.coeff n₂ (powerProduct k B
        ((n₂, d₂) :: l.map fun x => (x.1 • n₁ + x.2.1 • n₂, x.2.2)) m) =
      algebraMap ℚ k (rate n₂ d₂ * wallHeight n₂ m) ∧
    MvPowerSeries.coeff (n₁ + n₂) (powerProduct k B
        ((n₂, d₂) :: l.map fun x => (x.1 • n₁ + x.2.1 • n₂, x.2.2)) m) =
      algebraMap ℚ k (rate (n₁ + n₂) (firstExponent l) * wallHeight (n₁ + n₂) m) := by
  have hn₁ : n₁ ≠ 0 := fun h => h₁ (h ▸ bot_le)
  have hn₂ : n₂ ≠ 0 := fun h => h₂ (h ▸ bot_le)
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, powerProduct_singleton, coeff_elementaryAutomorphism_self hn₂]
    refine ⟨rfl, ?_⟩
    rw [coeff_elementaryAutomorphism_eq_zero]
    · simp [firstExponent, rate]
    · rintro (_ | j) hj
      · rw [zero_smul] at hj
        exact hn₁ (add_eq_zero.1 hj).1
      · rw [succ_nsmul] at hj
        have h := add_right_cancel hj
        obtain rfl | j := j
        · exact hn₁ (h.trans (zero_smul _ _))
        · rw [succ_nsmul] at h
          exact h₂ (h ▸ le_add_left le_rfl)
  | append_singleton l x ih =>
    obtain ⟨h3, h4⟩ := ih fun y hy => hl y (List.mem_append_left _ hy)
    obtain ⟨ha, hb, hc⟩ := hl x (by simp)
    obtain ⟨a, b, c⟩ := x
    simp only at ha hb hc
    rw [List.map_append, ← List.cons_append, List.map_singleton, powerProduct_concat]
    have hle : n₁ + n₂ ≤ a • n₁ + b • n₂ :=
      add_le_add (le_self_nsmul bot_le ha.ne') (le_self_nsmul bot_le hb.ne')
    constructor
    · rw [coeff_crossingComp_elementary_of_not_le, h3]
      exact fun h => h₁ ((le_add_right le_rfl).trans (hle.trans h))
    · by_cases hab : a = 1 ∧ b = 1
      · obtain ⟨rfl, rfl⟩ := hab
        have h0 : ¬ n₁ + n₂ ≤ 0 := fun h => hn₁ (add_eq_zero.1 (le_bot_iff.1 h)).1
        rw [one_smul, one_smul, coeff_crossingComp_elementary_of_le _ (zero_add _) h0, h4,
          coeff_zero_powerProduct, one_mul, ← map_add, wallExponent_zero, add_zero, ← add_mul]
        simp [firstExponent, rate, add_div]
      · rw [coeff_crossingComp_elementary_of_not_le, h4]
        · simp [firstExponent, hab]
        · intro h
          obtain h2 | h2 : 2 ≤ a ∨ 2 ≤ b := by omega
          · refine hn₁ (le_bot_iff.1 (le_of_add_le_add_right (a := n₁ + n₂) ?_))
            refine le_trans ?_ (h.trans_eq (zero_add _).symm)
            rw [← add_assoc, ← two_nsmul]
            exact add_le_add (nsmul_le_nsmul_left bot_le h2) (le_self_nsmul bot_le hb.ne')
          · refine hn₂ (le_bot_iff.1 (le_of_add_le_add_right (a := n₁ + n₂) ?_))
            refine le_trans ?_ (h.trans_eq (zero_add _).symm)
            rw [add_left_comm, ← two_nsmul]
            exact add_le_add (le_self_nsmul bot_le ha.ne') (nsmul_le_nsmul_left bot_le h2)

omit [DecidableEq ι] in
/-- An element of `N⁺` is not orthogonal to every exponent. -/
theorem exists_wallHeight_ne_zero {n : ex →₀ ℕ} (hn : n ≠ 0) : ∃ m : ι → ℤ, wallHeight n m ≠ 0 := by
  refine ⟨wallNormal n, fun h => hn ?_⟩
  rw [wallHeight, dotProduct_wallNormal_eq, sum_eq_zero_iff_of_nonneg] at h
  · ext j
    have hj := h j (mem_univ j)
    rw [wallNormal_coe, mul_self_eq_zero] at hj
    exact_mod_cast hj
  · intro j _
    rw [wallNormal_coe]
    exact mul_self_nonneg _

/-- **The first rays.** The exponents of the rays of `n₁ + n₂` are determined by those of the two
walls and the pairing of `n₁` and `n₂`. -/
theorem rate_firstExponent [Nontrivial k] (hB : ∀ i j : ex, B i j = -B j i) (h₁ : ¬ n₁ ≤ n₂)
    (h₂ : ¬ n₂ ≤ n₁) {d₁ d₂ N : ℕ} (hN : (n₁ + n₂).degree ≤ N) {l : List (ℕ × ℕ × ℕ)}
    (h : IsTwoWallScattering k B n₁ n₂ d₁ d₂ N l) :
    rate (n₁ + n₂) (firstExponent l) = rate n₁ d₁ * rate n₂ d₂ * pairing B n₁ n₂ := by
  have hn₁ : n₁ ≠ 0 := fun h => h₁ (h ▸ bot_le)
  have hn₂ : n₂ ≠ 0 := fun h => h₂ (h ▸ bot_le)
  obtain ⟨m, hm⟩ := exists_wallHeight_ne_zero (n := n₁ + n₂) fun h => hn₁ (add_eq_zero.1 h).1
  obtain ⟨h3, h4⟩ := coeff_rays (k := k) (B := B) h₁ h₂ d₂ m l h.pos
  have h5 : MvPowerSeries.coeff (n₁ + n₂)
      (elementaryAutomorphism k n₁ (rate n₁ d₁) m) = 0 := by
    refine coeff_elementaryAutomorphism_eq_zero ?_ _ _
    rintro (_ | _ | j) hj
    · rw [zero_smul] at hj
      exact hn₁ (add_eq_zero.1 hj).1
    · rw [zero_add, one_smul] at hj
      exact hn₂ (add_eq_left.1 hj)
    · rw [succ_nsmul'] at hj
      refine h₁ (add_left_cancel hj ▸ ?_)
      rw [succ_nsmul]
      exact le_add_left le_rfl
  have key := h.coeff_eq m (n₁ + n₂) hN
  rw [show [(n₁, d₁), (n₂, d₂)] = [(n₁, d₁)] ++ [(n₂, d₂)] from rfl, powerProduct_concat,
    powerProduct_concat, powerProduct_singleton, coeff_crossingComp_elementary_of_le _ rfl h₂, h5,
    coeff_elementaryAutomorphism_self hn₁, coeff_crossingComp_elementary_of_le _ (add_comm _ _) h₁,
    h3, h4, zero_add, ← map_mul, ← map_mul, ← map_add] at key
  have key' := (algebraMap ℚ k).injective key
  have h6 := pairing_comm hB n₁ n₂
  rw [pairing] at h6
  rw [wallHeight_add_right, wallHeight_add_right, h6, wallHeight_add_left] at key'
  rw [wallHeight_add_left] at hm
  have hm' : ((wallHeight n₁ m : ℚ) + wallHeight n₂ m) ≠ 0 := by exact_mod_cast hm
  apply mul_right_cancel₀ hm'
  change _ = _ * ((wallHeight n₂ (wallExponent B n₁) : ℤ) : ℚ) * _
  simp only [pairing] at key'
  push_cast at key'
  linear_combination -key'

/-- Two walls that commute have no rays. -/
theorem isTwoWallScattering_zero (n₁ n₂ : ex →₀ ℕ) (d₁ d₂ N : ℕ) :
    IsTwoWallScattering k (0 : Matrix ι ex ℤ) n₁ n₂ d₁ d₂ N [] where
  pos := by simp
  pairwise_slope := List.Pairwise.nil
  coeff_eq m ν _ := by
    have h (Θ Θ' : (ι → ℤ) → MvPowerSeries ex k) :
        crossingComp (0 : Matrix ι ex ℤ) Θ Θ' m = Θ' m * Θ m := by
      ext ν
      rw [coeff_crossingComp, MvPowerSeries.coeff_mul]
      refine sum_congr rfl fun p _ => ?_
      rw [wallExponent, Matrix.zero_mulVec, add_zero]
    rw [show [(n₁, d₁), (n₂, d₂)] = [(n₁, d₁)] ++ [(n₂, d₂)] from rfl, powerProduct_concat,
      List.map_nil, powerProduct_concat, h, h, powerProduct_singleton, powerProduct_singleton,
      mul_comm]

omit [Fintype ι] [Algebra ℚ k] in
/-- The coefficients of a series in the monomial of exponent `p*(n)`. -/
theorem coeff_subst_monomial {n : ex →₀ ℕ} (hn : n ≠ 0) (f : PowerSeries k) :
    (∀ j : ℕ, MvPowerSeries.coeff (j • n) (f.subst (MvPowerSeries.monomial n (1 : k))) =
        PowerSeries.coeff j f) ∧
      ∀ ν, (∀ j : ℕ, ν ≠ j • n) →
        MvPowerSeries.coeff ν (f.subst (MvPowerSeries.monomial n (1 : k))) = 0 := by
  classical
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hn
  constructor
  · intro j
    rw [PowerSeries.coeff_subst (.monomial hn 1), finsum_eq_single _ j]
    · rw [MvPowerSeries.monomial_pow, one_pow, MvPowerSeries.coeff_monomial_same, smul_eq_mul,
        mul_one]
    · intro i hi
      rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
      exact fun h =>
        hi (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ha) (DFunLike.congr_fun h a)).symm
  · intro ν hν
    rw [PowerSeries.coeff_subst (.monomial hn 1), finsum_eq_zero_of_forall_eq_zero]
    intro i
    rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial, if_neg (hν i), smul_zero]

/-- The series by which a wall with the function `(1 + X ^ g) ^ c` multiplies a monomial of height
`s`, for a path to the negative side. -/
theorem crossingSeries_power {g : ℕ} (hg : g ≠ 0) (c : ℕ) (s : ℤ) :
    crossingSeries (1 : kˣ) ((1 + PowerSeries.X ^ g) ^ c) s (-1) =
      (PowerSeries.binomialSeries k ((c : ℚ) * (s : ℚ))).subst
        (PowerSeries.X ^ g : PowerSeries k) := by
  have hX : PowerSeries.HasSubst (PowerSeries.X ^ g : PowerSeries k) := .X_pow hg
  have h1 (c : ℚ) (s : ℕ) : PowerSeries.binomialSeries k c ^ s =
      PowerSeries.binomialSeries k (c * s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, PowerSeries.binomialSeries_add]
  have h2 : (1 + PowerSeries.X ^ g : PowerSeries k) ^ c =
      PowerSeries.substAlgHom hX (PowerSeries.binomialSeries k (c : ℚ)) := by
    rw [PowerSeries.binomialSeries_nat, map_pow, map_add, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hX]
  rw [← PowerSeries.coe_substAlgHom hX]
  obtain hs | hs := le_or_gt 0 s
  · have h3 : ((s.natAbs : ℕ) : ℚ) = s := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hs]
    rw [ConsistentSanity.crossingSeries_of_ne, ConsistentSanity.wallFactor_one_units, h2, ← map_pow,
      h1, h3]
    intro h
    have h3 := sign_eq_neg_one_iff.1 h.symm
    omega
  · have h := ConsistentSanity.crossingSeries_sign_mul_wallFactor (1 : kˣ)
      (f := (1 + PowerSeries.X ^ g) ^ c) (by simp [hg]) s
    rw [sign_neg hs, ConsistentSanity.wallFactor_one_units, h2, ← map_pow, h1] at h
    have h4 : (s : ℚ) + (s.natAbs : ℕ) = 0 := by
      rw [← Int.cast_natCast (R := ℚ) s.natAbs, Int.ofNat_natAbs_of_nonpos hs.le, Int.cast_neg,
        add_neg_cancel]
    have h3 : PowerSeries.substAlgHom hX (PowerSeries.binomialSeries k ((c : ℚ) * (s : ℚ))) *
        PowerSeries.substAlgHom hX (PowerSeries.binomialSeries k ((c : ℚ) * (s.natAbs : ℕ))) =
          1 := by
      rw [← map_mul, ← PowerSeries.binomialSeries_add, ← mul_add, h4, mul_zero,
        PowerSeries.binomialSeries_zero, map_one]
    rw [h2]
    exact left_inv_eq_right_inv h ((mul_comm _ _).trans h3)

omit [DecidableEq ι] [Fintype ι] in
theorem gcd_nsmul {n : ex →₀ ℕ} (h : univ.gcd ⇑n = 1) (g : ℕ) : univ.gcd ⇑(g • n) = g := by
  rw [Finsupp.coe_smul]
  exact (gcd_mul_left (s := univ) (f := n)).trans (by rw [h]; simp)

omit [DecidableEq ι] in
theorem wallHeight_nsmul (g : ℕ) (n : ex →₀ ℕ) (m : ι → ℤ) :
    wallHeight (g • n) m = g * wallHeight n m := by
  simp only [wallHeight, dotProduct_wallNormal_eq, Finsupp.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by push_cast; ring

/-- **The factor of one entry** `(n, c)` is the wall-crossing automorphism of a wall in `n^⊥` with
the function `(1 + z ^ p*(n)) ^ c`, also when `n` is not primitive. -/
theorem wallAutomorphism_eq (W : Wall B k) {g : ℕ} (hg : g ≠ 0) (c : ℕ)
    (hW : W.series = (1 + PowerSeries.X ^ g) ^ c) :
    wallAutomorphism W 1 (-1) = powerProduct k B [(g • W.normal, c)] := by
  have hn := W.normal_ne_zero'
  funext m
  rw [powerProduct_singleton, elementaryAutomorphism, if_neg (smul_ne_zero hg hn), rate,
    gcd_nsmul W.normal_primitive]
  have hh : (c : ℚ) / g * wallHeight (g • W.normal) m = c * wallHeight W.normal m := by
    rw [wallHeight_nsmul]
    have hg' : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hg
    push_cast
    field_simp
  have hsub : MvPowerSeries.monomial (g • W.normal) (1 : k) =
      (PowerSeries.X ^ g : PowerSeries k).subst (MvPowerSeries.monomial W.normal (1 : k)) := by
    rw [← PowerSeries.coe_substAlgHom (.monomial hn 1), map_pow, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X (.monomial hn 1), MvPowerSeries.monomial_pow, one_pow]
  rw [hh, hsub, ← PowerSeries.subst_comp_subst_apply (.X_pow hg) (.monomial hn 1),
    ← crossingSeries_power hg, ← hW]
  ext ν
  by_cases hν : ∃ j : ℕ, ν = j • W.normal
  · obtain ⟨j, rfl⟩ := hν
    rw [(coeff_subst_monomial hn _).1, wallAutomorphism, W.coeff_crossing_nsmul, one_zpow,
      Units.val_one, one_mul]
  · push Not at hν
    rw [(coeff_subst_monomial hn _).2 ν hν, wallAutomorphism, W.coeff_crossing_eq_zero _ _ _ hν]

end General

section TypeA2

theorem rate_one {n : (univ : Finset (Fin 2)) →₀ ℕ} (i : (univ : Finset (Fin 2))) (h : n i = 1) :
    rate n 1 = 1 := by
  have h1 : univ.gcd ⇑n = 1 := Nat.dvd_one.1 (h ▸ gcd_dvd (mem_univ i))
  rw [rate, h1, Nat.cast_one, div_one]

/-- An integral exponent may be read as a rational one. -/
theorem elementaryAutomorphism_one (n : (univ : Finset (Fin 2)) →₀ ℕ) :
    elementaryAutomorphism ℚ n (1 : ℚ) = elementaryAutomorphism (ι := Fin 2) ℚ n (1 : ℤ) := by
  funext m
  rw [elementaryAutomorphism, elementaryAutomorphism]
  congr 2
  ext j
  rw [PowerSeries.binomialSeries_coeff, PowerSeries.binomialSeries_coeff, one_mul, one_mul,
    ← eq_intCast (Int.castRingHom ℚ), ← Ring.map_choose]
  simp

/-- In type `A₂` there is one ray. -/
theorem isTwoWallScattering_a2 (N : ℕ) :
    IsTwoWallScattering ℚ lineB lineNormal secondLineNormal 1 1 N [(1, 1, 1)] where
  pos := by simp
  pairwise_slope := List.pairwise_singleton _ _
  coeff_eq m ν _ := by
    have h0 : rate lineNormal 1 = 1 := rate_one ⟨0, mem_univ 0⟩ (by simp [lineNormal])
    have h1 : rate secondLineNormal 1 = 1 := rate_one ⟨1, mem_univ 1⟩ (by simp [secondLineNormal])
    have h01 : rate (lineNormal + secondLineNormal) 1 = 1 :=
      rate_one ⟨0, mem_univ 0⟩ (by simp [lineNormal, secondLineNormal])
    have h := ElementaryAutomorphism.Sanity.a2_pentagon
    rw [List.map_singleton, one_smul, one_smul,
      show [(lineNormal, 1), (secondLineNormal, 1)] =
        [(lineNormal, 1)] ++ [(secondLineNormal, 1)] from rfl,
      show [(secondLineNormal, 1), (lineNormal + secondLineNormal, 1)] =
        [(secondLineNormal, 1)] ++ [(lineNormal + secondLineNormal, 1)] from rfl,
      powerProduct_concat, powerProduct_concat, powerProduct_concat, powerProduct_singleton,
      powerProduct_singleton, h0, h1, h01, elementaryAutomorphism_one, elementaryAutomorphism_one,
      elementaryAutomorphism_one]
    exact congrArg (fun Θ => MvPowerSeries.coeff ν (Θ m)) h.symm

theorem lineB_skew : ∀ i j : (univ : Finset (Fin 2)), lineB i j = -lineB j i := lineWall.skew

theorem pairing_lineB : pairing lineB lineNormal secondLineNormal = 1 := by
  rw [pairing, wallHeight_secondLineNormal]
  simp [wallExponent, Matrix.mulVec, dotProduct, lineB, lineNormal]

theorem not_le_lineNormal : ¬ secondLineNormal ≤ lineNormal := fun h => by
  have := h ⟨1, mem_univ 1⟩
  simp [lineNormal, secondLineNormal] at this

theorem not_le_secondLineNormal : ¬ lineNormal ≤ secondLineNormal := fun h => by
  have := h ⟨0, mem_univ 0⟩
  simp [lineNormal, secondLineNormal] at this

theorem degree_add : (lineNormal + secondLineNormal).degree = 2 := by
  simp [lineNormal, secondLineNormal]

/-- In type `A₂` the exponents of the rays of `e₁ + e₂` add up to `d₁ d₂`. -/
theorem firstExponent_a2 {d₁ d₂ N : ℕ} (hN : 2 ≤ N) {l : List (ℕ × ℕ × ℕ)}
    (h : IsTwoWallScattering ℚ lineB lineNormal secondLineNormal d₁ d₂ N l) :
    firstExponent l = d₁ * d₂ := by
  have h1 := rate_firstExponent lineB_skew not_le_secondLineNormal not_le_lineNormal
    (degree_add.trans_le hN) h
  have hr (n : (univ : Finset (Fin 2)) →₀ ℕ) (i : (univ : Finset (Fin 2))) (hi : n i = 1) (c : ℕ) :
      rate n c = c := by
    have h1 : univ.gcd ⇑n = 1 := Nat.dvd_one.1 (hi ▸ gcd_dvd (mem_univ i))
    rw [rate, h1, Nat.cast_one, div_one]
  rw [pairing_lineB, hr _ ⟨0, mem_univ 0⟩ (by simp [lineNormal, secondLineNormal]),
    hr _ ⟨0, mem_univ 0⟩ (by simp [lineNormal]), hr _ ⟨1, mem_univ 1⟩ (by simp [secondLineNormal]),
    Int.cast_one, mul_one] at h1
  exact_mod_cast h1

/-- Without the ray the two composites do not agree to the order two. -/
theorem not_isTwoWallScattering_nil :
    ¬ IsTwoWallScattering ℚ lineB lineNormal secondLineNormal 1 1 2 [] := fun h =>
  zero_ne_one (firstExponent_a2 le_rfl h)

/-- With the two walls exchanged, no rays complete them. -/
theorem not_isTwoWallScattering_swap (l : List (ℕ × ℕ × ℕ)) :
    ¬ IsTwoWallScattering ℚ lineB secondLineNormal lineNormal 1 1 2 l := fun h => by
  have h1 := rate_firstExponent lineB_skew not_le_lineNormal not_le_secondLineNormal
    (by rw [add_comm, degree_add]) h
  rw [pairing_comm lineB_skew, pairing_lineB, rate_one ⟨1, mem_univ 1⟩ (by simp [secondLineNormal]),
    rate_one ⟨0, mem_univ 0⟩ (by simp [lineNormal])] at h1
  have h2 : 0 ≤ rate (secondLineNormal + lineNormal) (firstExponent l) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [h1] at h2
  norm_num at h2

/-- Rays by increasing slope are in the wrong order. -/
theorem not_isTwoWallScattering_increasing :
    ¬ IsTwoWallScattering ℚ lineB lineNormal secondLineNormal 1 1 0 [(1, 1, 1), (1, 2, 1)] :=
  fun h => by simpa using h.pairwise_slope

/-- A wall of the first kind is not a ray. -/
theorem not_isTwoWallScattering_axis :
    ¬ IsTwoWallScattering ℚ lineB lineNormal secondLineNormal 1 1 0 [(1, 0, 1)] :=
  fun h => by simpa using h.pos

/-- The function `1 + z ^ p*(2 e₁)` multiplies `z ^ (1, 0)` by itself. -/
theorem coeff_powerProduct_two :
    MvPowerSeries.coeff (2 • lineNormal)
      (powerProduct ℚ lineB [(2 • lineNormal, 1)] ![1, 0]) = 1 := by
  rw [powerProduct_singleton, coeff_elementaryAutomorphism_self
    (smul_ne_zero two_ne_zero lineNormal_ne_zero), rate,
    gcd_nsmul (n := lineNormal) lineWall.normal_primitive, wallHeight_nsmul, wallHeight_lineNormal]
  norm_num

end TypeA2

end Published3.TwoWallScatteringSanity
