/-
The summands of a q-Pochhammer sum at a cusp.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.RealBound
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Phase

/-!
# The summands at a cusp

By the reciprocity of the q-Pochhammer products a summand at the root of order `N = q M` of a
cusp is a product of symbols at `exp (-2 π i x)` times exponentials of the sums over
progressions.  At an index in the box `K` at which no symbol leaves `[0, 1)` this product is the
summand in the index `K`, so the summand is the product of that one and of the exponential of a
function of `λ = k / M - K` and of the residues of `σ = k - e K` modulo `c`.

## Main definitions

* `VolumeConjecture.ModularityAux.termResidue`: the residue of a symbol.
* `VolumeConjecture.ModularityAux.splitExponent`: the exponent of the splitting.

## Main results

* `VolumeConjecture.ModularityAux.exp_splitExponent_congr`: it depends on `σ` modulo `c` alone.
* `VolumeConjecture.ModularityAux.summandAt_cusp`: the summand in range.
* `VolumeConjecture.ModularityAux.norm_summandAt_cusp`: the norm of every summand.
* `VolumeConjecture.ModularityAux.norm_summandAt_cusp_le`: its bound for bounded denominators.
-/

noncomputable section

open Complex Finset VolumeConjecture.Expansion
open scoped Real

open Canon (qPochhammer)

namespace VolumeConjecture.ModularityAux

variable {n : ℕ}

/-- The residue of a symbol at the residues `σ` of the indices. -/
def termResidue (T : DilogTerm n) (e : ℤ) (σ : Fin n → ℤ) : ℤ :=
  ∑ i, T.coeff i * σ i + T.offset * (1 - e)

/-- The exponent of the splitting at `σ` and `λ`. -/
def splitExponent (D : DilogData n) (a : ℤ) (c : ℕ) (e : ℤ) (M : ℝ) (σ : Fin n → ℤ)
    (lam : Fin n → ℂ) : ℂ :=
  -∑ j, ((D.term j).sign : ℂ) *
      (progressionDilog c e M (termResidue (D.term j) e σ)
        ((D.term j).arg lam + (D.term j).offset / M) - progressionDilog c e M 0 0) +
    2 * π * I * ((M / c) * (quadForm D lam + linNForm D lam) + linForm D lam / c +
      phaseConst D a c σ)

/-- The sums over progressions depend on the residue modulo `c` alone. -/
theorem progressionDilog_congr {c : ℕ} (e : ℤ) (M : ℝ) {σ σ' : ℤ} (h : σ ≡ σ' [ZMOD c])
    (lam : ℂ) : progressionDilog c e M σ lam = progressionDilog c e M σ' lam := by
  refine sum_congr rfl fun g _ => ?_
  simp only [endpointShift]
  rw [Int.ModEq.add_right ((e : ℤ) * g) h]

variable {D : DilogData n} {a b e : ℤ} {c : ℕ}

/-- The exponential of the exponent depends on `σ` modulo `c` alone. -/
theorem exp_splitExponent_congr (hD : IsSplittable D) (hc : 0 < c) (hdet : a * e - b * c = 1)
    (M : ℝ) {σ σ' : Fin n → ℤ} (h : ∀ i, σ i ≡ σ' i [ZMOD c]) (lam : Fin n → ℂ) :
    exp (splitExponent D a c e M σ lam) = exp (splitExponent D a c e M σ' lam) := by
  choose u hu using fun i => (Int.modEq_iff_dvd.1 (h i))
  have hσ' : σ' = fun i => σ i + c * u i := funext fun i => by linarith [hu i]
  obtain ⟨R, hR⟩ := hD.exists_phaseConst_add_mul hc
    (a := a) ⟨e, -b, by linear_combination hdet⟩ σ u
  have hres : ∀ j, progressionDilog c e M (termResidue (D.term j) e σ') =
      progressionDilog c e M (termResidue (D.term j) e σ) := fun j => funext fun z =>
    progressionDilog_congr e M (Int.ModEq.add_right _ (Int.modEq_iff_dvd.2 <| by
      rw [← sum_sub_distrib]
      exact dvd_sum fun i _ => mul_sub (_ : ℤ) _ _ ▸ (Int.modEq_iff_dvd.1 (h i).symm).mul_left _)) z
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨-R, ?_⟩
  simp only [splitExponent, hres]
  rw [hσ', hR]
  push_cast
  ring

variable {x M : ℝ} {q N : ℕ}

/-- A symbol at the root of a cusp. -/
theorem qPochhammer_cusp (hc : 0 < c) (hdet : a * e - b * c = 1) (hMx : M = c * x + e)
    (hM : 1 ≤ M) (hω : IsPrimitiveRoot (cuspRoot a c M) N) {r : ℕ} (hr : r < N) :
    qPochhammer (cuspRoot a c M) r =
      qPochhammer (exp (-(2 * π * I * x))) ⌊(r : ℝ) / M⌋₊ *
        exp (progressionDilog c e M 0 0 - progressionDilog c e M (r - e * ⌊(r : ℝ) / M⌋₊)
          (((r : ℝ) / M - ⌊(r : ℝ) / M⌋₊ : ℝ) : ℂ)) := by
  rw [exp_sub, ← mul_div_assoc, eq_div_iff (exp_ne_zero _)]
  exact qPochhammer_mul_exp_progressionDilog hc hdet hMx hM fun j hj h =>
    Nat.not_dvd_of_pos_of_lt (mem_Icc.1 hj).1 ((mem_Icc.1 hj).2.trans_lt hr)
      ((hω.pow_eq_one_iff_dvd j).1 h)

/-- The level index of a symbol in units of `M`. -/
theorem index_div_eq (T : DilogTerm n) (hN : (N : ℝ) = q * M) (hM : M ≠ 0) (K σ : Fin n → ℤ) :
    (T.index N (fun i => σ i + e * K i) : ℝ) / M =
      T.index q K + (T.realArg (boxCoord e M K σ) + T.offset / M) - T.atN - T.offset := by
  have h : ∀ i, boxCoord e M K σ i = ((σ i + e * K i : ℤ) : ℝ) / M - K i := fun i => rfl
  simp only [DilogTerm.index, DilogTerm.realArg, h]
  push_cast
  rw [hN]
  simp only [mul_sub, sum_sub_distrib, add_div, sum_div, mul_div_assoc]
  field_simp
  ring

/-- **A summand at a cusp in range** is the summand of the box times the exponential. -/
theorem summandAt_cusp (hD : IsSplittable D) (hc : 0 < c) (hdet : a * e - b * c = 1)
    (hMx : M = c * x + e) (hM : 1 ≤ M) (hN : (N : ℝ) = q * M)
    (hdvd : (c : ℤ) ∣ N - e * q) (hω : IsPrimitiveRoot (cuspRoot a c M) N) {K σ : Fin n → ℤ}
    (hk : (fun i => σ i + e * K i) ∈ D.indices N)
    (hK : ∀ j, 0 ≤ (D.term j).index q K)
    (hrange : ∀ j, (D.term j).realArg (boxCoord e M K σ) + (D.term j).offset / M ∈
      Set.Ico (0 : ℝ) 1) :
    summandAt D N (fun i => σ i + e * K i) (cuspRoot a c M) =
      summandAt D q K (exp (-(2 * π * I * x))) *
        exp (splitExponent D a c e M σ fun i => (boxCoord e M K σ i : ℂ)) := by
  have hM0 : M ≠ 0 := (one_pos.trans_le hM).ne'
  have hterm : ∀ j,
      qPochhammer (cuspRoot a c M) ((D.term j).index N fun i => σ i + e * K i).toNat ^
          (D.term j).sign =
        qPochhammer (exp (-(2 * π * I * x))) ((D.term j).index q K).toNat ^ (D.term j).sign *
          exp (-(((D.term j).sign : ℂ) * (progressionDilog c e M (termResidue (D.term j) e σ)
            ((D.term j).arg (fun i => (boxCoord e M K σ i : ℂ)) + (D.term j).offset / M) -
              progressionDilog c e M 0 0))) := fun j => by
    obtain ⟨h0, h1⟩ := (mem_filter.1 hk).2 j
    set T := D.term j
    set r := (T.index N fun i => σ i + e * K i).toNat with hr
    have hrz : (r : ℤ) = T.index N fun i => σ i + e * K i := Int.toNat_of_nonneg h0
    set L := (T.index q K).toNat with hL
    have hLz : (L : ℤ) = T.index q K := Int.toNat_of_nonneg (hK j)
    have hoff : T.offset = -T.atN := hD.offset_eq j
    have hdiv : (r : ℝ) / M = L + (T.realArg (boxCoord e M K σ) + T.offset / M) := by
      rw [show (r : ℝ) = ((r : ℤ) : ℝ) by norm_num, hrz, index_div_eq T hN hM0, ← hLz, hoff]
      push_cast
      ring
    obtain ⟨hl0, hl1⟩ := hrange j
    have hfloor : ⌊(r : ℝ) / M⌋₊ = L := by
      rw [Nat.floor_eq_iff (by positivity), hdiv]
      exact ⟨by linarith, by linarith⟩
    have harg : T.arg (fun i => (boxCoord e M K σ i : ℂ)) + T.offset / M =
        ((T.realArg (boxCoord e M K σ) + T.offset / M : ℝ) : ℂ) := by
      simp [DilogTerm.arg, DilogTerm.realArg]
    have hres : (r : ℤ) - e * (L : ℤ) ≡ termResidue T e σ [ZMOD c] := by
      rw [hrz, hLz, Int.modEq_comm, Int.modEq_iff_dvd]
      have hsum : ∑ i, T.coeff i * (σ i + e * K i) =
          ∑ i, T.coeff i * σ i + e * ∑ i, T.coeff i * K i := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      refine (congrArg _ ?_).mpr (hdvd.mul_left T.atN)
      simp only [DilogTerm.index, termResidue, hsum]
      ring
    have hlam : (r : ℝ) / M - (L : ℝ) = T.realArg (boxCoord e M K σ) + T.offset / M := by
      rw [hdiv]; ring
    rw [qPochhammer_cusp hc hdet hMx hM hω (r := r) (by omega), hfloor, mul_zpow, ← exp_int_mul,
      harg, hlam, progressionDilog_congr e M hres]
    congr 2
    ring
  rw [summandAt, prod_congr rfl fun j _ => hterm j, prod_mul_distrib, ← exp_sum,
    hD.phase_cusp hc hdet hMx hM0 K σ, summandAt, splitExponent, exp_add, ← sum_neg_distrib]
  ring

/-- The norm of a summand at a cusp. -/
theorem norm_summandAt_cusp (hc : 0 < c) (hdet : a * e - b * c = 1) (hMx : M = c * x + e)
    (hM : 1 ≤ M) (hω : IsPrimitiveRoot (cuspRoot a c M) N) (hN : 0 < N) {k : Fin n → ℤ}
    (hk : k ∈ D.indices N) :
    ‖summandAt D N k (cuspRoot a c M)‖ =
      (∏ j, ‖qPochhammer (exp (-(2 * π * I * x)))
          ⌊(((D.term j).index N k : ℤ) : ℝ) / M⌋₊‖ ^ (D.term j).sign) *
        Real.exp (∑ j, ((D.term j).sign : ℝ) * (progressionDilog c e M 0 0 -
          progressionDilog c e M
            ((D.term j).index N k - e * ⌊(((D.term j).index N k : ℤ) : ℝ) / M⌋₊)
            ((((((D.term j).index N k : ℤ) : ℝ) / M -
              ⌊(((D.term j).index N k : ℤ) : ℝ) / M⌋₊) : ℝ) : ℂ)).re) := by
  have hone : ‖cuspRoot a c M‖ = 1 := hω.norm'_eq_one hN.ne'
  simp only [summandAt, norm_mul, norm_zpow, norm_neg, norm_one, hone, one_zpow, mul_one,
    norm_prod]
  rw [Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  obtain ⟨h0, h1⟩ := (mem_filter.1 hk).2 j
  have hrz : (((D.term j).index N k).toNat : ℤ) = (D.term j).index N k := Int.toNat_of_nonneg h0
  have hrR : ((((D.term j).index N k).toNat : ℕ) : ℝ) = (((D.term j).index N k : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, hrz]
  rw [qPochhammer_cusp hc hdet hMx hM hω (r := ((D.term j).index N k).toNat) (by omega), hrR,
    hrz, norm_mul, norm_exp, mul_zpow, ← Real.rpow_intCast (Real.exp _), ← Real.exp_mul, mul_comm
      (_ : ℝ) ((D.term j).sign : ℝ)]

/-- A symbol below the order of a root of unity has bounded powers. -/
theorem norm_qPochhammer_zpow_le {z : ℂ} (hz : IsPrimitiveRoot z q) {L : ℕ} (hL : L < q) (s : ℤ) :
    ‖qPochhammer z L‖ ^ s ≤ 2 ^ (q * s.natAbs) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hle : ∀ S : Finset ℕ, ∏ i ∈ S, ‖1 - z ^ (i + 1)‖ ≤ 2 ^ S.card := fun S => by
    rw [← prod_const]
    refine prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow, hz.norm'_eq_one (by omega), one_pow]
    norm_num
  have hup : ‖qPochhammer z L‖ ≤ 2 ^ (m + 1) := by
    rw [qPochhammer, norm_prod]
    exact (hle _).trans (pow_le_pow_right₀ one_le_two (by simp; omega))
  have hrest : ∏ i ∈ Ico L m, ‖1 - z ^ (i + 1)‖ ≤ 2 ^ (m + 1) :=
    (hle _).trans (pow_le_pow_right₀ one_le_two (by simp; omega))
  have hfull : (m : ℝ) + 1 = ‖qPochhammer z L‖ * ∏ i ∈ Ico L m, ‖1 - z ^ (i + 1)‖ := by
    rw [qPochhammer, norm_prod, prod_range_mul_prod_Ico _ (show L ≤ m by omega), ← norm_prod,
      hz.prod_one_sub_pow_eq_order, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]
    simp
  have hpos : 0 < ‖qPochhammer z L‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h, zero_mul] at hfull
    linarith [m.cast_nonneg (α := ℝ)]
  have hlo : ‖qPochhammer z L‖⁻¹ ≤ 2 ^ (m + 1) := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hrest hpos.le, m.cast_nonneg (α := ℝ)]
  rw [pow_mul]
  obtain ⟨u, rfl | rfl⟩ := s.eq_nat_or_neg
  · rw [zpow_natCast, Int.natAbs_natCast]; exact pow_le_pow_left₀ hpos.le hup _
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Int.natAbs_neg, Int.natAbs_natCast]
    exact pow_le_pow_left₀ (inv_nonneg.2 hpos.le) hlo _

/-- A summand at a cusp of bounded denominator is bounded by the sums over progressions. -/
theorem norm_summandAt_cusp_le (hc : 0 < c) (hdet : a * e - b * c = 1) (hMx : M = c * x + e)
    (hM : 1 ≤ M) (hN : (N : ℝ) = q * M) (hω : IsPrimitiveRoot (cuspRoot a c M) N)
    (hz : IsPrimitiveRoot (exp (-(2 * π * I * x))) q) (hq : 0 < q) {k : Fin n → ℤ}
    (hk : k ∈ D.indices N) :
    ‖summandAt D N k (cuspRoot a c M)‖ ≤
      2 ^ (q * ∑ j, (D.term j).sign.natAbs) *
        Real.exp (∑ j, ((D.term j).sign : ℝ) * (progressionDilog c e M 0 0 -
          progressionDilog c e M
            ((D.term j).index N k - e * ⌊(((D.term j).index N k : ℤ) : ℝ) / M⌋₊)
            ((((((D.term j).index N k : ℤ) : ℝ) / M -
              ⌊(((D.term j).index N k : ℤ) : ℝ) / M⌋₊) : ℝ) : ℂ)).re) := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := hN ▸ mul_pos (Nat.cast_pos.2 hq) hM0
    exact_mod_cast this
  rw [norm_summandAt_cusp hc hdet hMx hM hω hN0 hk, mul_sum, ← prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_right (prod_le_prod (fun j _ => zpow_nonneg (norm_nonneg _) _)
    fun j _ => norm_qPochhammer_zpow_le hz ?_ _) (Real.exp_pos _).le
  obtain ⟨h0, h1⟩ := (mem_filter.1 hk).2 j
  rw [Nat.floor_lt (div_nonneg (Int.cast_nonneg h0) hM0.le), div_lt_iff₀ hM0, ← hN]
  exact_mod_cast h1

end VolumeConjecture.ModularityAux

end
