/-
The constant term of the exponent of the splitting at a critical point.
-/
import Canon.VolumeConjecture.Modularity.Proofs.CuspExpansion
import Canon.VolumeConjecture.Modularity.Proofs.Twist.Saddle

/-!
# The constant term of the splitting at a critical point

Moving the residue of a sum over progressions by one changes its constant term by the logarithm
of one factor `1 - exp (2πi (g + λ) / c)` and by `1/c` of the logarithm of their product.  At a
critical point the latter parts are the phases of the saddle equations, so the exponential of the
constant term of the exponent of the splitting is a factor that does not depend on the residues
times a summand of `cuspTwist`.

## Main results

* `VolumeConjecture.ModularityAux.exp_progressionCoeff_zero`: the sum over one progression.
* `VolumeConjecture.ModularityAux.exp_splitCoeff_zero`: the constant term.
-/

noncomputable section

open Complex Finset Canon Canon.QuantumDilog VolumeConjecture.Expansion
open Canon.FiveTwo (strip isOpen_strip logTerm hasDerivAt_dilog)
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {D : DilogData n} {z : Fin n → ℂ} {c : ℕ}

theorem exp_logTerm_eq {t : ℂ} (ht : t ∈ strip) :
    exp (logTerm t) = 1 - exp (2 * π * I * t) := by
  rw [logTerm, exp_log (slitPlane_ne_zero (one_sub_exp_mem_slitPlane t ht.1 ht.2))]

/-- The logarithms along a progression. -/
theorem sum_logTerm_progression (hc : 0 < c) {t : ℂ} (ht : t ∈ strip) :
    ∑ g ∈ range c, logTerm ((g + t) / c) = logTerm t := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have h1 : HasDerivAt (fun u : ℂ => ∑ g ∈ range c, dilog ((g + u) / c))
      (∑ g ∈ range c, -logTerm ((g + t) / c) * (1 / c)) t :=
    HasDerivAt.fun_sum fun g hg =>
      (hasDerivAt_dilog (mapsTo_progression (mem_range.1 hg) ht).1
        (mapsTo_progression (mem_range.1 hg) ht).2).comp t
        (((hasDerivAt_id' t).const_add (g : ℂ)).div_const (c : ℂ))
  have h2 : HasDerivAt (fun u : ℂ => ∑ g ∈ range c, dilog ((g + u) / c)) (-logTerm t / c) t :=
    ((hasDerivAt_dilog ht.1 ht.2).div_const (c : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_strip.mem_nhds ht) fun u hu =>
        sum_dilog_progression hc hu.1 hu.2)
  have h := h1.unique h2
  rw [← sum_mul, sum_neg_distrib] at h
  field_simp at h
  linear_combination -h

/-- The constant term of a progression in logarithms. -/
theorem progressionCoeff_zero (e σ : ℤ) {t : ℂ} (ht : t ∈ strip) :
    progressionCoeff c e σ 0 t =
      -∑ g ∈ range c, (endpointShift c e σ g : ℂ) * logTerm ((g + t) / c) := by
  rw [progressionCoeff, ← sum_neg_distrib]
  refine sum_congr rfl fun g hg => ?_
  have h := hasDerivAt_dilog (mapsTo_progression (mem_range.1 hg) ht).1
    (mapsTo_progression (mem_range.1 hg) ht).2
  simp [translateCoeff, dilogCoeff_zero, iteratedDeriv_one, h.deriv]

/-- One step of the residue of a progression. -/
theorem endpointShift_add_one (hc : 0 < c) (e σ : ℤ) (g : ℕ) :
    endpointShift c e (σ + 1) g = endpointShift c e σ g - 1 / c +
      if (c : ℤ) ∣ σ + 1 + e * g then 1 else 0 := by
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  simp only [endpointShift]
  rw [show σ + 1 + e * g = σ + e * g + 1 by ring]
  have h1 := Int.emod_nonneg (σ + e * g) (Int.natCast_ne_zero.2 hc.ne')
  have h2 := Int.emod_lt_of_pos (σ + e * g) (Int.natCast_pos.2 hc)
  rcases (show (σ + e * g) % c + 1 = c ∨ (σ + e * g) % c + 1 < c by omega) with h | h
  · have h0 : (σ + e * g + 1) % (c : ℤ) = 0 := by rw [← Int.emod_add_emod, h, Int.emod_self]
    have hr : (((σ + e * g) % c : ℤ) : ℝ) = (c : ℝ) - 1 := by
      rw [show (σ + e * g) % (c : ℤ) = c - 1 by omega]; push_cast; rfl
    rw [if_pos (Int.dvd_of_emod_eq_zero h0), h0, hr]
    push_cast
    field_simp
    ring
  · have h0 : (σ + e * g + 1) % (c : ℤ) = (σ + e * g) % c + 1 := by
      rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) h]
    rw [if_neg fun hd => by rw [Int.emod_eq_zero_of_dvd hd] at h0; omega, h0]
    push_cast
    field_simp
    ring

variable {a e : ℤ}

/-- **The sum over one progression.** -/
theorem exp_progressionCoeff_zero (hc : 0 < c) (hae : (c : ℤ) ∣ a * e - 1) {t : ℂ}
    (ht : t ∈ strip) (σ : ℤ) :
    exp (-progressionCoeff c e σ 0 t) =
      exp (-progressionCoeff c e 0 0 t) * (exp (-(σ * logTerm t / c)) *
        twistProduct (exp (-(2 * π * I * a / c))) (exp (2 * π * I * (t / c))) 0 σ) := by
  set ζ := exp (-(2 * π * I * a / c))
  set w := exp (2 * π * I * (t / c))
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hcop : IsCoprime a (c : ℤ) := by
    obtain ⟨k, hk⟩ := hae
    exact ⟨e, -k, by linear_combination hk⟩
  have hζ : IsPrimitiveRoot ζ c := isPrimitiveRoot_exp_neg hc hcop
  have hw : w ^ c ≠ 1 := by
    rw [← exp_nat_mul, show (c : ℂ) * (2 * π * I * (t / c)) = 2 * π * I * t by field_simp]
    exact fun h => slitPlane_ne_zero (one_sub_exp_mem_slitPlane _ ht.1 ht.2)
      (sub_eq_zero.2 h.symm)
  have hstep : ∀ σ : ℤ, exp (-progressionCoeff c e (σ + 1) 0 t) =
      exp (-progressionCoeff c e σ 0 t) * (exp (-(logTerm t / c)) * (1 - w * ζ ^ (σ + 1))) :=
    fun σ => by
    set g := ((-(a * (σ + 1))) % (c : ℤ)).toNat
    have hgz : (g : ℤ) = (-(a * (σ + 1))) % c :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hc.ne'))
    have hg : g < c := by
      have := Int.emod_lt_of_pos (-(a * (σ + 1))) (Int.natCast_pos.2 hc); omega
    have hiff : ∀ g' < c, ((c : ℤ) ∣ σ + 1 + e * g') ↔ g' = g := fun g' hg' => by
      have h1 : (c : ℤ) ∣ σ + 1 + e * g := by
        rw [hgz, Int.emod_def, show σ + 1 + e * (-(a * (σ + 1)) - c * (-(a * (σ + 1)) / c)) =
          (1 - a * e) * (σ + 1) - c * (e * (-(a * (σ + 1)) / c)) by ring]
        exact dvd_sub (((dvd_neg.2 hae).trans (by rw [neg_sub])).mul_right _) (dvd_mul_right _ _)
      refine ⟨fun h => ?_, fun h => h ▸ h1⟩
      have h3 : (c : ℤ) ∣ (g' : ℤ) - g := by
        rw [show (g' : ℤ) - g = a * ((σ + 1 + e * g') - (σ + 1 + e * g)) -
          (a * e - 1) * (g' - g) by ring]
        exact dvd_sub ((dvd_sub h h1).mul_left a) (hae.mul_right _)
      have h4 := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    have hlog : exp (logTerm ((g + t) / c)) = 1 - w * ζ ^ (σ + 1) := by
      rw [exp_logTerm_eq (mapsTo_progression hg ht), ← exp_int_mul, ← exp_add]
      congr 1
      rw [exp_eq_exp_iff_exists_int]
      refine ⟨-((-(a * (σ + 1))) / (c : ℤ)), ?_⟩
      rw [show ((g : ℂ)) = (((g : ℤ) : ℂ)) by norm_num, hgz, Int.emod_def]
      push_cast
      field_simp
      ring
    have hdiff : -progressionCoeff c e (σ + 1) 0 t =
        -progressionCoeff c e σ 0 t + (-(logTerm t / c) + logTerm ((g + t) / c)) := by
      simp only [progressionCoeff_zero e _ ht, neg_neg]
      conv_rhs => rw [← sum_logTerm_progression hc ht, sum_div, ← sum_neg_distrib,
        ← sum_ite_eq' (range c) g (fun g' => logTerm ((g' + t) / c))
          |>.trans (if_pos (mem_range.2 hg)), ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun g' hg' => ?_
      rw [endpointShift_add_one hc]
      simp only [hiff g' (mem_range.1 hg')]
      split_ifs <;> push_cast <;> ring
    rw [hdiff, exp_add, exp_add, hlog]
  induction σ using Int.induction_on with
  | zero => simp [twistProduct_zero]
  | succ i ih =>
    rw [hstep, ih, twistProduct_add_one hζ hw, zero_add,
      show -(((i : ℤ) + 1 : ℤ) * logTerm t / c : ℂ) =
        -(((i : ℤ) : ℂ) * logTerm t / c) + -(logTerm t / c) by push_cast; ring, exp_add]
    ring
  | pred i ih =>
    have h := hstep (-(i : ℤ) - 1)
    have hp := twistProduct_add_one hζ hw 0 (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h hp
    rw [zero_add, sub_add_cancel] at hp
    rw [h, hp, show -(((-(i : ℤ)) : ℤ) * logTerm t / c : ℂ) =
        -(((-(i : ℤ) - 1 : ℤ) : ℂ) * logTerm t / c) + -(logTerm t / c) by push_cast; ring,
      exp_add] at ih
    refine mul_right_cancel₀ (mul_ne_zero (exp_ne_zero (-(logTerm t / c)))
      (one_sub_mul_zpow_ne_zero hζ hw (-(i : ℤ)))) ?_
    linear_combination ih

/-- **The constant term at a critical point** is a factor times a summand of the twist. -/
theorem exp_splitCoeff_zero (hD : IsSplittable D) (hc : 0 < c) (hae : (c : ℤ) ∣ a * e - 1)
    (hzd : z ∈ D.domain) (hgrad : ∀ i, D.gradient z i = 0) (σ : Fin n → ℤ) :
    exp (splitCoeff D a c e σ 0 z) = exp (splitCoeff D a c e 0 0 z) *
      twistSummand D (exp (-(2 * π * I * a / c))) (fun i => exp (2 * π * I * (z i / c))) σ := by
  set ζ := exp (-(2 * π * I * a / c)) with hζdef
  set w : Fin D.numTerms → ℂ := fun j => ∏ i, exp (2 * π * I * (z i / c)) ^ (D.term j).coeff i
  set m : Fin D.numTerms → ℤ := fun j => ∑ i, (D.term j).coeff i * σ i
  set r : Fin D.numTerms → ℤ := fun j => (D.term j).offset * (1 - e)
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hw : ∀ j, exp (2 * π * I * ((D.term j).arg z / c)) * ζ ^ r j =
      w j * ζ ^ (D.term j).offset := fun j => by
    obtain ⟨k, hk⟩ := hae
    have hk' : (a : ℂ) * e - 1 = c * k := by exact_mod_cast hk
    simp only [w, hζdef, ← exp_int_mul, ← exp_sum, ← exp_add]
    rw [exp_eq_exp_iff_exists_int]
    refine ⟨-(D.term j).atN * k, ?_⟩
    simp only [DilogTerm.arg, r, hD.offset_eq j]
    push_cast
    simp only [sum_div, mul_div_assoc, mul_sum, add_div, mul_add]
    field_simp
    linear_combination -(2 * (π : ℂ) * I * (D.term j).atN) * hk'
  have hprog : ∀ j, exp (-progressionCoeff c e (termResidue (D.term j) e σ) 0 ((D.term j).arg z)) =
      exp (-progressionCoeff c e (r j) 0 ((D.term j).arg z)) *
        (exp (-(m j * logTerm ((D.term j).arg z) / c)) *
          twistProduct ζ (w j) (D.term j).offset (m j)) := fun j => by
    have hcop : IsCoprime a (c : ℤ) := by
      obtain ⟨k, hk⟩ := hae
      exact ⟨e, -k, by linear_combination hk⟩
    have hζ : IsPrimitiveRoot ζ c := isPrimitiveRoot_exp_neg hc hcop
    have hne : exp (2 * π * I * ((D.term j).arg z / c)) ^ c ≠ 1 := by
      rw [← exp_nat_mul, show (c : ℂ) * (2 * π * I * ((D.term j).arg z / c)) =
        2 * π * I * (D.term j).arg z by field_simp]
      exact fun h => slitPlane_ne_zero (one_sub_exp_mem_slitPlane _ (hzd j).1 (hzd j).2)
        (sub_eq_zero.2 h.symm)
    have hζ0 : ζ ≠ 0 := exp_ne_zero _
    rw [show termResidue (D.term j) e σ = r j + m j by simp [termResidue, r, m, add_comm],
      exp_progressionCoeff_zero hc hae (hzd j), exp_progressionCoeff_zero hc hae (hzd j) (r j),
      twistProduct_add hζ hne, zero_add,
      show twistProduct ζ (exp (2 * π * I * ((D.term j).arg z / c))) (r j) (m j) =
        twistProduct ζ (w j) (D.term j).offset (m j) by
        have h := congrArg (fun u => twistProduct ζ u 0 (m j)) (hw j)
        simpa [twistProduct_mul_zpow hζ0] using h]
    rw [show -(((r j + m j : ℤ) : ℂ) * logTerm ((D.term j).arg z) / c) =
      -((r j : ℂ) * logTerm ((D.term j).arg z) / c) +
        -((m j : ℂ) * logTerm ((D.term j).arg z) / c) by push_cast; ring, exp_add]
    ring
  have hsplit : ∀ ρ : Fin n → ℤ, exp (splitCoeff D a c e ρ 0 z) =
      (∏ j, (exp (-((D.term j).offset * deriv (fun t => dilog t / c) ((D.term j).arg z)) +
          endpointCoeff c e 0) *
        exp (-progressionCoeff c e (termResidue (D.term j) e ρ) 0 ((D.term j).arg z))) ^
          (D.term j).sign) *
        exp (2 * π * I * (linForm D z / c + phaseConst D a c ρ)) := fun ρ => by
    simp only [splitCoeff, if_pos, pow_zero, div_one, exp_add (-∑ _, _)]
    rw [← sum_neg_distrib, exp_sum]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [← exp_add, ← exp_int_mul]
    congr 1
    simp [translateCoeff, iteratedDeriv_one]
    ring
  have hphase : exp (∑ j, ((D.term j).sign : ℂ) * -(m j * logTerm ((D.term j).arg z) / c)) *
      exp (2 * π * I * phaseConst D a c σ) =
      (-1) ^ signExponent D σ * ζ ^ powerExponent D σ *
        ∏ i, exp (2 * π * I * (z i / c)) ^ slopeExponent D σ i := by
    have hcrit : ∑ j, ((D.term j).sign : ℂ) * (m j * logTerm ((D.term j).arg z)) =
        -(2 * π * I) * (∑ l, (slopeExponent D σ l : ℂ) * z l +
          linNForm D fun i => (σ i : ℂ)) := by
      have h : ∑ i, (σ i : ℂ) * D.gradient z i = 0 := by simp [hgrad]
      have hslope : ∀ l, (slopeExponent D σ l : ℂ) =
          ∑ i, (σ i : ℂ) * ((D.quad i l : ℂ) + (D.quad l i : ℂ)) := fun l => by
        rw [show (slopeExponent D σ l : ℂ) = (((slopeExponent D σ l : ℚ)) : ℂ) by push_cast; rfl,
          slopeExponent_cast hD.rootPhase]
        push_cast
        exact sum_congr rfl fun i _ => by ring
      simp only [DilogData.gradient, mul_add, sum_add_distrib] at h
      rw [show ∑ i, (σ i : ℂ) * ∑ j, ((D.term j).sign : ℂ) * ((D.term j).coeff i : ℂ) *
          logTerm ((D.term j).arg z) =
          ∑ j, ((D.term j).sign : ℂ) * (m j * logTerm ((D.term j).arg z)) by
        simp only [m, Int.cast_sum, Int.cast_mul, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring] at h
      rw [show ∑ l, (slopeExponent D σ l : ℂ) * z l =
          ∑ i, (σ i : ℂ) * ∑ l, ((D.quad i l : ℂ) + (D.quad l i : ℂ)) * z l by
        simp only [hslope, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring, linNForm]
      simp only [mul_left_comm _ (2 * (π : ℂ) * I), ← mul_sum, mul_comm (D.linN _ : ℂ)] at h ⊢
      linear_combination h
    simp only [← exp_pi_mul_I, hζdef, ← exp_int_mul, ← exp_sum, ← exp_add]
    rw [exp_eq_exp_iff_exists_int]
    refine ⟨0, ?_⟩
    rw [hD.powerExponent_eq, hD.signExponent_eq, phaseConst]
    simp only [mul_neg, sum_neg_distrib, mul_div_assoc', ← sum_div]
    rw [hcrit, hD.linNForm_eq, sum_congr rfl fun i (_ : i ∈ univ) =>
      mul_left_comm (slopeExponent D σ i : ℂ) (2 * π * I) (z i), ← mul_sum]
    field_simp
    push_cast
    ring
  have h0 : ∀ j, termResidue (D.term j) e 0 = r j := fun j => by simp [termResidue, r]
  rw [hsplit, hsplit, twistSummand, ← hphase, exp_sum]
  simp only [exp_int_mul, hprog, h0, mul_zpow, prod_mul_distrib, mul_add, exp_add]
  rw [show phaseConst D a c (0 : Fin n → ℤ) = 0 by simp [phaseConst, quadForm, linForm], mul_zero,
    exp_zero]
  ring

/-- The constant terms add up to a factor that is not zero times the twist. -/
theorem sum_exp_splitCoeff_zero (hD : IsSplittable D) (hc : 0 < c) (hae : (c : ℤ) ∣ a * e - 1)
    (hzd : z ∈ D.domain) (hgrad : ∀ i, D.gradient z i = 0) :
    ∑ ρ ∈ Fintype.piFinset (fun _ : Fin n => Finset.Ico (0 : ℤ) c),
        exp (splitCoeff D a c e ρ 0 z) =
      exp (splitCoeff D a c e 0 0 z) *
        cuspTwist D c (exp (-(2 * π * I * a / c))) fun i => exp (2 * π * I * (z i / c)) := by
  rw [cuspTwist, mul_sum]
  refine sum_nbij' (fun ρ i => (ρ i).toNat) (fun σ i => (σ i : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ
    simp only [Fintype.mem_piFinset, Finset.mem_Ico, mem_range] at hρ ⊢
    exact fun i => by have := hρ i; omega
  · intro σ hσ
    simp only [Fintype.mem_piFinset, Finset.mem_Ico, mem_range] at hσ ⊢
    exact fun i => by have := hσ i; omega
  · intro ρ hρ
    funext i
    exact Int.toNat_of_nonneg (Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hρ i)).1
  · intro σ _
    funext i
    exact Int.toNat_natCast _
  · intro ρ hρ
    rw [exp_splitCoeff_zero hD hc hae hzd hgrad ρ]
    congr 2
    funext i
    exact (Int.toNat_of_nonneg (Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hρ i)).1).symm

end VolumeConjecture.ModularityAux

end
