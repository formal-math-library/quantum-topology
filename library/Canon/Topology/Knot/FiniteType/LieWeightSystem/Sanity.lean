import Canon.Topology.Knot.FiniteType.LieWeightSystem
import Canon.MelvinMorton.AlexanderConway
import Canon.Models.LieWeightConway

/-!
# Tests for the two series of the root-`α` normalisation of the Alexander–Conway polynomial

`Khovanov.alexanderConwaySkeinCoeff c` is the skein coefficient `t_c = e^{ch/2} - e^{-ch/2}` and
`Khovanov.alexanderConwayUnknot c` is the unknot value `φ(ch) = ch / (e^{ch/2} - e^{-ch/2})`.
The tests compute their coefficients, prove the quotient identity `φ(ch) · t_c = c h` that
characterises the unknot value when `c ≠ 0`, the rescaling in `c`, the parities, and the
agreement at `c = 1` with the series of `Canon.MelvinMorton.AlexanderConway`.
-/

namespace Khovanov.AlexanderConwaySanity

open PowerSeries

/-- The even series `(e^{ch/2} - e^{-ch/2}) / (ch) = Σ_{n even} (c/2)^n / (n+1)! · h^n`, written
out; the unknot value is its inverse. -/
noncomputable def sinhcSeries (c : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if Even n then (c / 2) ^ n / ((n + 1).factorial : ℚ) else 0

/-- Every coefficient of the skein coefficient: `((c/2)^n - (-c/2)^n) / n!`. -/
theorem coeff_alexanderConwaySkeinCoeff (c : ℚ) (n : ℕ) :
    coeff n (alexanderConwaySkeinCoeff c) = ((c / 2) ^ n - (-c / 2) ^ n) / (n.factorial : ℚ) := by
  simp only [alexanderConwaySkeinCoeff, map_sub, coeff_rescale, coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply, one_div]
  ring

/-- `t_c` has no constant term, which is what makes the substitution `t = t_c` meaningful. -/
theorem constantCoeff_alexanderConwaySkeinCoeff (c : ℚ) :
    constantCoeff (alexanderConwaySkeinCoeff c) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_alexanderConwaySkeinCoeff]
  simp

/-- `t_c = c h + …`: the linear coefficient is `c`. -/
theorem coeff_one_alexanderConwaySkeinCoeff (c : ℚ) :
    coeff 1 (alexanderConwaySkeinCoeff c) = c := by
  rw [coeff_alexanderConwaySkeinCoeff]
  simp
  ring

/-- `t_c` has no quadratic term. -/
theorem coeff_two_alexanderConwaySkeinCoeff (c : ℚ) :
    coeff 2 (alexanderConwaySkeinCoeff c) = 0 := by
  rw [coeff_alexanderConwaySkeinCoeff]
  ring

/-- `t_c = c h + c³ h³ / 24 + …`: the cubic coefficient. -/
theorem coeff_three_alexanderConwaySkeinCoeff (c : ℚ) :
    coeff 3 (alexanderConwaySkeinCoeff c) = c ^ 3 / 24 := by
  rw [coeff_alexanderConwaySkeinCoeff]
  simp [Nat.factorial]
  ring

/-- The value at `c = 2`: `e^h - e^{-h} = 2h + h³/3 + …`. -/
theorem coeff_three_alexanderConwaySkeinCoeff_two :
    coeff 3 (alexanderConwaySkeinCoeff 2) = 1 / 3 := by
  rw [coeff_three_alexanderConwaySkeinCoeff]
  norm_num

/-- At `c = 0` the skein coefficient vanishes. -/
theorem alexanderConwaySkeinCoeff_zero : alexanderConwaySkeinCoeff 0 = 0 := by
  ext n
  rw [coeff_alexanderConwaySkeinCoeff]
  simp

/-- The skein coefficient vanishes only at `c = 0`. -/
theorem alexanderConwaySkeinCoeff_eq_zero_iff (c : ℚ) :
    alexanderConwaySkeinCoeff c = 0 ↔ c = 0 := by
  constructor
  · intro h
    have h1 := coeff_one_alexanderConwaySkeinCoeff c
    rw [h] at h1
    simpa using h1.symm
  · rintro rfl
    exact alexanderConwaySkeinCoeff_zero

/-- `t_c` is odd in `c`. -/
theorem alexanderConwaySkeinCoeff_neg (c : ℚ) :
    alexanderConwaySkeinCoeff (-c) = -alexanderConwaySkeinCoeff c := by
  ext n
  rw [map_neg, coeff_alexanderConwaySkeinCoeff, coeff_alexanderConwaySkeinCoeff]
  ring

/-- `t_c` is `t_1` with `h` replaced by `c h`. -/
theorem alexanderConwaySkeinCoeff_eq_rescale (c : ℚ) :
    alexanderConwaySkeinCoeff c = rescale c (alexanderConwaySkeinCoeff 1) := by
  ext n
  rw [coeff_rescale, coeff_alexanderConwaySkeinCoeff, coeff_alexanderConwaySkeinCoeff]
  rw [show (c / 2) = c * (1 / 2) by ring, show (-c / 2) = c * (-1 / 2) by ring, mul_pow, mul_pow]
  ring

/-- `t_c = c h · (e^{ch/2} - e^{-ch/2}) / (ch)`, the second factor being the even series. -/
theorem alexanderConwaySkeinCoeff_eq_mul_sinhcSeries (c : ℚ) :
    alexanderConwaySkeinCoeff c = C c * X * sinhcSeries c := by
  ext n
  rw [coeff_alexanderConwaySkeinCoeff, mul_assoc, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, sinhcSeries, coeff_mk, pow_succ, pow_succ, neg_div]
    split_ifs with h
    · rw [h.neg_pow]
      ring
    · rw [Nat.not_even_iff_odd] at h
      rw [h.neg_pow]
      ring

/-- The even series has constant term `1`. -/
theorem constantCoeff_sinhcSeries (c : ℚ) : constantCoeff (sinhcSeries c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, sinhcSeries, coeff_mk]
  simp

/-- The unknot value is the inverse of the even series. -/
theorem alexanderConwayUnknot_eq_inv (c : ℚ) : alexanderConwayUnknot c = (sinhcSeries c)⁻¹ :=
  rfl

/-- Condition (1) of the page, the quotient read as a series: `φ(ch) · (e^{ch/2} - e^{-ch/2})`
is `c h`. -/
theorem alexanderConwayUnknot_mul_skeinCoeff (c : ℚ) :
    alexanderConwayUnknot c * alexanderConwaySkeinCoeff c = C c * X := by
  rw [alexanderConwaySkeinCoeff_eq_mul_sinhcSeries, alexanderConwayUnknot_eq_inv,
    mul_comm (C c * X), ← mul_assoc,
    PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_sinhcSeries]; exact one_ne_zero), one_mul]

/-- When `c ≠ 0` the quotient `c h / (e^{ch/2} - e^{-ch/2})` has one reading only: the unknot
value is the only series whose product with `t_c` is `c h`. -/
theorem eq_alexanderConwayUnknot_of_mul_skeinCoeff {c : ℚ} (hc : c ≠ 0) {u : ℚ⟦X⟧}
    (hu : u * alexanderConwaySkeinCoeff c = C c * X) : u = alexanderConwayUnknot c :=
  mul_right_cancel₀ (mt (alexanderConwaySkeinCoeff_eq_zero_iff c).mp hc)
    (hu.trans (alexanderConwayUnknot_mul_skeinCoeff c).symm)

/-- `φ` has constant term `1`. -/
theorem constantCoeff_alexanderConwayUnknot (c : ℚ) :
    constantCoeff (alexanderConwayUnknot c) = 1 := by
  rw [alexanderConwayUnknot_eq_inv, constantCoeff_inv, constantCoeff_sinhcSeries, inv_one]

/-- `φ(ch)` has no linear term. -/
theorem coeff_one_alexanderConwayUnknot (c : ℚ) : coeff 1 (alexanderConwayUnknot c) = 0 := by
  have h := congrArg (coeff 1) (PowerSeries.inv_mul_cancel (sinhcSeries c)
    (by rw [constantCoeff_sinhcSeries]; exact one_ne_zero))
  rw [← alexanderConwayUnknot_eq_inv, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  simpa [sinhcSeries] using h

/-- `φ(ch) = 1 - c² h² / 24 + …`: the quadratic coefficient. -/
theorem coeff_two_alexanderConwayUnknot (c : ℚ) :
    coeff 2 (alexanderConwayUnknot c) = -c ^ 2 / 24 := by
  have h := congrArg (coeff 2) (PowerSeries.inv_mul_cancel (sinhcSeries c)
    (by rw [constantCoeff_sinhcSeries]; exact one_ne_zero))
  rw [← alexanderConwayUnknot_eq_inv, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  simp [sinhcSeries, Nat.factorial, constantCoeff_alexanderConwayUnknot] at h
  linear_combination h

/-- The value at `c = 2`: `2h / (e^h - e^{-h}) = 1 - h²/6 + …`. -/
theorem coeff_two_alexanderConwayUnknot_two : coeff 2 (alexanderConwayUnknot 2) = -1 / 6 := by
  rw [coeff_two_alexanderConwayUnknot]
  norm_num

/-- At `c = 0` the unknot value is `1`. -/
theorem alexanderConwayUnknot_zero : alexanderConwayUnknot 0 = 1 := by
  rw [alexanderConwayUnknot_eq_inv, PowerSeries.inv_eq_iff_mul_eq_one
    (by rw [constantCoeff_sinhcSeries]; exact one_ne_zero), one_mul]
  ext n
  rw [sinhcSeries, coeff_mk, coeff_one]
  rcases n with _ | n
  · simp
  · simp

/-- The unknot value is the constant `1` only at `c = 0`, and it is never the skein
coefficient. -/
theorem alexanderConwayUnknot_eq_one_iff (c : ℚ) : alexanderConwayUnknot c = 1 ↔ c = 0 := by
  constructor
  · intro h
    have h2 := coeff_two_alexanderConwayUnknot c
    rw [h, coeff_one] at h2
    simp only [OfNat.ofNat_ne_zero, if_false] at h2
    have h3 : c ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h3
  · rintro rfl
    exact alexanderConwayUnknot_zero

/-- The two series differ for every `c`: one has constant term `1`, the other `0`. -/
theorem alexanderConwayUnknot_ne_skeinCoeff (c : ℚ) :
    alexanderConwayUnknot c ≠ alexanderConwaySkeinCoeff c := fun h => by
  have h1 := constantCoeff_alexanderConwayUnknot c
  rw [h, constantCoeff_alexanderConwaySkeinCoeff] at h1
  exact zero_ne_one h1

/-- The even series is the one at `c = 1` with `h` replaced by `c h`. -/
theorem sinhcSeries_eq_rescale (c : ℚ) : sinhcSeries c = rescale c (sinhcSeries 1) := by
  ext n
  rw [coeff_rescale, sinhcSeries, sinhcSeries, coeff_mk, coeff_mk]
  split_ifs
  · rw [show c / 2 = c * (1 / 2) by ring, mul_pow]
    ring
  · ring

/-- `φ(ch)` is `φ(h)` with `h` replaced by `c h`. -/
theorem alexanderConwayUnknot_eq_rescale (c : ℚ) :
    alexanderConwayUnknot c = rescale c (alexanderConwayUnknot 1) := by
  symm
  rw [alexanderConwayUnknot_eq_inv c, PowerSeries.eq_inv_iff_mul_eq_one
    (by rw [constantCoeff_sinhcSeries]; exact one_ne_zero), sinhcSeries_eq_rescale c, ← map_mul,
    alexanderConwayUnknot_eq_inv 1, PowerSeries.inv_mul_cancel _
    (by rw [constantCoeff_sinhcSeries]; exact one_ne_zero), map_one]

/-- `φ(ch)` is even in `c`. -/
theorem alexanderConwayUnknot_neg (c : ℚ) : alexanderConwayUnknot (-c) = alexanderConwayUnknot c := by
  rw [alexanderConwayUnknot_eq_inv, alexanderConwayUnknot_eq_inv]
  congr 1
  ext n
  rw [sinhcSeries, sinhcSeries, coeff_mk, coeff_mk]
  split_ifs with h
  · rw [neg_div, h.neg_pow]
  · rfl

/-- At `c = 1` the skein coefficient is the series `e^{h/2} - e^{-h/2}` of the Melvin–Morton
library. -/
theorem alexanderConwaySkeinCoeff_one_eq_expHalfSub :
    alexanderConwaySkeinCoeff 1 = MelvinMorton.expHalfSub :=
  rfl

/-- At `c = 1` the unknot value is the series `h / (e^{h/2} - e^{-h/2})` of the Melvin–Morton
library. -/
theorem alexanderConwayUnknot_one_eq_hDivExpHalfSub :
    alexanderConwayUnknot 1 = MelvinMorton.hDivExpHalfSub := by
  rw [alexanderConwayUnknot_eq_inv, MelvinMorton.hDivExpHalfSub]
  congr 1
  ext n
  rw [coeff_mk, ← alexanderConwaySkeinCoeff_one_eq_expHalfSub,
    alexanderConwaySkeinCoeff_eq_mul_sinhcSeries, map_one, one_mul, coeff_succ_X_mul]

/-- The invariant of the page at `c = 1`, on the closure of a braid: the Alexander–Conway series
of the Melvin–Morton library is the unknot value times the Conway polynomial evaluated at the
skein coefficient. -/
theorem alexanderConwaySeries_eq {m : ℕ} [NeZero m] (β : Braid.BraidGroup m) :
    MelvinMorton.alexanderConwaySeries β = alexanderConwayUnknot 1 *
      Polynomial.eval₂ (Int.castRingHom ℚ⟦X⟧) (alexanderConwaySkeinCoeff 1)
        (Burau.conwayPolynomial β) := by
  rw [alexanderConwayUnknot_one_eq_hDivExpHalfSub, alexanderConwaySkeinCoeff_one_eq_expHalfSub,
    MelvinMorton.alexanderConwaySeries]

/-- The page's formula `φ(ch) · C|_{t = t_c}` on a polynomial `C` in the skein variable `t`. -/
noncomputable def normalization (c : ℚ) (P : Polynomial ℤ) : ℚ⟦X⟧ :=
  alexanderConwayUnknot c * Polynomial.eval₂ (Int.castRingHom ℚ⟦X⟧) (alexanderConwaySkeinCoeff c) P

/-- Condition (1) of the page: on the Conway polynomial `1` of the unknot the formula returns
the unknot value. -/
theorem normalization_one (c : ℚ) : normalization c 1 = alexanderConwayUnknot c := by
  rw [normalization, Polynomial.eval₂_one, mul_one]

/-- Condition (2) of the page: the Conway skein relation `C₊ - C₋ = t C₀` becomes the skein
relation with coefficient `t_c`. -/
theorem normalization_skein (c : ℚ) {Pp Pm Pz : Polynomial ℤ} (h : Pp - Pm = Polynomial.X * Pz) :
    normalization c Pp - normalization c Pm = alexanderConwaySkeinCoeff c * normalization c Pz := by
  rw [normalization, normalization, normalization, ← mul_sub, ← Polynomial.eval₂_sub, h,
    Polynomial.eval₂_mul, Polynomial.eval₂_X]
  ring

/-- The Hopf link, whose Conway polynomial is `t`, gets the value `c h`. -/
theorem normalization_X (c : ℚ) : normalization c Polynomial.X = C c * X := by
  rw [normalization, Polynomial.eval₂_X, alexanderConwayUnknot_mul_skeinCoeff]

/-- The trefoil, whose Conway polynomial is `1 + t²`, gets `1 + (23/24) c² h² + …`. -/
theorem coeff_two_normalization_trefoil (c : ℚ) :
    coeff 2 (normalization c (1 + Polynomial.X ^ 2)) = 23 / 24 * c ^ 2 := by
  rw [normalization, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, mul_add, mul_one, pow_two, ← mul_assoc,
    alexanderConwayUnknot_mul_skeinCoeff, map_add, coeff_two_alexanderConwayUnknot, mul_assoc,
    coeff_C_mul, show (2 : ℕ) = 1 + 1 from rfl, coeff_succ_X_mul,
    coeff_one_alexanderConwaySkeinCoeff]
  ring

/-- The invariant of the page at `c = 1`, on the closure of a braid, is the Alexander–Conway
series of the Melvin–Morton library. -/
theorem normalization_one_conwayPolynomial {m : ℕ} [NeZero m] (β : Braid.BraidGroup m) :
    normalization 1 (Burau.conwayPolynomial β) = MelvinMorton.alexanderConwaySeries β :=
  (alexanderConwaySeries_eq β).symm

/-- On a diagram the series is the page's formula on its Conway polynomial. -/
theorem normalizedAlexanderConway_eq_normalization (c : ℚ) (D : PlaneDiagram) :
    D.normalizedAlexanderConway c = normalization c (LieWeightConway.conway D) :=
  rfl

/-- The series is the same for isotopic diagrams. -/
theorem normalizedAlexanderConway_eq_of_isotopic (c : ℚ) {D D' : PlaneDiagram}
    (h : D.Isotopic D') : D.normalizedAlexanderConway c = D'.normalizedAlexanderConway c := by
  rw [normalizedAlexanderConway_eq_normalization, normalizedAlexanderConway_eq_normalization,
    LieWeightConway.conway_eq_of_isotopic h]

/-- The series does not change under a Reidemeister move. -/
theorem normalizedAlexanderConway_eq_of_reidemeisterMove (c : ℚ) {D D' : PlaneDiagram}
    (h : D.ReidemeisterMove D') :
    D.normalizedAlexanderConway c = D'.normalizedAlexanderConway c := by
  rw [normalizedAlexanderConway_eq_normalization, normalizedAlexanderConway_eq_normalization,
    LieWeightConway.conway_eq_of_reidemeisterMove h]

/-- The skein relation with coefficient `e^{ch/2} - e^{-ch/2}`. -/
theorem normalizedAlexanderConway_skein (c : ℚ) {K : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    {Dp Dm Dz : PlaneDiagram} (h : PlaneDiagram.IsSkeinTriple K x Dp Dm Dz) :
    Dp.normalizedAlexanderConway c - Dm.normalizedAlexanderConway c =
      alexanderConwaySkeinCoeff c * Dz.normalizedAlexanderConway c :=
  normalization_skein c (LieWeightConway.conway_sub_conway_of_isSkeinTriple h)

/-- A diagram of the unknot without crossings has the unknot's value, and so has the empty one. -/
theorem normalizedAlexanderConway_trivialKnot (c : ℚ) {D : PlaneDiagram}
    (h : D.IsTrivialKnot ∨ D.n = 0) : D.normalizedAlexanderConway c = alexanderConwayUnknot c := by
  rw [normalizedAlexanderConway_eq_normalization]
  rcases h with h | h
  · rw [LieWeightConway.conway_of_isTrivialKnot h, normalization_one]
  · rw [LieWeightConway.conway_of_n_eq_zero h, normalization_one]

/-- The split link of two circles has the value `0` for every `c`, also for `c = 0`, where the
unknot has the value `1`: the series is no constant. -/
theorem normalizedAlexanderConway_unlink (c : ℚ) :
    (LieWeightConway.unlinkDiagram 2).normalizedAlexanderConway c = 0 ∧
      (LieWeightConway.unlinkDiagram 1).normalizedAlexanderConway 0 = 1 := by
  rw [normalizedAlexanderConway_eq_normalization, normalizedAlexanderConway_eq_normalization,
    LieWeightConway.conway_unlinkDiagram_two, LieWeightConway.conway_unlinkDiagram_one,
    normalization_one, alexanderConwayUnknot_zero, normalization, Polynomial.eval₂_zero, mul_zero]
  exact ⟨rfl, rfl⟩

end Khovanov.AlexanderConwaySanity
