/-
Tests for `Canon.Published2.PotentialTheory.PointCharges`.
-/
import Canon.Published2.PotentialTheory.PointCharges
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tests for the logarithmic potential of point charges

* Away from the charged points it is a real number, the weighted sum of the logarithms of the
  distances (`logPotential_of_notMem`), and it is harmonic there.
* It is `-∞` exactly at the positive charges and `+∞` exactly at the negative ones.
* It is the integral of `log |z - w|` against the discrete measure of the charges.
* Unit charges at the roots of a monic polynomial `P` have the potential `log |P|`, everywhere.
* Values: a unit charge at the origin, and a pair of opposite charges.
-/

namespace Published2.PotentialTheory.Sanity

open Real Polynomial InnerProductSpace MeasureTheory

/-- The real numbers inside the extended ones, as a homomorphism of additive monoids. -/
noncomputable def ofRealHom : ℝ →+ EReal := ⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩

/-- The potential of one charge is the charge times the logarithm of the distance. -/
theorem logPotential_single (p : ℂ) (m : ℝ) (z : ℂ) :
    logPotential (Finsupp.single p m) z = m * ENNReal.log (edist z p) :=
  Finsupp.sum_single_index (by simp)

/-- The term of a charge at another point is a real number. -/
theorem mul_log_edist {z p : ℂ} (h : z ≠ p) (m : ℝ) :
    (m : EReal) * ENNReal.log (edist z p) = ((m * log ‖z - p‖ : ℝ) : EReal) := by
  rw [edist_dist, dist_eq_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 (sub_ne_zero.2 h)),
    EReal.coe_mul]

/-- At any point the potential is the infinite contribution of the charge there, if there is one,
and a real number, the contribution of the other charges. -/
theorem logPotential_eq (q : ℂ →₀ ℝ) (z : ℂ) :
    logPotential q z =
      q z * ⊥ + ((∑ p ∈ q.support.erase z, q p * log ‖z - p‖ : ℝ) : EReal) := by
  have h : ((∑ p ∈ q.support.erase z, q p * log ‖z - p‖ : ℝ) : EReal) =
      ∑ p ∈ q.support.erase z, (q p : EReal) * ENNReal.log (edist z p) := by
    refine (map_sum ofRealHom _ _).trans (Finset.sum_congr rfl fun p hp => ?_)
    exact (mul_log_edist (Finset.ne_of_mem_erase hp).symm _).symm
  rw [h, logPotential, Finsupp.sum]
  by_cases hz : z ∈ q.support
  · rw [← Finset.add_sum_erase _ _ hz, edist_self, ENNReal.log_zero]
  · rw [Finset.erase_eq_of_notMem hz, Finsupp.notMem_support_iff.1 hz, EReal.coe_zero, zero_mul,
      zero_add]

/-- Away from the charged points the potential is the real number `∑ q p * log |z - p|`. -/
theorem logPotential_of_notMem {q : ℂ →₀ ℝ} {z : ℂ} (hz : z ∉ q.support) :
    logPotential q z = ((q.sum fun p m => m * log ‖z - p‖ : ℝ) : EReal) := by
  rw [logPotential_eq, Finset.erase_eq_of_notMem hz, Finsupp.notMem_support_iff.1 hz,
    EReal.coe_zero, zero_mul, zero_add, Finsupp.sum]

/-- The potential is `-∞` exactly at the points of positive charge. -/
theorem logPotential_eq_bot_iff {q : ℂ →₀ ℝ} {z : ℂ} : logPotential q z = ⊥ ↔ 0 < q z := by
  rw [logPotential_eq]
  rcases lt_trichotomy (q z) 0 with h | h | h
  · rw [EReal.coe_mul_bot_of_neg h]
    simp [h.le]
  · simp [h]
  · rw [EReal.coe_mul_bot_of_pos h]
    simp [h]

/-- The potential is `+∞` exactly at the points of negative charge. -/
theorem logPotential_eq_top_iff {q : ℂ →₀ ℝ} {z : ℂ} : logPotential q z = ⊤ ↔ q z < 0 := by
  rw [logPotential_eq]
  rcases lt_trichotomy (q z) 0 with h | h | h
  · rw [EReal.coe_mul_bot_of_neg h]
    simp [h]
  · simp [h]
  · rw [EReal.coe_mul_bot_of_pos h]
    simp [h.le]

/-- The potential is harmonic away from the charged points. -/
theorem harmonicAt_logPotential {q : ℂ →₀ ℝ} {z : ℂ} (hz : z ∉ q.support) :
    HarmonicAt (fun w => (logPotential q w).toReal) z := by
  have hev : (fun w => (logPotential q w).toReal) =ᶠ[nhds z]
      fun w => q.sum fun p m => m * log ‖w - p‖ := by
    filter_upwards [q.support.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw
    rw [logPotential_of_notMem hw, EReal.toReal_coe]
  rw [harmonicAt_congr_nhds hev]
  have hsum : ∀ s : Finset ℂ, z ∉ s → HarmonicAt (fun w => ∑ p ∈ s, q p * log ‖w - p‖) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      intro hzs
      rw [Finset.mem_insert, not_or] at hzs
      simp only [Finset.sum_insert hp]
      exact ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
        (sub_ne_zero.2 hzs.1)).const_smul.add (ih hzs.2)
  exact hsum _ hz

/-- For charges that are not negative the potential is the integral of `log |z - w|` against the
discrete measure with these masses. -/
theorem integral_log_eq_logPotential {q : ℂ →₀ ℝ} (hq : ∀ p, 0 ≤ q p) {z : ℂ}
    (hz : z ∉ q.support) :
    ((∫ w, log ‖z - w‖ ∂(∑ p ∈ q.support, ENNReal.ofReal (q p) • Measure.dirac p) : ℝ) : EReal) =
      logPotential q z := by
  rw [logPotential_of_notMem hz, integral_finsetSum_measure fun p _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq p), smul_eq_mul]

/-- Unit charges at the elements of a multiset have the sum of their potentials. -/
theorem logPotential_toFinsupp (s : Multiset ℂ) (z : ℂ) :
    logPotential (s.toFinsupp.mapRange Nat.cast Nat.cast_zero) z =
      (s.map fun p => ENNReal.log (edist z p)).sum := by
  rw [logPotential, Finsupp.sum_mapRange_index fun p => by simp, Finsupp.sum,
    Multiset.toFinsupp_support, Finset.sum_multiset_map_count]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Multiset.toFinsupp_apply, EReal.nsmul_eq_mul, EReal.coe_natCast]

/-- Unit charges at the roots of a monic polynomial `P`, counted with multiplicity, have the
potential `log |P|`, also at the roots. -/
theorem logPotential_roots {P : ℂ[X]} (hP : P.Monic) (z : ℂ) :
    logPotential (P.roots.toFinsupp.mapRange Nat.cast Nat.cast_zero) z =
      ENNReal.log ‖P.eval z‖ₑ := by
  have hprod : ∀ s : Multiset ℂ, ENNReal.log ‖((s.map fun a => X - C a).prod).eval z‖ₑ =
      (s.map fun p => ENNReal.log (edist z p)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, enorm_mul, ENNReal.log_mul_add, ih,
        Multiset.map_cons, Multiset.sum_cons, edist_eq_enorm_sub, eval_sub, eval_X, eval_C]
  rw [logPotential_toFinsupp, ← hprod,
    ← (IsAlgClosed.splits P).eq_prod_roots_of_monic hP]

/-- The potential of a unit charge at the origin is `1` at distance `e`. -/
theorem logPotential_unit : logPotential (Finsupp.single 0 1) (exp 1 : ℝ) = 1 := by
  rw [logPotential_single, mul_log_edist (by simp [Complex.exp_ne_zero])]
  simp [Complex.norm_exp]

/-- Opposite unit charges at `1` and `-1` have the potential `-log 2` at `3`. -/
theorem logPotential_dipole :
    logPotential (Finsupp.single 1 1 + Finsupp.single (-1) (-1)) 3 = ((-log 2 : ℝ) : EReal) := by
  rw [logPotential, Finsupp.sum_add_index_of_disjoint, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), mul_log_edist (by norm_num), mul_log_edist (by norm_num),
    ← EReal.coe_add]
  · congr 1
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
    norm_num
    linarith
  · exact (Finsupp.support_single_disjoint one_ne_zero (by norm_num)).2 (by norm_num)

end Published2.PotentialTheory.Sanity
