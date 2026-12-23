import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.Lemmas.ExtendedBloch.Cut
import Canon.Lemmas.ExtendedBloch.FiveTerm
import Canon.Ptolemy.Regulator
import Canon.StateIntegral.Dilogarithm

/-!
# Tests for the regulator

It is the page's expression on every lift, it is continuous, and it extends in exactly one way to
a homomorphism on the extended pre-Bloch group. It reduces to the extended Rogers dilogarithm, and
it tells apart lifts that agree modulo `π²`: moving both logarithms by `2πi` over `1/2` adds `2π²`.
It agrees with the dilogarithm of flattenings (`regulator_extendedRogers`) and with that of the
state integrals (`regulator_eq_rogersDilogAt`).
-/

noncomputable section

namespace ExtendedBlochRegulatorSanity

open ExtendedBloch Complex
open scoped Real

/-- On the lift `[z; p, q]` with `p = 2a` and `q = 2b` it is the page's formula. -/
theorem regulator_lift (w : Cover) (a b : ℤ)
    (h₀ : w.1.1 = Complex.log w.proj + 2 * a * π * I)
    (h₁ : w.1.2 = Complex.log (1 - w.proj) + 2 * b * π * I) :
    regulator w = QuotientAddGroup.mk (dilog w.proj +
      (Complex.log w.proj + 2 * a * π * I) * (Complex.log (1 - w.proj) - 2 * b * π * I) / 2 -
        (π : ℂ) ^ 2 / 6) := by
  rw [regulator]
  congr 1
  rw [h₀, h₁]
  ring

/-- It is continuous, so that the cut `(1, ∞)` of the dilogarithm leaves no trace. -/
theorem continuous_regulator : Continuous regulator := by
  rw [show regulator = fun w : Cover => RogersSheets.value w.1 from
    funext fun w => (RogersSheets.value_eq_mk_sheet w.2).symm]
  exact RogersSheets.continuousOn_value.domRestrict

/-- Its alternating sum over the five flattenings of a lifted five-term relation is zero. -/
theorem sum_regulator_eq_zero {w : Fin 5 → Cover} (hw : IsLiftedFiveTerm w) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • regulator (w i) = 0 := by
  obtain ⟨-, h2, h3, h4, k3, k4⟩ := hw
  have e : ∀ v : Cover, regulator v = RogersSheets.value v.1 := fun v =>
    (RogersSheets.value_eq_mk_sheet v.2).symm
  have h := RogersSheets.fiveSum_eq_zero (a := (w 0).1.1) (b := (w 0).1.2) (c := (w 1).1.1)
    (d := (w 1).1.2) (e := (w 2).1.2) (w 0).2 (w 1).2 (by rw [← h2]; exact (w 2).2)
  rw [RogersSheets.fiveSum, ← h2, show (w 2).1.1 + (w 0).1.2 - (w 1).1.2 = (w 3).1.1 by rw [h3, h2],
    ← k3, ← h4, show (w 3).1.2 + (w 0).1.1 = (w 4).1.2 by rw [k3, k4]] at h
  simp only [Prod.mk.eta, ← e] at h
  rw [Fin.sum_univ_five]
  simpa [sub_eq_add_neg] using h

/-- It is the restriction to the generators of a unique homomorphism on the extended pre-Bloch
group, and so gives a homomorphism on the extended Bloch group. -/
theorem existsUnique_regulator_hom :
    ∃! R : PreBlochGroup →+ ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2),
      ∀ w, R (PreBlochGroup.symbol w) = regulator w := by
  have hle : fiveTermRelations ≤ (Finsupp.liftAddHom fun w => zmultiplesHom
      (ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) (regulator w)).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨w, hw, rfl⟩
    simpa [AddMonoidHom.mem_ker] using sum_regulator_eq_zero hw
  refine ⟨QuotientAddGroup.lift fiveTermRelations _ hle, fun w => ?_, fun R hR => ?_⟩
  · simp [PreBlochGroup.symbol, PreBlochGroup.mk]
  · refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext' fun w => ?_)
    ext
    simpa [PreBlochGroup.symbol, PreBlochGroup.mk] using hR w

/-- Modulo `π²` it is the extended Rogers dilogarithm. -/
theorem regulator_mod_pi_sq (w : Cover) :
    ∃ x : ℂ, regulator w = QuotientAddGroup.mk x ∧ rogers w = QuotientAddGroup.mk x :=
  ⟨_, rfl, rfl⟩

/-- Modulo `π²` it is the value of the flattening with the same logarithms, the second negated. -/
theorem regulator_extendedRogers (w : Cover) (F : FlattenedBloch.Flattening) (hp : Even F.p)
    (hq : Even F.q) (h₀ : F.logParam 0 = w.1.1) (h₁ : F.logParam 1 = -w.1.2) :
    ∃ x : ℂ, regulator w = QuotientAddGroup.mk x ∧
      FiniteTypeFoundations.extendedRogers F = QuotientAddGroup.mk x := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have h₂ : w.1.2 = -F.logParam 1 := by rw [h₁, neg_neg]
  have hz : w.proj = F.z.1 := by
    rw [Cover.proj, ← h₀, show F.logParam 0 = Complex.log F.z.1 + a * (2 * π * I) by
      simp only [FlattenedBloch.Flattening.logParam, Matrix.cons_val_zero, ha]; push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_log F.z.2.1]
  rw [FiniteTypeFoundations.extendedRogers, hz, ← h₀, h₂, QuotientAddGroup.eq,
    AddSubgroup.mem_zmultiples_iff]
  refine ⟨-(2 * a * b), ?_⟩
  simp only [FlattenedBloch.Flattening.logParam, Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb,
    zsmul_eq_mul]
  push_cast
  linear_combination (-(2 * a * b * (π : ℂ) ^ 2)) * I_sq

/-- Where the second logarithm is the principal one it is the Rogers dilogarithm of the state
integrals, lifted by the first logarithm. -/
theorem regulator_eq_rogersDilogAt (w : Cover) (h : w.1.2 = Complex.log (1 - w.proj)) :
    regulator w = QuotientAddGroup.mk (rogersDilogAt w.proj w.1.1) := by
  rw [regulator, rogersDilogAt, h]
  congr 1
  ring

/-- The point over `1/2` with logarithms moved by `2πi a` and `2πi b`. -/
def halfLift (a b : ℤ) : Cover :=
  ⟨(-(Real.log 2 : ℂ) + a * (2 * π * I), -(Real.log 2 : ℂ) + b * (2 * π * I)), by
    simp [exp_add, exp_int_mul_two_pi_mul_I, exp_neg, Complex.exp_log]
    norm_num⟩

/-- All these points lie over `1/2`. -/
theorem halfLift_proj (a b : ℤ) : (halfLift a b).proj = 1 / 2 := by
  simp [Cover.proj, halfLift, exp_add, exp_int_mul_two_pi_mul_I, exp_neg, Complex.exp_log,
    Complex.exp_log]

/-- The principal logarithm of `1/2`. -/
theorem log_half : Complex.log (1 - 1 / 2) = -(Real.log 2 : ℂ) := by
  rw [show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_log (by norm_num)]
  rw [one_div, Real.log_inv]
  push_cast
  rfl

/-- Moving both logarithms over `1/2` by `2πi` changes the regulator, by `2π²`. -/
theorem regulator_halfLift_ne : regulator (halfLift 1 1) ≠ regulator (halfLift 0 0) := by
  intro h
  rw [regulator, regulator, QuotientAddGroup.eq, halfLift_proj, halfLift_proj, log_half,
    AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨m, hm⟩ := h
  simp only [halfLift, Int.cast_zero, Int.cast_one, zsmul_eq_mul] at hm
  have hm' : ((4 * m + 2 : ℤ) : ℂ) * (π : ℂ) ^ 2 = 0 := by
    push_cast
    linear_combination hm + (2 * (π : ℂ) ^ 2) * I_sq
  rcases mul_eq_zero.1 hm' with h | h
  · have : 4 * m + 2 = 0 := by exact_mod_cast h
    omega
  · exact pow_ne_zero 2 (ofReal_ne_zero.2 Real.pi_ne_zero) h

/-- Over `1/2` the lifts with `(p, q) = (2 a + 2, 2 a)` all have the regulator of `(2, 0)`: their
values before the reduction differ by `2 a (a + 1) π²`, a multiple of `4π²` and for `a = 1`
exactly `4π²`. -/
theorem regulator_halfLift_succ (a : ℤ) :
    regulator (halfLift (a + 1) a) = regulator (halfLift 1 0) := by
  obtain ⟨c, hc⟩ : 2 ∣ a * (a + 1) := (Int.even_mul_succ_self a).two_dvd
  simp only [regulator, halfLift_proj, log_half]
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-c, ?_⟩)
  have hc' : (a : ℂ) * ((a : ℂ) + 1) = 2 * (c : ℂ) := by exact_mod_cast hc
  simp only [halfLift, Int.cast_add, Int.cast_one, Int.cast_zero, Int.cast_neg, zsmul_eq_mul]
  linear_combination (-2 * (π : ℂ) ^ 2 * (a : ℂ) * ((a : ℂ) + 1)) * I_sq +
    2 * (π : ℂ) ^ 2 * hc'

/-- Moving the first logarithm alone changes it by `πi` times the logarithm of `1/2`. -/
theorem regulator_halfLift_first :
    regulator (halfLift 1 0) = regulator (halfLift 0 0) +
      QuotientAddGroup.mk (-(π * I) * (Real.log 2 : ℂ)) := by
  rw [regulator, regulator, halfLift_proj, halfLift_proj, log_half, ← QuotientAddGroup.mk_add]
  congr 1
  simp only [halfLift, Int.cast_zero, Int.cast_one]
  ring

end ExtendedBlochRegulatorSanity

end
