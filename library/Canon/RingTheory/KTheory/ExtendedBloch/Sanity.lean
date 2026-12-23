/-
Tests for the extended Bloch group and the extended Rogers dilogarithm.
-/
import Canon.RingTheory.KTheory.ExtendedBloch
import Canon.RingTheory.KTheory.PreBloch
import Canon.RingTheory.KTheory.PreBloch.Sanity
import Canon.RingTheory.KTheory.FlattenedBloch
import Canon.Ptolemy.Regulator
import Canon.StateIntegral.Dilogarithm
import Canon.Lemmas.ExtendedBloch.Chi
import Canon.Lemmas.ExtendedBloch.Reflection
import Canon.Lemmas.ExtendedBloch.RegulatorHom
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Cover
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the extended Bloch group

The principal logarithms at `0 < y < x < 1` give lifted five-term configurations, which are kept
by exactly the translations of the source. `ν` is tied to the map on the pre-Bloch group by the
exponential, the change of a lift is `χ` of Zickert's lemma, and the extended Bloch group has
elements on which the extended Rogers dilogarithm does not vanish. That function is continuous, is
given back as Neumann's `R(z; p, q)`, kills the five-term relations and has the values `-π²/12`
over `1/2` and the reflection `R(e, f) + R(f, e) = -π²/6` over every `z`.  The group consists of the
elements that go to the extended Bloch group on flattenings of every parity.
-/

namespace ExtendedBlochSanity

open ExtendedBloch Complex
open scoped Real

/-- The point of `Ĉ` given by the real logarithms of `t` and `1 - t`, for `0 < t < 1`. -/
noncomputable def realPoint (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) : Cover :=
  ⟨((Real.log t : ℂ), (Real.log (1 - t) : ℂ)), by
    simp only [← ofReal_exp, Real.exp_log h₀, Real.exp_log (sub_pos.2 h₁)]
    push_cast
    ring⟩

theorem realPoint_proj (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) :
    (realPoint t h₀ h₁).proj = (t : ℂ) := by
  simp [realPoint, Cover.proj, ← ofReal_exp, Real.exp_log h₀]

/-- For `0 < y < x < 1` the five real points of the relation form a lifted five-term
configuration. -/
theorem exists_isLiftedFiveTerm (x y : ℝ) (hy : 0 < y) (hyx : y < x) (hx : x < 1) :
    ∃ w : Fin 5 → Cover, IsLiftedFiveTerm w ∧ (w 0).1 = ((Real.log x : ℂ), (Real.log (1 - x) : ℂ))
      ∧ (w 1).1 = ((Real.log y : ℂ), (Real.log (1 - y) : ℂ)) := by
  have hx₀ : 0 < x := hy.trans hyx
  have h1x : 0 < 1 - x := sub_pos.2 hx
  have h1y : 0 < 1 - y := by linarith
  have hxy : 0 < x - y := sub_pos.2 hyx
  have e₃ : (1 - x⁻¹) / (1 - y⁻¹) = y * (1 - x) / (x * (1 - y)) := by
    rw [show (1 : ℝ) - x⁻¹ = -(1 - x) / x by field_simp; ring,
      show (1 : ℝ) - y⁻¹ = -(1 - y) / y by field_simp; ring]
    field_simp
  have b₃ : 1 - y * (1 - x) / (x * (1 - y)) = (x - y) / (x * (1 - y)) := by
    field_simp; ring
  have b₄ : 1 - (1 - x) / (1 - y) = (x - y) / (1 - y) := by
    field_simp; ring
  have b₂ : 1 - y / x = (x - y) / x := by
    field_simp
  have p₃ : 0 < y * (1 - x) / (x * (1 - y)) := by positivity
  have q₃ : y * (1 - x) / (x * (1 - y)) < 1 :=
    sub_pos.1 (by rw [b₃]; positivity)
  refine ⟨![realPoint x hx₀ hx, realPoint y hy (by linarith),
    realPoint (y / x) (by positivity) (by rw [div_lt_one hx₀]; exact hyx),
    realPoint _ p₃ q₃,
    realPoint ((1 - x) / (1 - y)) (by positivity) (by rw [div_lt_one h1y]; linarith)],
    ⟨⟨(x : ℂ), (y : ℂ), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact_mod_cast hx₀.ne'
  · exact_mod_cast hx.ne
  · exact_mod_cast hy.ne'
  · exact_mod_cast (show y ≠ 1 by linarith)
  · exact_mod_cast hyx.ne'
  · intro i
    fin_cases i <;> simp [realPoint_proj]
    rw [show ((1 : ℂ) - (x : ℂ)⁻¹) / (1 - (y : ℂ)⁻¹) = (((1 - x⁻¹) / (1 - y⁻¹) : ℝ) : ℂ) by
      push_cast; ring, e₃]
    push_cast
    ring
  all_goals
    simp only [realPoint, Matrix.cons_val, b₂, b₃, b₄]
    norm_num [Real.log_mul, Real.log_div, hx₀.ne', hy.ne', h1x.ne', h1y.ne', hxy.ne']
    try ring

/-- The five identities alone make a lifted five-term configuration. -/
theorem isLiftedFiveTerm_iff (w : Fin 5 → Cover) : IsLiftedFiveTerm w ↔
    (w 2).1.1 = (w 1).1.1 - (w 0).1.1 ∧
      (w 3).1.1 = (w 1).1.1 - (w 0).1.1 + (w 0).1.2 - (w 1).1.2 ∧
      (w 4).1.1 = (w 0).1.2 - (w 1).1.2 ∧
      (w 3).1.2 = (w 2).1.2 - (w 1).1.2 ∧
      (w 4).1.2 = (w 2).1.2 - (w 1).1.2 + (w 0).1.1 := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨h₂, h₃, h₄, -, -⟩ := h
  have hne : ∀ i, (w i).proj ≠ 1 := fun i h => by
    have := (w i).2
    simp only [Cover.proj] at h
    rw [h] at this
    simp at this
  have h1 : ∀ i, Complex.exp (w i).1.2 = 1 - (w i).proj := fun i => by
    rw [Cover.proj]; linear_combination (w i).2
  refine ⟨(w 0).proj, (w 1).proj, exp_ne_zero _, hne 0, exp_ne_zero _, hne 1, fun h => ?_,
    fun i => ?_⟩
  · exact hne 2 (by rw [Cover.proj, h₂, Complex.exp_sub]; exact (div_eq_one_iff_eq (exp_ne_zero _)).2 h.symm)
  · fin_cases i
    · rfl
    · rfl
    · simp [Cover.proj, h₂, Complex.exp_sub]
    · have a := exp_ne_zero (w 0).1.1
      have b := exp_ne_zero (w 1).1.1
      have c : (1 : ℂ) - (w 1).proj ≠ 0 := sub_ne_zero.2 (hne 1).symm
      simp only [Cover.proj] at c
      simp [Cover.proj, h₃, Complex.exp_sub, Complex.exp_add, h1]
      have d : exp (w 1).1.1 - 1 ≠ 0 := sub_ne_zero.2 (hne 1)
      field_simp
      ring
    · simp [Cover.proj, h₄, Complex.exp_sub, h1]

/-- The point over `1/2` with both logarithms real. -/
noncomputable def half : Cover :=
  realPoint (1 / 2) (by norm_num) (by norm_num)

/-- A constant family is not a lifted five-term configuration. -/
theorem not_isLiftedFiveTerm_const (w : Cover) : ¬ IsLiftedFiveTerm fun _ => w := by
  rintro ⟨⟨x, y, -, -, -, -, hxy, h⟩, -⟩
  exact hxy (by rw [← show w.proj = x from h 0, show w.proj = y from h 1])

/-- The translate of a point of `Ĉ` by `(2πi a, 2πi b)`. -/
noncomputable def shift (a b : ℤ) (w : Cover) : Cover :=
  ⟨(w.1.1 + a * (2 * π * I), w.1.2 + b * (2 * π * I)), by
    simp only [Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    exact w.2⟩

/-- Changing a single logarithm of the last point by `2πi` destroys a lifted five-term
configuration, whichever of the two it is. -/
theorem not_isLiftedFiveTerm_update (w : Fin 5 → Cover) (hw : IsLiftedFiveTerm w) :
    ¬ IsLiftedFiveTerm (Function.update w 4 (shift 1 0 (w 4))) ∧
      ¬ IsLiftedFiveTerm (Function.update w 4 (shift 0 1 (w 4))) := by
  obtain ⟨-, -, -, h₄, -, k₄⟩ := hw
  constructor
  · rintro ⟨-, -, -, h, -, -⟩
    simp [shift, Function.update, ← h₄] at h
  · rintro ⟨-, -, -, -, -, h⟩
    simp [shift, Function.update, ← k₄] at h

/-- A lifted five-term relation is zero in the extended pre-Bloch group. -/
theorem mk_fiveTerm (w : Fin 5 → Cover) (hw : IsLiftedFiveTerm w) :
    PreBlochGroup.mk (∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (w i) 1) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨w, hw, rfl⟩)

/-- `ν` sends a generator to the wedge of its two logarithms. -/
theorem nu_single (w : Cover) :
    nu (PreBlochGroup.mk (Finsupp.single w 1)) = exteriorPower.ιMulti ℤ 2 ![w.1.1, w.1.2] := by
  rw [nu, PreBlochGroup.mk, QuotientAddGroup.mk'_apply]
  erw [QuotientAddGroup.lift_mk]
  simp

/-- The alternating form `Re a Im b - Im a Re b` on the additive group of `ℂ`. -/
noncomputable def areaForm : ℂ [⋀^Fin 2]→ₗ[ℤ] ℝ :=
  { MultilinearMap.mk' (fun v : Fin 2 → ℂ => (v 0).re * (v 1).im - (v 0).im * (v 1).re)
      (fun v i x y => by fin_cases i <;> simp <;> ring)
      (fun v i c x => by fin_cases i <;> simp <;> ring) with
    map_eq_zero_of_eq' := fun v i j h hij => by
      fin_cases i <;> fin_cases j <;> simp_all <;> ring }

/-- The point `(πi, log 2)` over `z = -1`. -/
noncomputable def overNegOne : Cover :=
  ⟨((π : ℂ) * I, (Real.log 2 : ℂ)), by
    rw [exp_pi_mul_I, ← ofReal_exp, Real.exp_log two_pos]
    norm_num⟩

/-- `ν` is not zero, so the extended pre-Bloch group is not zero. -/
theorem nu_overNegOne_ne_zero : nu (PreBlochGroup.mk (Finsupp.single overNegOne 1)) ≠ 0 := by
  rw [nu_single]
  intro h
  have h' := congrArg (exteriorPower.alternatingMapLinearEquiv areaForm) h
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_zero] at h'
  have h₂ : (π : ℝ) * Real.log 2 ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (Real.log_pos one_lt_two).ne'
  simp [areaForm, overNegOne, Complex.log_re] at h'
  norm_num at h'

/-- A single generator is not a combination of the relations. -/
theorem single_overNegOne_notMem : Finsupp.single overNegOne 1 ∉ fiveTermRelations := fun h =>
  nu_overNegOne_ne_zero (by
    rw [show PreBlochGroup.mk (Finsupp.single overNegOne 1) = 0 from
      (QuotientAddGroup.eq_zero_iff _).2 h, map_zero])

/-- The extended pre-Bloch group has more than one element. -/
theorem nontrivial_preBlochGroup : Nontrivial PreBlochGroup :=
  ⟨⟨PreBlochGroup.mk (Finsupp.single overNegOne 1), 0,
    fun h => nu_overNegOne_ne_zero (by rw [h, map_zero])⟩⟩

/-- The class of a combination is onto. -/
theorem mk_surjective : Function.Surjective PreBlochGroup.mk :=
  QuotientAddGroup.mk'_surjective _

/-- The cross-ratio of the point over `1/2` is `1/2`, that of any point is neither `0` nor `1`,
and the second coordinate is a logarithm of its complement. -/
theorem proj_spec (w : Cover) :
    half.proj = 1 / 2 ∧ w.proj ≠ 0 ∧ w.proj ≠ 1 ∧ Complex.exp w.1.2 = 1 - w.proj := by
  have e : Complex.exp w.1.2 = 1 - w.proj := by rw [Cover.proj]; linear_combination w.2
  refine ⟨?_, exp_ne_zero _, fun h => exp_ne_zero w.1.2 (by rw [e, h, sub_self]), e⟩
  rw [half, realPoint_proj]
  norm_num

/-- The extended Bloch group is not the whole extended pre-Bloch group. -/
theorem overNegOne_not_mem :
    PreBlochGroup.mk (Finsupp.single overNegOne 1) ∉ blochGroup :=
  nu_overNegOne_ne_zero

/-- The real point over `1/2`, whose logarithms are equal, lies in the extended Bloch group. -/
theorem half_mem : PreBlochGroup.mk (Finsupp.single half 1) ∈ blochGroup := by
  show nu _ = 0
  rw [nu_single]
  refine (exteriorPower.ιMulti ℤ 2).map_eq_zero_of_eq ![half.1.1, half.1.2] (i := 0) (j := 1) ?_
    (by decide)
  norm_num [half, realPoint]

/-- Over `z` with principal `w₁`, the extended Rogers dilogarithm is the class of the Rogers
dilogarithm on the sheet of `w₀`. -/
theorem rogers_eq_rogersDilogAt (w : Cover) (h : w.1.2 = Complex.log (1 - w.proj)) :
    rogers w = QuotientAddGroup.mk (rogersDilogAt w.proj w.1.1) := by
  rw [rogers, rogersDilogAt, h]
  congr 1
  ring

/-- On the lift by `(2πi a, 2πi b)` of the principal point it is the page's `R(z; p, q)` with
`p = 2a` and `q = -2b`. -/
theorem rogers_shift (w : Cover) (h₀ : w.1.1 = Complex.log w.proj)
    (h₁ : w.1.2 = Complex.log (1 - w.proj)) (a b : ℤ) :
    rogers (shift a b w) = QuotientAddGroup.mk (dilog w.proj
      + Complex.log w.proj * Complex.log (1 - w.proj) / 2
      + π * I * (a * Complex.log (1 - w.proj) - b * Complex.log w.proj)
      - (π : ℂ) ^ 2 / 6) := by
  have hp : (shift a b w).proj = w.proj := by
    simp [Cover.proj, shift, Complex.exp_add, exp_int_mul_two_pi_mul_I]
  rw [rogers, hp, QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨-2 * a * b, ?_⟩
  simp only [shift, h₀, h₁, zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  linear_combination (-2 * (a : ℂ) * b * (π : ℂ) ^ 2) * I_sq

/-- The extended Rogers dilogarithm is the regulator, which has values modulo `4π²`, reduced
modulo `π²`. -/
theorem rogers_eq_regulator_mod (w : Cover) (x : ℂ) (h : regulator w = QuotientAddGroup.mk x) :
    rogers w = QuotientAddGroup.mk x := by
  rw [regulator, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [rogers, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨4 * k, ?_⟩
  rw [← hk, zsmul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

/-- A point of `Ĉ` has the logarithm of the complement of its cross-ratio as second coordinate. -/
theorem exp_snd_eq : ∀ w : Cover, Complex.exp w.1.2 = 1 - w.proj :=
  fun w => by rw [Cover.proj]; linear_combination w.2

/-- The cross-ratios of the points of `Ĉ` are exactly the numbers other than `0` and `1`. -/
theorem exists_proj_eq_iff : ∀ z : ℂ, (∃ w : Cover, w.proj = z) ↔ z ≠ 0 ∧ z ≠ 1 := by
  intro z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨(proj_spec w).2.1, (proj_spec w).2.2.1⟩
  · rintro ⟨h₀, h₁⟩
    refine ⟨⟨(Complex.log z, Complex.log (1 - z)), ?_⟩, ?_⟩
    · rw [Complex.exp_log h₀, Complex.exp_log (sub_ne_zero.2 h₁.symm), add_sub_cancel]
    · simp [Cover.proj, Complex.exp_log h₀]

/-- The cross-ratio of a point with first logarithm `πi` is `-1`. -/
theorem proj_of_fst_eq_pi : ∀ w : Cover, w.1.1 = (π : ℂ) * I → w.proj = -1 :=
  fun w h => by rw [Cover.proj, h, exp_pi_mul_I]

/-- The points of `Ĉ` over `z` are exactly the flattenings `[z; p, q]` with even `p` and `q`, each
once: `(Log z + p π i, Log (1 - z) + q π i)`. -/
theorem existsUnique_even_flattening (w : Cover) : ∃! c : ℤ × ℤ,
    w.1.1 = Complex.log w.proj + (2 * c.1 : ℤ) * (π : ℂ) * I ∧
      w.1.2 = Complex.log (1 - w.proj) + (2 * c.2 : ℤ) * (π : ℂ) * I := by
  have h0 : w.proj ≠ 0 := exp_ne_zero _
  have h1 : (1 : ℂ) - w.proj ≠ 0 := by rw [← exp_snd_eq w]; exact exp_ne_zero _
  obtain ⟨a, ha⟩ := exp_eq_exp_iff_exists_int.1
    (show exp w.1.1 = exp (Complex.log w.proj) by rw [exp_log h0]; rfl)
  obtain ⟨b, hb⟩ := exp_eq_exp_iff_exists_int.1
    (show exp w.1.2 = exp (Complex.log (1 - w.proj)) by rw [exp_log h1, exp_snd_eq w])
  refine ⟨(a, b), ⟨?_, ?_⟩, ?_⟩
  · rw [ha]; push_cast; ring
  · rw [hb]; push_cast; ring
  · rintro ⟨a', b'⟩ ⟨ha', hb'⟩
    have hpi : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
    have ea : (a' : ℂ) * (2 * π * I) = a * (2 * π * I) := by
      push_cast at ha'; linear_combination ha - ha'
    have eb : (b' : ℂ) * (2 * π * I) = b * (2 * π * I) := by
      push_cast at hb'; linear_combination hb - hb'
    exact Prod.ext (Int.cast_injective (mul_right_cancel₀ hpi ea))
      (Int.cast_injective (mul_right_cancel₀ hpi eb))

/-- Conversely every such pair of logarithms is a point of `Ĉ`, and the odd ones are none. -/
theorem flattening_mem_iff (z : ℂ) (h₀ : z ≠ 0) (h₁ : z ≠ 1) (p q : ℤ) :
    (∃ w : Cover, w.1 = (Complex.log z + p * (π : ℂ) * I,
        Complex.log (1 - z) + q * (π : ℂ) * I)) ↔ Even p ∧ Even q := by
  have e : (∃ w : Cover, w.1 = (Complex.log z + p * (π : ℂ) * I,
      Complex.log (1 - z) + q * (π : ℂ) * I)) ↔
      exp (Complex.log z + p * (π : ℂ) * I) + exp (Complex.log (1 - z) + q * (π : ℂ) * I) = 1 :=
    ⟨fun ⟨w, hw⟩ => by simpa [hw] using w.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rw [e]
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h₁)
  rw [exp_add, exp_add, exp_log h₀, exp_log h1, mul_assoc (p : ℂ), mul_assoc (q : ℂ),
    exp_int_mul, exp_int_mul, exp_pi_mul_I]
  rcases Int.even_or_odd p with hp | hp <;> rcases Int.even_or_odd q with hq | hq <;>
    rw [hp.neg_one_zpow, hq.neg_one_zpow] <;> constructor <;> intro h
  · exact ⟨hp, hq⟩
  · ring
  · exact absurd (by linear_combination -h / 2 : (1 : ℂ) - z = 0) h1
  · exact absurd h.2 (Int.not_even_iff_odd.2 hq)
  · exact absurd (by linear_combination -h / 2 : z = 0) h₀
  · exact absurd h.1 (Int.not_even_iff_odd.2 hp)
  · exact absurd (show (2 : ℂ) = 0 by linear_combination -h) two_ne_zero
  · exact absurd h.1 (Int.not_even_iff_odd.2 hp)

/-- Translating a lifted five-term configuration by periods gives one exactly for the translations
of the subgroup `V` of the source. -/
theorem isLiftedFiveTerm_shift_iff (w : Fin 5 → Cover) (hw : IsLiftedFiveTerm w)
    (a b : Fin 5 → ℤ) : IsLiftedFiveTerm (fun i => shift (a i) (b i) (w i)) ↔
      a 2 = a 1 - a 0 ∧ a 3 = a 1 - a 0 + b 0 - b 1 ∧ a 4 = b 0 - b 1 ∧
        b 3 = b 2 - b 1 ∧ b 4 = b 2 - b 1 + a 0 := by
  obtain ⟨h₂, h₃, h₄, k₃, k₄⟩ := (isLiftedFiveTerm_iff w).1 hw
  have key : ∀ {u v : ℂ} {m n : ℤ}, u = v →
      (u + m * (2 * π * I) = v + n * (2 * π * I) ↔ m = n) := by
    rintro u v m n rfl
    simp
  rw [isLiftedFiveTerm_iff]
  simp only [shift]
  constructor
  · rintro ⟨g₂, g₃, g₄, l₃, l₄⟩
    exact ⟨(key h₂).1 (g₂.trans (by push_cast; ring)), (key h₃).1 (g₃.trans (by push_cast; ring)),
      (key h₄).1 (g₄.trans (by push_cast; ring)), (key k₃).1 (l₃.trans (by push_cast; ring)),
      (key k₄).1 (l₄.trans (by push_cast; ring))⟩
  · rintro ⟨g₂, g₃, g₄, l₃, l₄⟩
    exact ⟨((key h₂).2 g₂).trans (by push_cast; ring), ((key h₃).2 g₃).trans (by push_cast; ring),
      ((key h₄).2 g₄).trans (by push_cast; ring), ((key k₃).2 l₃).trans (by push_cast; ring),
      ((key k₄).2 l₄).trans (by push_cast; ring)⟩

/-- The first point of a lifted configuration may lie on any sheet over `1/2`. -/
theorem exists_isLiftedFiveTerm_sheet (a b : ℤ) :
    ∃ w : Fin 5 → Cover, IsLiftedFiveTerm w ∧
      (w 0).1 = ((Real.log (1 / 2) : ℂ) + a * (2 * π * I),
        (Real.log (1 - 1 / 2) : ℂ) + b * (2 * π * I)) := by
  obtain ⟨w, hw, e₀, -⟩ := exists_isLiftedFiveTerm (1 / 2) (1 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨_, (isLiftedFiveTerm_shift_iff w hw ![a, 0, -a, -a + b, b] ![b, 0, 0, 0, a]).2
    (by simp), ?_⟩
  simp [shift, e₀]

/-- The five equations are needed for `ν` to vanish: changing the last lift of a configuration by
`2πi` gives a non-zero wedge when that point is off the unit circle. -/
theorem nu_update_ne_zero (w : Fin 5 → Cover) (hw : IsLiftedFiveTerm w)
    (h : (w 4).1.1.re ≠ 0) :
    nu (PreBlochGroup.mk (∑ i : Fin 5,
      (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (Function.update w 4 (shift 0 1 (w 4)) i) 1)) ≠ 0 := by
  have h₀ := congrArg nu (mk_fiveTerm w hw)
  rw [map_sum, map_sum, Fin.sum_univ_five] at h₀
  simp only [map_zsmul, nu_single, map_zero] at h₀
  intro hc
  rw [map_sum, map_sum, Fin.sum_univ_five] at hc
  simp only [map_zsmul, nu_single] at hc
  have h₁ := congrArg (exteriorPower.alternatingMapLinearEquiv areaForm) h₀
  have h₂ := congrArg (exteriorPower.alternatingMapLinearEquiv areaForm) hc
  simp [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, areaForm, shift] at h₁ h₂
  refine h (mul_right_cancel₀ (b := 2 * π) (by positivity) ?_)
  linarith

/-- The value of the alternating form on `ν` over `-1`, which fixes the order and the factor of
the wedge. -/
theorem area_nu_overNegOne :
    exteriorPower.alternatingMapLinearEquiv areaForm
      (nu (PreBlochGroup.mk (Finsupp.single overNegOne 1))) = -(π * Real.log 2) := by
  rw [nu_single, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  simp [areaForm, overNegOne, Complex.log_re]

/-- The same value on the generator of the point over `-1`: the generator has the logarithms in
the order of the point. -/
theorem area_nu_symbol :
    exteriorPower.alternatingMapLinearEquiv areaForm (nu (PreBlochGroup.symbol overNegOne)) =
      -(π * Real.log 2) :=
  area_nu_overNegOne

/-- The shape below a point of `Ĉ`. -/
noncomputable def shapeOf (w : Cover) : PreBloch.Shape :=
  ⟨w.proj, (proj_spec w).2.1, (proj_spec w).2.2.1⟩

/-- The exponential as a homomorphism to the units, written additively. -/
noncomputable def expHom : ℂ →ₗ[ℤ] Additive ℂˣ :=
  (AddMonoidHom.mk' (fun z => Additive.ofMul (Units.mk0 (exp z) (exp_ne_zero z)))
    fun a b => Additive.toMul.injective (Units.ext (exp_add a b))).toIntLinearMap

/-- The middle square of the source's diagram: forgetting the logarithms is a surjection onto the
pre-Bloch group, it turns `ν` into `exp ∧ exp` of it, doubled as in the definition used for the
pre-Bloch group, and so it maps the extended Bloch group into the Bloch group. -/
theorem exists_toPreBloch : ∃ φ : PreBlochGroup →+ PreBloch.Group,
    (∀ w, φ (PreBlochGroup.mk (Finsupp.single w 1)) = PreBloch.Group.symbol (shapeOf w)) ∧
      Function.Surjective φ ∧
      (∀ x, PreBloch.nu (φ x) = (2 : ℤ) • exteriorPower.map 2 expHom (nu x)) ∧
      ∀ x ∈ blochGroup, φ x ∈ PreBloch.blochGroup := by
  let φ₀ : (Cover →₀ ℤ) →+ PreBloch.Group :=
    Finsupp.liftAddHom fun w => zmultiplesHom _ (PreBloch.Group.symbol (shapeOf w))
  have hker : fiveTermRelations ≤ φ₀.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨w, ⟨⟨x, y, hx₀, hx₁, hy₀, hy₁, hxy, hp⟩, -⟩, rfl⟩
    let v : Fin 5 → OnePoint ℂ := ![((1 - y⁻¹ : ℂ) : OnePoint ℂ), ((1 - x⁻¹ : ℂ) : OnePoint ℂ),
      ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty]
    have hv : Function.Injective v := by
      intro i j h
      fin_cases i <;> fin_cases j <;>
        simp [v, sub_eq_zero, hx₀, hy₀, hx₁, hy₁, hxy, hxy.symm] at h ⊢ <;>
        (symm at h; simp [sub_eq_zero, hx₀, hy₀, hx₁, hy₁] at h)
    have hz : ∀ i, shapeOf (w i) = PreBloch.shape (v ∘ i.succAbove)
        (hv.comp Fin.succAbove_right_injective) := fun i => by
      have hy' : y - 1 ≠ 0 := sub_ne_zero.2 hy₁
      apply Subtype.ext
      show (w i).proj = _
      rw [hp]
      fin_cases i <;> simp [PreBloch.shape, PreBloch.crossRatio, PreBloch.det, PreBloch.coord, v,
        Fin.succAbove, Fin.lt_def] <;> field_simp <;> ring
    simp only [φ₀, SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum, map_zsmul,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
    simp only [PreBloch.Group.symbol, ← map_zsmul, ← map_sum, hz]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨v, hv, rfl⟩)
  have hφ : ∀ w, QuotientAddGroup.lift _ φ₀ hker (PreBlochGroup.mk (Finsupp.single w 1)) =
      PreBloch.Group.symbol (shapeOf w) := fun w => by
    show φ₀ (Finsupp.single w 1) = _
    simp [φ₀]
  have hnu : ∀ x, PreBloch.nu (QuotientAddGroup.lift _ φ₀ hker x) =
      (2 : ℤ) • exteriorPower.map 2 expHom (nu x) := by
    intro x
    obtain ⟨c, rfl⟩ := mk_surjective x
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero, zsmul_zero]
    | add c d hc hd => simp only [map_add, zsmul_add, hc, hd]
    | single w n =>
      rw [show Finsupp.single w n = n • Finsupp.single w 1 by simp, map_zsmul, map_zsmul,
        map_zsmul, map_zsmul, map_zsmul, hφ, nu_single, exteriorPower.map_apply_ιMulti,
        smul_comm (2 : ℤ) n]
      congr 1
      have hu : ((shapeOf w).units.1, (shapeOf w).units.2) = (expHom w.1.1, expHom w.1.2) :=
        Prod.ext (Additive.toMul.injective (Units.ext rfl))
          (Additive.toMul.injective (Units.ext (exp_snd_eq w).symm))
      show PreBloch.nu (QuotientAddGroup.mk' _ (Finsupp.single (shapeOf w) 1)) = _
      rw [PreBloch.nu, QuotientAddGroup.mk'_apply]
      erw [QuotientAddGroup.lift_mk]
      simp only [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
      rw [(Prod.ext_iff.1 hu).1, (Prod.ext_iff.1 hu).2]
      congr 2
      ext i
      fin_cases i <;> rfl
  refine ⟨_, hφ, ?_, hnu, fun x hx => ?_⟩
  · intro y
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add c d hc hd =>
      obtain ⟨u, hu⟩ := hc
      obtain ⟨v, hv⟩ := hd
      exact ⟨u + v, by rw [map_add, hu, hv]; rfl⟩
    | single z n =>
      obtain ⟨w, hw⟩ := (exists_proj_eq_iff z.1).2 z.2
      refine ⟨n • PreBlochGroup.mk (Finsupp.single w 1), ?_⟩
      rw [map_zsmul, hφ, show shapeOf w = z from Subtype.ext hw, PreBloch.Group.symbol,
        ← map_zsmul, Finsupp.smul_single_one, QuotientAddGroup.mk'_apply]
  · show PreBloch.nu _ = 0
    rw [hnu, show nu x = 0 from hx, map_zero, zsmul_zero]

/-- **The relations lie over those of the pre-Bloch group**: forgetting the logarithms carries the
lifted five-term relations onto the five-term relations of the pre-Bloch group. -/
theorem map_fiveTermRelations :
    fiveTermRelations.map (Finsupp.mapDomain.addMonoidHom shapeOf) =
      PreBloch.fiveTermRelations := by
  rw [PreBlochSanity.fiveTermRelations_eq, fiveTermRelations, AddMonoidHom.map_closure]
  have hsum : ∀ w : Fin 5 → Cover, Finsupp.mapDomain.addMonoidHom shapeOf
      (∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (w i) (1 : ℤ)) =
        ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (shapeOf (w i)) (1 : ℤ) := fun w => by
    simp only [map_sum, map_zsmul, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  refine congrArg AddSubgroup.closure (Set.ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨w, ⟨⟨x, y, -, -, -, -, hxy, hp⟩, -⟩, rfl⟩, rfl⟩
    have h : ∀ i, (shapeOf (w i)).1 = _ := hp
    exact ⟨fun i => shapeOf (w i), by rw [h, h]; exact hxy, by rw [h, h, h]; rfl,
      by rw [h, h, h]; rfl, by rw [h, h, h]; rfl, hsum w⟩
  · rintro ⟨s, h₁, h₂, h₃, h₄, rfl⟩
    obtain ⟨hx₀, hx₁⟩ := (s 0).2
    obtain ⟨hy₀, hy₁⟩ := (s 1).2
    have hx : exp (log (1 - (s 0).1)) = 1 - (s 0).1 := exp_log (sub_ne_zero.2 hx₁.symm)
    have hy' : 1 - (s 1).1 ≠ 0 := sub_ne_zero.2 hy₁.symm
    have hz : exp (log (1 - (s 1).1 / (s 0).1)) = 1 - (s 1).1 / (s 0).1 :=
      exp_log (sub_ne_zero.2 fun h => h₁ ((div_eq_one_iff_eq hx₀).1 h.symm).symm)
    let w : Fin 5 → Cover := ![⟨(log (s 0).1, log (1 - (s 0).1)), by
        rw [exp_log hx₀, hx]; ring⟩,
      ⟨(log (s 1).1, log (1 - (s 1).1)), by rw [exp_log hy₀, exp_log hy']; ring⟩,
      ⟨(log (s 1).1 - log (s 0).1, log (1 - (s 1).1 / (s 0).1)), by
        rw [exp_sub, exp_log hx₀, exp_log hy₀, hz]; ring⟩,
      ⟨(log (s 1).1 - log (s 0).1 + log (1 - (s 0).1) - log (1 - (s 1).1),
        log (1 - (s 1).1 / (s 0).1) - log (1 - (s 1).1)), by
        simp only [exp_sub, exp_add, exp_log hx₀, exp_log hy₀, exp_log hy', hx, hz]
        field_simp
        ring⟩,
      ⟨(log (1 - (s 0).1) - log (1 - (s 1).1),
        log (1 - (s 1).1 / (s 0).1) - log (1 - (s 1).1) + log (s 0).1), by
        simp only [exp_sub, exp_add, exp_log hx₀, exp_log hy', hx, hz]
        field_simp
        ring⟩]
    have hw : ∀ i, shapeOf (w i) = s i := fun i => by
      apply Subtype.ext
      show exp (w i).1.1 = _
      fin_cases i
      · exact exp_log hx₀
      · exact exp_log hy₀
      · simp [w, exp_sub, exp_log hx₀, exp_log hy₀, h₂]
      · simp [w, exp_sub, exp_add, exp_log hx₀, exp_log hy₀, exp_log hy', hx, h₃]
        have : (s 1).1 - 1 ≠ 0 := sub_ne_zero.2 hy₁
        field_simp
        ring
      · simp [w, exp_sub, exp_log hy', hx, h₄]
    exact ⟨_, ⟨w, (isLiftedFiveTerm_iff w).2 ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
      (hsum w).trans (by simp only [hw])⟩

/-- The configurations correspond to those of the flattenings of every parity under
`(e, f) ↦ (w₀, w₁) = (e, -f)`: the five equations are the same. -/
theorem isLiftedFiveTerm_iff_flattened (w : Fin 5 → Cover) (F : Fin 5 → FlattenedBloch.Flattening)
    (hz : ∀ i, (F i).z.1 = (w i).proj) (he : ∀ i, (F i).logParam 0 = (w i).1.1)
    (hf : ∀ i, (F i).logParam 1 = -(w i).1.2) :
    IsLiftedFiveTerm w ↔ FlattenedBloch.IsLiftedFiveTerm F := by
  simp only [IsLiftedFiveTerm, FlattenedBloch.IsLiftedFiveTerm, hz, he, hf]
  constructor
  · rintro ⟨hs, h₂, h₃, h₄, k₃, k₄⟩
    exact ⟨hs, h₂, by rw [h₃]; ring, by rw [k₃]; ring, by rw [h₄]; ring, by rw [k₄]; ring⟩
  · rintro ⟨hs, h₂, h₃, k₃, h₄, k₄⟩
    exact ⟨hs, h₂, by rw [h₃]; ring, by rw [h₄]; ring, by linear_combination -k₃,
      by linear_combination -k₄⟩

/-- The wedge is additive in each argument. -/
theorem wedge_add (u a b : ℂ) :
    exteriorPower.ιMulti ℤ 2 ![u, a + b] =
        exteriorPower.ιMulti ℤ 2 ![u, a] + exteriorPower.ιMulti ℤ 2 ![u, b] ∧
      exteriorPower.ιMulti ℤ 2 ![a + b, u] =
        exteriorPower.ιMulti ℤ 2 ![a, u] + exteriorPower.ιMulti ℤ 2 ![b, u] := by
  constructor <;> apply Subtype.ext <;> simp [Matrix.vecTail, mul_add, add_mul]

/-- Zickert's lemma and the top square of the source's diagram: a homomorphism `χ` that vanishes
at `4πi` gives every change of lift by `χ (q e - p f + 2πi p q)`, and `ν (χ e) = e ∧ 2πi`. -/
theorem exists_chi_diagram : ∃ χ : ℂ →+ PreBlochGroup, χ (4 * π * I) = 0 ∧
    (∀ (w : Cover) (p q : ℤ),
      PreBlochGroup.mk (Finsupp.single (shift p q w) 1) - PreBlochGroup.mk (Finsupp.single w 1) =
        χ (q * w.1.1 - p * w.1.2 + 2 * π * I * p * q)) ∧
    ∀ e : ℂ, nu (χ e) = exteriorPower.ιMulti ℤ 2 ![e, 2 * π * I] := by
  obtain ⟨χ, h4, hχ⟩ := exists_chi
  have hshift : ∀ (w : Cover) (p q : ℤ),
      PreBlochGroup.mk (Finsupp.single (shift p q w) 1) - PreBlochGroup.mk (Finsupp.single w 1) =
        χ (q * w.1.1 - p * w.1.2 + 2 * π * I * p * q) := fun w p q =>
    hχ w _ p q (by simp [shift]; ring) (by simp [shift]; ring)
  have hoff : ∀ e : ℂ, exp e ≠ 1 → nu (χ e) = exteriorPower.ιMulti ℤ 2 ![e, 2 * π * I] := by
    intro e he
    have h := congrArg nu (hshift ⟨(e, log (1 - exp e)), exp_add_exp_log_one_sub he⟩ 0 1)
    rw [map_sub, nu_single, nu_single] at h
    simp only [shift, Int.cast_zero, Int.cast_one, zero_mul, one_mul, add_zero, mul_zero,
      sub_zero] at h
    rw [← h, (wedge_add _ _ _).1, add_sub_cancel_left]
  refine ⟨χ, h4, hshift, fun e => ?_⟩
  obtain ⟨t, ht, het⟩ := exists_exp_ne e
  rw [show e = (e - t) + t by ring, map_add, map_add, (wedge_add _ _ _).2, hoff _ het, hoff _ ht]

/-- The additive extension of the extended Rogers dilogarithm kills the five-term relations. -/
theorem rogers_fiveTerm (w : Fin 5 → Cover) (hw : IsLiftedFiveTerm w) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • rogers (w i) = 0 := by
  have h := congrArg (fun x => modPiSq (regulatorHom x)) (mk_fiveTerm w hw)
  simpa [map_sum, map_zsmul, regulatorHom_mk, modPiSq_regulator] using h

/-- The extended Rogers dilogarithm is continuous, also over the two cuts. -/
theorem continuous_rogers_everywhere : Continuous rogers :=
  continuous_modPiSq.comp continuous_regulator

/-- The point with the logarithms in the other order, over `1 - z`. -/
noncomputable def swapPoint (w : Cover) : Cover :=
  ⟨(w.1.2, w.1.1), (add_comm _ _).trans w.2⟩

/-- The reflection `R(e, f) + R(f, e) = -π²/6`, over every `z`, those on the cuts included. -/
theorem rogers_add_rogers_swap (w : Cover) :
    rogers w + rogers (swapPoint w) = QuotientAddGroup.mk (-((π : ℂ) ^ 2 / 6)) := by
  have key : ∀ v : Cover, exp v.1.1 ∈ slitPlane →
      rogers v + rogers (swapPoint v) = QuotientAddGroup.mk (-((π : ℂ) ^ 2 / 6)) := by
    intro v hv
    have hs : 1 - exp v.1.2 ∈ slitPlane := by
      rwa [show 1 - exp v.1.2 = exp v.1.1 by linear_combination -v.2]
    rw [← modPiSq_regulator, ← modPiSq_regulator, ← map_add, regulator_eq_value,
      regulator_eq_value, RogersSheets.value_eq_sheet_swap v.2 hv]
    show modPiSq (_ + RogersSheets.value v.1.swap) = _
    rw [RogersSheets.value_eq_sheet (w := v.1.swap) hs, ← QuotientAddGroup.mk_add,
      sub_add_cancel]
    rfl
  rcases RogersSheets.mem_slitPlane_or (exp w.1.1) with h | h
  · rw [add_comm]
    exact key (swapPoint w) (by rwa [← show exp w.1.2 = 1 - exp w.1.1 from exp_snd_eq w] at h)
  · exact key w h

/-- Over `1/2`, with both logarithms real, the value is `-π²/12`. -/
theorem rogers_half : rogers half = QuotientAddGroup.mk (-((π : ℂ) ^ 2 / 12)) := by
  have hh : (1 / 2 : ℂ) ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by norm_num))
  have h := RogersSheets.principal_add_principal_one_sub hh
    (by rwa [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num])
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, RogersSheets.principal] at h
  have hl : Complex.log (1 / 2) = (Real.log (1 / 2) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_log (by norm_num)]
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, hl] at h
  rw [rogers, (proj_spec half).1, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, hl]
  congr 1
  simp only [half, realPoint, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  linear_combination h / 2

/-- Going once round `1` from the real point over `1/2` adds `πi log 2`. -/
theorem rogers_half_sheet :
    rogers (shift 0 1 half) = rogers half + QuotientAddGroup.mk (π * I * (Real.log 2 : ℂ)) := by
  rw [rogers, rogers, ← QuotientAddGroup.mk_add]
  have hp : (shift 0 1 half).proj = half.proj := by simp [Cover.proj, shift]
  rw [hp]
  congr 1
  simp only [shift, half, realPoint, Int.cast_zero, Int.cast_one, one_div, Real.log_inv]
  push_cast
  ring

/-- It is Neumann's `R(z; p, q)`, for even `p` and `q`, at the point over `z` with logarithms
`Log z + p π i` and `Log (1 - z) - q π i`. -/
theorem rogers_eq_neumann (w : Cover) (p q : ℤ) (hp : Even p) (hq : Even q)
    (h₀ : w.1.1 = Complex.log w.proj + p * π * I)
    (h₁ : w.1.2 = Complex.log (1 - w.proj) - q * π * I) :
    rogers w = QuotientAddGroup.mk
      (Complex.log w.proj * Complex.log (1 - w.proj) / 2 + dilog w.proj +
        π * I / 2 * (p * Complex.log (1 - w.proj) + q * Complex.log w.proj) - (π : ℂ) ^ 2 / 6) := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  rw [rogers, QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨2 * a * b, ?_⟩
  simp only [h₀, h₁, zsmul_eq_mul, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
  linear_combination (2 * (a : ℂ) * b * (π : ℂ) ^ 2) * I_sq

/-- The combination of the transfer relation at a point. -/
noncomputable def transferElement (w : Cover) : Cover →₀ ℤ :=
  Finsupp.single (shift 1 1 w) 1 + Finsupp.single w 1 -
    Finsupp.single (shift 1 0 w) 1 - Finsupp.single (shift 0 1 w) 1

/-- The transfer relation does not hold on this cover: the regulator takes the value `2π²` at
it. -/
theorem mk_transfer_ne_zero (w : Cover) : PreBlochGroup.mk (transferElement w) ≠ 0 := by
  intro h
  have h' := congrArg regulatorHom h
  simp only [transferElement, map_add, map_sub, map_zero, regulatorHom_mk] at h'
  repeat rw [Finsupp.sum_single_index (by simp)] at h'
  simp only [regulator, one_smul, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub] at h'
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h'
  obtain ⟨k, hk⟩ := h'
  have e : ((4 * k - 2 : ℤ) : ℂ) * (π : ℂ) ^ 2 = 0 := by
    simp [shift, Cover.proj, exp_add, exp_two_pi_mul_I] at hk
    push_cast
    linear_combination hk - (2 * (π : ℂ) ^ 2) * I_sq
  rcases mul_eq_zero.1 e with he | he
  · have : 4 * k - 2 = 0 := Int.cast_eq_zero.1 he
    omega
  · simp [Real.pi_ne_zero] at he

/-- Going round `1` over `1/2` leaves the extended Bloch group, although it stays over the same
element of the Bloch group. -/
theorem half_shift_notMem :
    PreBlochGroup.mk (Finsupp.single (shift 0 1 half) 1) ∉ blochGroup := by
  intro h
  have h' : nu _ = 0 := h
  rw [nu_single] at h'
  have h'' := congrArg (exteriorPower.alternatingMapLinearEquiv areaForm) h'
  simp [areaForm, shift, half, realPoint, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Complex.log_re, Complex.log_im, Real.pi_ne_zero] at h''
  norm_num at h''

/-- The point `(πi/3, -πi/3)` over the shape of a regular ideal tetrahedron lies in the extended
Bloch group. -/
theorem regular_mem :
    (∃ w : Cover, w.1 = ((π : ℂ) * I / 3, -((π : ℂ) * I / 3))) ∧
    ∀ w : Cover, w.1 = ((π : ℂ) * I / 3, -((π : ℂ) * I / 3)) →
      PreBlochGroup.mk (Finsupp.single w 1) ∈ blochGroup := by
  constructor
  · refine ⟨⟨_, ?_⟩, rfl⟩
    show exp ((π : ℂ) * I / 3) + exp (-((π : ℂ) * I / 3)) = 1
    rw [show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, ← neg_mul,
      ← two_cos, ← ofReal_cos, Real.cos_pi_div_three]
    norm_num
  · intro w hw
    show nu _ = 0
    rw [nu_single, hw]
    apply Subtype.ext
    simp [Matrix.vecTail]

/-- The classes of the points generate the extended pre-Bloch group. -/
theorem closure_range_symbol : AddSubgroup.closure (Set.range PreBlochGroup.symbol) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨c, rfl⟩ := mk_surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, zero_mem]
  | add c d hc hd => rw [map_add]; exact add_mem (hc trivial) (hd trivial)
  | single w n =>
    rw [← Finsupp.smul_single_one, map_zsmul]
    exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self w)) n

/-- Over `z = -1` with first logarithm `πi`, four turns of the second logarithm give the same
class: `χ` vanishes at `4πi`. -/
theorem symbol_shift_four : ∀ w : Cover, w.1.1 = (π : ℂ) * I →
    PreBlochGroup.symbol (shift 0 4 w) = PreBlochGroup.symbol w := by
  intro w hw
  obtain ⟨χ, h4, hχ, -⟩ := exists_chi_diagram
  rw [← sub_eq_zero]
  show PreBlochGroup.mk _ - PreBlochGroup.mk _ = 0
  rw [hχ, ← h4]
  congr 1
  rw [hw]
  push_cast
  ring

/-- Two turns do not: the regulator tells the two classes apart by `2π²`, which the transfer
relation would annihilate. -/
theorem symbol_shift_two_ne : ∀ w : Cover, w.1.1 = (π : ℂ) * I →
    PreBlochGroup.symbol (shift 0 2 w) ≠ PreBlochGroup.symbol w := by
  intro w hw h
  have h' := congrArg regulatorHom h
  simp only [PreBlochGroup.symbol, regulatorHom_mk] at h'
  repeat rw [Finsupp.sum_single_index (by simp)] at h'
  simp only [one_smul, regulator, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h'
  obtain ⟨k, hk⟩ := h'
  have hp : (shift 0 2 w).proj = w.proj := by simp [Cover.proj, shift]
  rw [hp] at hk
  simp only [shift, hw, zsmul_eq_mul, Int.cast_zero, Int.cast_ofNat, zero_mul, add_zero] at hk
  have e : ((4 * k + 2 : ℤ) : ℂ) * (π : ℂ) ^ 2 = 0 := by
    push_cast
    linear_combination hk + (2 * (π : ℂ) ^ 2) * I_sq
  rcases mul_eq_zero.1 e with he | he
  · have : 4 * k + 2 = 0 := Int.cast_eq_zero.1 he
    omega
  · simp [Real.pi_ne_zero] at he

/-- The change of lift over a cube root of unity lies in the extended Bloch group, and the
extended Rogers dilogarithm takes the value `2π²/3` there, not zero modulo `π²`. -/
theorem exists_mem_blochGroup_rogers_ne_zero :
    ∃ w : Cover, PreBlochGroup.mk (Finsupp.single (shift 0 1 w) 1 - Finsupp.single w 1) ∈
        blochGroup ∧
      rogers (shift 0 1 w) - rogers w = QuotientAddGroup.mk (2 * (π : ℂ) ^ 2 / 3) ∧
      rogers (shift 0 1 w) ≠ rogers w := by
  have hne : exp (2 * π * I / 3) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
    have : ((3 * n - 1 : ℤ) : ℂ) * (2 * π * I) = 0 := by push_cast; linear_combination -3 * hn
    rcases mul_eq_zero.1 this with h' | h'
    · have : 3 * n - 1 = 0 := Int.cast_eq_zero.1 h'
      omega
    · exact two_pi_I_ne_zero h'
  refine ⟨⟨(2 * π * I / 3, Complex.log (1 - exp (2 * π * I / 3))),
    exp_add_exp_log_one_sub hne⟩, ?_, ?_⟩
  · obtain ⟨χ, -, hs, hn⟩ := exists_chi_diagram
    show nu _ = 0
    rw [map_sub, hs, hn]
    simp only [Int.cast_zero, Int.cast_one, one_mul, zero_mul, mul_zero, sub_zero, add_zero]
    generalize ha : (2 * π * I / 3 : ℂ) = a
    rw [show (2 * π * I : ℂ) = a + a + a by rw [← ha]; ring, (wedge_add _ _ _).1,
      (wedge_add _ _ _).1]
    have h0 : exteriorPower.ιMulti ℤ 2 ![a, a] = 0 :=
      (exteriorPower.ιMulti ℤ 2 (M := ℂ)).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    rw [h0, add_zero, add_zero]
  · have e : ∀ w : Cover, w.1.1 = 2 * π * I / 3 →
        rogers (shift 0 1 w) - rogers w = QuotientAddGroup.mk (2 * (π : ℂ) ^ 2 / 3) := by
      intro w hw
      have hp : (shift 0 1 w).proj = w.proj := by simp [Cover.proj, shift]
      rw [rogers, rogers, hp, ← QuotientAddGroup.mk_sub]
      congr 1
      simp only [shift, hw, Int.cast_zero, Int.cast_one]
      linear_combination (-2 * (π : ℂ) ^ 2 / 3) * I_sq
    refine ⟨e _ rfl, fun h => ?_⟩
    have h' := (e ⟨(2 * π * I / 3, Complex.log (1 - exp (2 * π * I / 3))),
      exp_add_exp_log_one_sub hne⟩ rfl).symm
    rw [h, sub_self, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h'
    obtain ⟨k, hk⟩ := h'
    have e' : ((3 * k - 2 : ℤ) : ℂ) * (π : ℂ) ^ 2 = 0 := by
      rw [zsmul_eq_mul] at hk
      push_cast
      linear_combination 3 * hk
    rcases mul_eq_zero.1 e' with he | he
    · have : 3 * k - 2 = 0 := Int.cast_eq_zero.1 he
      omega
    · simp [Real.pi_ne_zero] at he

/-- The flattening `(z; p, q)` of a point `(e, f)` of `Ĉ`: the one with the log-parameters `e` and
`-f`, whose integers are even. -/
noncomputable def toFlattening (w : Cover) : FlattenedBloch.Flattening where
  z := shapeOf w
  p := 2 * (existsUnique_even_flattening w).choose.1
  q := -(2 * (existsUnique_even_flattening w).choose.2)

theorem logParam_toFlattening (w : Cover) :
    (toFlattening w).logParam = ![w.1.1, -w.1.2, -w.1.1 + w.1.2] := by
  obtain ⟨h₀, h₁⟩ := (existsUnique_even_flattening w).choose_spec.1
  have e₀ : (toFlattening w).logParam 0 = w.1.1 := h₀.symm
  have e₁ : (toFlattening w).logParam 1 = -w.1.2 := by
    rw [h₁]
    simp only [FlattenedBloch.Flattening.logParam, toFlattening, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    change -Complex.log (1 - w.proj) + _ = _
    push_cast
    ring
  have e₂ : (toFlattening w).logParam 2 =
      -(toFlattening w).logParam 0 - (toFlattening w).logParam 1 := rfl
  ext i
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂.trans (by rw [e₀, e₁, sub_neg_eq_add]; rfl)

theorem toFlattening_injective : Function.Injective toFlattening := fun v w h => by
  have e := (logParam_toFlattening v).symm.trans
    ((congrArg FlattenedBloch.Flattening.logParam h).trans (logParam_toFlattening w))
  exact Subtype.ext (Prod.ext (congrFun e 0) (neg_injective (congrFun e 1)))

theorem exists_toFlattening_eq_iff (F : FlattenedBloch.Flattening) :
    (∃ w, toFlattening w = F) ↔ Even F.p ∧ Even F.q := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨even_two_mul _, (even_two_mul _).neg⟩
  · rintro ⟨hp, hq⟩
    obtain ⟨w, hw⟩ := (flattening_mem_iff F.z.1 F.z.2.1 F.z.2.2 F.p (-F.q)).2 ⟨hp, hq.neg⟩
    refine ⟨w, FurtherTheory.FlattenedBlochGroup.logParam_injective
      ((logParam_toFlattening w).trans (funext fun i => ?_))⟩
    rw [hw]
    fin_cases i <;> simp [FlattenedBloch.Flattening.logParam] <;> ring

/-- **The relations are those of Neumann between even flattenings.** The map `(e, f) ↦ (z; p, q)`,
the flattening with the log-parameters `e` and `-f`, identifies `Ĉ` with the flattenings of even
`p` and `q`. It carries the relations to the lifted five-term relations of the flattenings of every
parity in which only even ones occur. -/
theorem map_fiveTermRelations_toFlattening :
    fiveTermRelations.map (Finsupp.mapDomain.addMonoidHom toFlattening) =
        AddSubgroup.closure {r | ∃ F : Fin 5 → FlattenedBloch.Flattening,
          FlattenedBloch.IsLiftedFiveTerm F ∧ (∀ i, Even (F i).p ∧ Even (F i).q) ∧
            r = ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (F i) 1} ∧
      fiveTermRelations.map (Finsupp.mapDomain.addMonoidHom toFlattening) ≤
        FlattenedBloch.fiveTermRelations := by
  have hiff (w : Fin 5 → Cover) :
      IsLiftedFiveTerm w ↔ FlattenedBloch.IsLiftedFiveTerm fun i => toFlattening (w i) :=
    isLiftedFiveTerm_iff_flattened w _ (fun _ => rfl)
      (fun i => congrFun (logParam_toFlattening (w i)) 0)
      fun i => congrFun (logParam_toFlattening (w i)) 1
  have hsum (w : Fin 5 → Cover) : Finsupp.mapDomain.addMonoidHom toFlattening
      (∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (w i) (1 : ℤ)) =
        ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (toFlattening (w i)) 1 := by
    simp only [map_sum, map_zsmul, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  have h : fiveTermRelations.map (Finsupp.mapDomain.addMonoidHom toFlattening) =
      AddSubgroup.closure {r | ∃ F : Fin 5 → FlattenedBloch.Flattening,
        FlattenedBloch.IsLiftedFiveTerm F ∧ (∀ i, Even (F i).p ∧ Even (F i).q) ∧
          r = ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (F i) 1} := by
    rw [fiveTermRelations, AddMonoidHom.map_closure]
    congr 1
    ext r
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, (hiff w).1 hw, fun i => (exists_toFlattening_eq_iff _).1 ⟨w i, rfl⟩, hsum w⟩
    · rintro ⟨F, hF, he, rfl⟩
      choose w hw using fun i => (exists_toFlattening_eq_iff (F i)).2 (he i)
      obtain rfl : (fun i => toFlattening (w i)) = F := funext hw
      exact ⟨_, ⟨w, (hiff w).2 hF, rfl⟩, hsum w⟩
  refine ⟨h, h.trans_le (AddSubgroup.closure_mono ?_)⟩
  rintro _ ⟨F, hF, -, rfl⟩
  exact ⟨F, hF, rfl⟩

/-- **The group on flattenings of every parity.**  The flattening of a point of `Ĉ` gives a
homomorphism to Neumann's extended pre-Bloch group, and the extended Bloch group consists of the
elements that it sends to the extended Bloch group on flattenings of every parity. -/
theorem exists_comap_flattenedBlochGroup :
    ∃ φ : PreBlochGroup →+ FlattenedBloch.PreBlochGroup,
      (∀ w, φ (PreBlochGroup.symbol w) = FlattenedBloch.PreBlochGroup.symbol (toFlattening w)) ∧
        FlattenedBloch.blochGroup.comap φ = blochGroup := by
  let φ : PreBlochGroup →+ FlattenedBloch.PreBlochGroup :=
    QuotientAddGroup.map _ _ (Finsupp.mapDomain.addMonoidHom toFlattening)
      (AddSubgroup.map_le_iff_le_comap.1
        (map_fiveTermRelations_toFlattening.2.trans le_sup_left))
  have hφ (w : Cover) :
      φ (PreBlochGroup.symbol w) = FlattenedBloch.PreBlochGroup.symbol (toFlattening w) :=
    congrArg (QuotientAddGroup.mk' _) Finsupp.mapDomain_single
  have h : FlattenedBloch.nu.comp φ = -nu := by
    refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext' fun w =>
      AddMonoidHom.ext_int ?_)
    show FlattenedBloch.nu (φ (PreBlochGroup.symbol w)) = -nu (PreBlochGroup.symbol w)
    rw [hφ, show nu (PreBlochGroup.symbol w) = _ from nu_single w]
    refine ((Finsupp.liftAddHom_apply_single _ _ _).trans (one_smul ℤ _)).trans (Subtype.ext ?_)
    rw [logParam_toFlattening]
    simp [Matrix.vecTail]
  refine ⟨φ, hφ, AddSubgroup.ext fun x => ?_⟩
  show FlattenedBloch.nu (φ x) = 0 ↔ nu x = 0
  rw [← neg_eq_zero (a := nu x)]
  exact Eq.congr_left (DFunLike.congr_fun h x)

end ExtendedBlochSanity
