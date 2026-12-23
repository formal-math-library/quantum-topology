import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Levels
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.GroupTheory.Perm.Fin

/-!
# The models of the corners of a quarter

The quarters of squares of the middle level meet four at a time at crossings and at the middles
of sides, six at a time at the centres of hexagons. At a corner a point of a quarter is recorded
by decreasing weights which lie in a chamber of a finite group of symmetries of the weights of the
corner; their plane coordinate is, in the quarter, a power of the distance from the corner, and a
holomorphic function of the oriented coordinate of the quarter.

## Main definitions

* `Corner`, `Corner.point`: the corners;
* `chamber κ q`: the plane coordinate of the point of a quarter seen from a corner;
* `chartWeights κ w`, `proj κ f`: weights of a plane coordinate and conversely;
* `germ κ χ`, `germInverse κ χ`: the plane coordinate as a function of the oriented coordinate.
-/

noncomputable section

open Set Function Complex
open scoped ComplexConjugate

namespace Canon.Kuperberg.TriangulationDiagram

/-- The four corners of a quarter. -/
inductive Corner
  /-- The crossing of the two circles. -/
  | crossing
  /-- The middle of a side on a circle of a triangle. -/
  | lowerSide
  /-- The middle of a side on a circle of an edge. -/
  | upperSide
  /-- The centre of a hexagon. -/
  | centre
  deriving DecidableEq

instance : Fintype Corner :=
  ⟨{.crossing, .lowerSide, .upperSide, .centre}, fun κ => by cases κ <;> decide⟩

namespace Corner

/-- The coordinates of a corner. -/
def point : Corner → ℝ × ℝ
  | crossing => (0, 0)
  | lowerSide => (1, 0)
  | upperSide => (0, 1)
  | centre => (1, 1)

/-- The exponent which makes the quarters at a corner fill a plane angle. -/
def exponent : Corner → ℝ
  | centre => 2 / 3
  | _ => 1

/-- The sign with which the folding at a corner changes the orientation of a quarter. -/
def foldSign : Corner → ℤˣ
  | lowerSide | upperSide => -1
  | _ => 1

/-- The rotation which brings the quarter at a corner into the right half plane. -/
def turn : Corner → ℂ
  | lowerSide | centre => -1
  | _ => 1

/-- The classes of equal weights at a corner. -/
def classes : Corner → Fin 4 → Fin 4
  | crossing => ![0, 0, 1, 2]
  | lowerSide => ![0, 1, 1, 2]
  | upperSide => ![0, 0, 1, 1]
  | centre => ![0, 1, 1, 1]

/-- The last weight of the corner is zero. -/
def OnLower : Corner → Prop
  | crossing | lowerSide => True
  | _ => False

instance (κ : Corner) : Decidable κ.OnLower := by cases κ <;> unfold OnLower <;> infer_instance

theorem point_mem (κ : Corner) : κ.point ∈ box := by cases κ <;> simp [point]

theorem exponent_pos (κ : Corner) : 0 < κ.exponent := by cases κ <;> norm_num [exponent]

/-- The weights of a corner. -/
def base : Corner → Fin 4 → ℝ
  | crossing => ![3 / 8, 3 / 8, 1 / 4, 0]
  | lowerSide => ![1 / 2, 1 / 4, 1 / 4, 0]
  | upperSide => ![3 / 8, 3 / 8, 1 / 8, 1 / 8]
  | centre => ![5 / 8, 1 / 8, 1 / 8, 1 / 8]

theorem weights_point (κ : Corner) : weights (3 / 4) κ.point = κ.base := by
  funext k
  cases κ <;> fin_cases k <;> norm_num [weights, halfWidth, point, base]

theorem base_comp_eq_iff (κ : Corner) (h : Equiv.Perm (Fin 4)) :
    κ.base ∘ h = κ.base ↔ κ.classes ∘ h = κ.classes := by
  have key : ∀ j k, κ.base j = κ.base k ↔ κ.classes j = κ.classes k := fun j k => by
    cases κ <;> fin_cases j <;> fin_cases k <;> norm_num [base, classes, Fin.ext_iff]
  constructor <;> intro e <;> funext k <;> have := congrFun e k
  exacts [(key _ _).1 this, (key _ _).2 this]

theorem base_three_eq_zero_iff (κ : Corner) : κ.base 3 = 0 ↔ κ.OnLower := by
  cases κ <;> simp [base, OnLower]

theorem base_ne_zero (κ : Corner) {k : Fin 4} (hk : k ≠ 3 ∨ ¬ κ.OnLower) : κ.base k ≠ 0 := by
  cases κ <;> fin_cases k <;> simp [OnLower] at hk <;> norm_num [base]

end Corner

open Corner

/-- The complex number with the distances of the coordinates from those of a corner. -/
def foldPoint (κ : Corner) (q : ℝ × ℝ) : ℂ :=
  ⟨|q.1 - κ.point.1|, |q.2 - κ.point.2|⟩

/-- The plane coordinate of a point of a quarter seen from a corner. -/
def chamber (κ : Corner) (q : ℝ × ℝ) : ℂ :=
  foldPoint κ q ^ (κ.exponent : ℂ)

/-- The symmetric directions in the weights at a corner. -/
def planeWeights : Corner → ℂ → Fin 4 → ℝ
  | .crossing, w => ![w.re, -w.re, 0, w.im]
  | .lowerSide, w => ![0, w.re, -w.re, w.im]
  | .upperSide, w => ![w.re, -w.re, w.im, -w.im]
  | .centre, w => ![0, 2 * w.re, -w.re + Real.sqrt 3 * w.im, -w.re - Real.sqrt 3 * w.im]

/-- The weights with a plane coordinate at a corner. -/
def chartWeights (κ : Corner) (w : ℂ) : Fin 4 → ℝ :=
  fun k => κ.base k + planeWeights κ w k / 32

/-- The plane coordinate of weights at a corner. -/
def proj : Corner → (Fin 4 → ℝ) → ℂ
  | .crossing, f => ⟨16 * (f 0 - f 1), 32 * f 3⟩
  | .lowerSide, f => ⟨16 * (f 1 - f 2), 32 * f 3⟩
  | .upperSide, f => ⟨16 * (f 0 - f 1), 16 * (f 2 - f 3)⟩
  | .centre, f => ⟨16 / 3 * (2 * f 1 - f 2 - f 3), 16 * Real.sqrt 3 / 3 * (f 2 - f 3)⟩

theorem proj_chartWeights (κ : Corner) (w : ℂ) : proj κ (chartWeights κ w) = w := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  cases κ <;> apply Complex.ext <;>
    simp [proj, chartWeights, planeWeights, Corner.base] <;> ring_nf
  rw [sq, h3]
  ring

theorem continuous_chartWeights (κ : Corner) : Continuous (chartWeights κ) := by
  refine continuous_pi fun k => continuous_const.add (Continuous.div_const ?_ 32)
  cases κ <;> fin_cases k <;>
    simp only [planeWeights, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    fun_prop

theorem continuous_proj (κ : Corner) : Continuous (proj κ) := by
  have h : ∀ f, proj κ f = ((proj κ f).re : ℂ) + (proj κ f).im * I := fun f =>
    (re_add_im _).symm
  rw [funext h]
  refine Continuous.add ?_ (Continuous.mul ?_ continuous_const) <;>
    refine continuous_ofReal.comp ?_ <;> cases κ <;> simp only [proj] <;> fun_prop

variable {κ : Corner} {q q' : ℝ × ℝ}

theorem eq_of_foldPoint_eq (hq : q ∈ box) (hq' : q' ∈ box)
    (h : foldPoint κ q = foldPoint κ q') : q = q' := by
  obtain ⟨⟨a, b⟩, c, d⟩ := mem_prod.1 hq
  obtain ⟨⟨a', b'⟩, c', d'⟩ := mem_prod.1 hq'
  obtain ⟨h1, h2⟩ := (show |q.1 - κ.point.1| = |q'.1 - κ.point.1| ∧
    |q.2 - κ.point.2| = |q'.2 - κ.point.2| from
      ⟨congrArg Complex.re h, congrArg Complex.im h⟩)
  cases κ <;> simp only [Corner.point, sub_zero] at h1 h2 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, a, a', c, c', sub_nonpos, b, b', d, d'] at h1 h2 <;>
    exact Prod.ext (by linarith) (by linarith)

/-- The chamber of a corner: where the weights of a plane coordinate decrease. -/
def InChamber (κ : Corner) (w : ℂ) : Prop :=
  0 ≤ w.re ∧ 0 ≤ w.im ∧ (κ = .centre → ‖w‖ ≤ 2 * w.re)

theorem norm_chamber (κ : Corner) (q : ℝ × ℝ) :
    ‖chamber κ q‖ = ‖foldPoint κ q‖ ^ κ.exponent :=
  norm_cpow_real _ _

theorem arg_foldPoint_mem (κ : Corner) (q : ℝ × ℝ) :
    arg (foldPoint κ q) ∈ Icc 0 (Real.pi / 2) :=
  ⟨arg_nonneg_iff.2 (abs_nonneg _),
    (le_abs_self _).trans (abs_arg_le_pi_div_two_iff.2 (abs_nonneg _))⟩

theorem cos_pi_div_three_le {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    1 / 2 ≤ Real.cos (θ * (2 / 3)) := by
  rw [← Real.cos_pi_div_three]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) ?_ (by linarith [hθ.2])
  linarith [Real.pi_pos]

theorem inChamber_chamber (κ : Corner) (q : ℝ × ℝ) : InChamber κ (chamber κ q) := by
  have hr := Real.rpow_nonneg (norm_nonneg (foldPoint κ q)) κ.exponent
  obtain ⟨h0, h1⟩ := arg_foldPoint_mem κ q
  have he : κ.exponent ≤ 1 := by cases κ <;> norm_num [Corner.exponent]
  have hmul : arg (foldPoint κ q) * κ.exponent ≤ Real.pi / 2 :=
    (mul_le_of_le_one_right h0 he).trans h1
  have hnn : 0 ≤ arg (foldPoint κ q) * κ.exponent := mul_nonneg h0 κ.exponent_pos.le
  refine ⟨?_, ?_, fun hκ => ?_⟩
  · rw [chamber, cpow_ofReal_re]
    exact mul_nonneg hr (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hmul⟩)
  · rw [chamber, cpow_ofReal_im]
    exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos]))
  · rw [norm_chamber, chamber, cpow_ofReal_re]
    subst hκ
    simp only [Corner.exponent] at hr ⊢
    nlinarith [cos_pi_div_three_le ⟨h0, h1⟩]

/-- The first wall of the chamber. -/
def OnFirstWall (κ : Corner) (w : ℂ) : Prop :=
  if κ = .centre then Real.sqrt 3 * w.re = w.im else w.re = 0

theorem onFirstWall_chamber (hq : q.1 = κ.point.1) : OnFirstWall κ (chamber κ q) := by
  have hre : (foldPoint κ q).re = 0 := by simp [foldPoint, hq]
  by_cases hκ : κ = .centre
  · rw [OnFirstWall, if_pos hκ, chamber, cpow_ofReal_re, cpow_ofReal_im]
    subst hκ
    rcases eq_or_ne (foldPoint .centre q) 0 with h0 | h0
    · simp [h0, Corner.exponent]
    · have him : 0 < (foldPoint .centre q).im :=
        lt_of_le_of_ne (abs_nonneg _) fun e => h0 (Complex.ext hre e.symm)
      rw [arg_eq_pi_div_two_iff.2 ⟨hre, him⟩, Corner.exponent,
        show Real.pi / 2 * (2 / 3) = Real.pi / 3 by ring, Real.cos_pi_div_three,
        Real.sin_pi_div_three]
      ring
  · rw [OnFirstWall, if_neg hκ, chamber, cpow_ofReal_re]
    rcases eq_or_ne (foldPoint κ q) 0 with h0 | h0
    · simp [h0, κ.exponent_pos.ne']
    · have him : 0 < (foldPoint κ q).im :=
        lt_of_le_of_ne (abs_nonneg _) fun e => h0 (Complex.ext hre e.symm)
      have he : κ.exponent = 1 := by cases κ <;> first | rfl | exact absurd rfl hκ
      simp [arg_eq_pi_div_two_iff.2 ⟨hre, him⟩, he]

theorem im_chamber (hq : q.2 = κ.point.2) : (chamber κ q).im = 0 := by
  rw [chamber, cpow_ofReal_im, arg_eq_zero_iff.2 ⟨abs_nonneg _, by simp [foldPoint, hq]⟩]
  simp

theorem eq_point_of_onFirstWall (h : OnFirstWall κ (chamber κ q)) :
    q.1 = κ.point.1 := by
  by_contra hne
  have hre : 0 < (foldPoint κ q).re := abs_pos.2 (sub_ne_zero.2 hne)
  have hn : 0 < ‖foldPoint κ q‖ :=
    norm_pos_iff.2 fun e => hre.ne' (by rw [e]; rfl)
  have hr := Real.rpow_pos_of_pos hn κ.exponent
  obtain ⟨h0, -⟩ := arg_foldPoint_mem κ q
  have h2 : arg (foldPoint κ q) < Real.pi / 2 :=
    (le_abs_self _).trans_lt (abs_arg_lt_pi_div_two_iff.2 (.inl hre))
  by_cases hκ : κ = .centre
  · rw [OnFirstWall, if_pos hκ, chamber, cpow_ofReal_re, cpow_ofReal_im] at h
    subst hκ
    simp only [Corner.exponent] at h hr
    set φ := arg (foldPoint .centre q) * (2 / 3)
    have hs : Real.sin φ = Real.sqrt 3 * Real.cos φ := by
      refine mul_left_cancel₀ hr.ne' ?_
      linarith
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have : 1 / 2 < Real.cos φ := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by simp only [φ]; linarith)
    have hss : Real.sin φ * Real.sin φ = 3 * (Real.cos φ * Real.cos φ) := by
      rw [hs, mul_mul_mul_comm, h3]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  · rw [OnFirstWall, if_neg hκ, chamber, cpow_ofReal_re] at h
    have he : κ.exponent = 1 := by cases κ <;> first | rfl | exact absurd rfl hκ
    rw [he, mul_one] at h
    exact (mul_pos (by positivity) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩)).ne' h

theorem eq_point_of_im_eq_zero (h : (chamber κ q).im = 0) : q.2 = κ.point.2 := by
  by_contra hne
  have him : 0 < (foldPoint κ q).im := abs_pos.2 (sub_ne_zero.2 hne)
  have hn : 0 < ‖foldPoint κ q‖ :=
    norm_pos_iff.2 fun e => him.ne' (by rw [e]; rfl)
  have h0 : 0 < arg (foldPoint κ q) :=
    lt_of_le_of_ne (arg_foldPoint_mem κ q).1 fun e => him.ne' (arg_eq_zero_iff.1 e.symm).2
  rw [chamber, cpow_ofReal_im] at h
  refine (mul_pos (Real.rpow_pos_of_pos hn _) (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos h0 κ.exponent_pos) ?_)).ne' h
  have : κ.exponent ≤ 1 := by cases κ <;> norm_num [Corner.exponent]
  nlinarith [(arg_foldPoint_mem κ q).2, Real.pi_pos]

theorem chamber_injective (hq : q ∈ box) (hq' : q' ∈ box) (h : chamber κ q = chamber κ q') :
    q = q' := by
  refine eq_of_foldPoint_eq (κ := κ) hq hq' ?_
  have key : ∀ u : ℂ, (u ^ (κ.exponent : ℂ)) ^ ((κ.exponent⁻¹ : ℝ) : ℂ) = u := fun u => by
    rw [← cpow_mul _ (by
      rw [im_mul_ofReal, log_im]
      nlinarith [neg_pi_lt_arg u, arg_le_pi u, κ.exponent_pos, Real.pi_pos,
        show κ.exponent ≤ 1 by cases κ <;> norm_num [Corner.exponent]]) (by
      rw [im_mul_ofReal, log_im]
      nlinarith [neg_pi_lt_arg u, arg_le_pi u, κ.exponent_pos, Real.pi_pos,
        show κ.exponent ≤ 1 by cases κ <;> norm_num [Corner.exponent]]),
      ← ofReal_mul, mul_inv_cancel₀ κ.exponent_pos.ne', ofReal_one, cpow_one]
  rw [← key (foldPoint κ q), ← key (foldPoint κ q')]
  exact congrArg (· ^ ((κ.exponent⁻¹ : ℝ) : ℂ)) h

/-- Every plane coordinate in the open disc and the chamber comes from a point of the quarter. -/
theorem exists_chamber_eq {w : ℂ} (hw : InChamber κ w) (hn : ‖w‖ < 1) :
    ∃ q ∈ box, ‖foldPoint κ q‖ < 1 ∧ chamber κ q = w := by
  obtain ⟨hre, him, hc⟩ := hw
  set u : ℂ := w ^ ((κ.exponent⁻¹ : ℝ) : ℂ) with hu
  have hn' : ‖u‖ < 1 := by
    rw [hu, norm_cpow_real]
    exact Real.rpow_lt_one (norm_nonneg _) hn (inv_pos.2 κ.exponent_pos)
  have hθ0 : 0 ≤ arg w := arg_nonneg_iff.2 him
  have hθ : arg w * κ.exponent⁻¹ ≤ Real.pi / 2 := by
    have hhalf : arg w ≤ Real.pi / 2 := (le_abs_self _).trans (abs_arg_le_pi_div_two_iff.2 hre)
    cases κ <;> simp only [Corner.exponent, inv_one, mul_one] <;> try exact hhalf
    by_contra hlt
    rw [not_le] at hlt
    rcases eq_or_ne w 0 with rfl | hw0
    · simp at hlt; linarith [Real.pi_pos]
    · have h1 : Real.cos (arg w) < 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
          (by linarith [Real.pi_pos]) (by linarith)
      rw [cos_arg hw0, div_lt_iff₀ (norm_pos_iff.2 hw0)] at h1
      linarith [hc rfl]
  have hnn : 0 ≤ arg w * κ.exponent⁻¹ := mul_nonneg hθ0 (inv_nonneg.2 κ.exponent_pos.le)
  have hure : 0 ≤ u.re := by
    rw [hu, cpow_ofReal_re]
    exact mul_nonneg (by positivity)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ⟩)
  have huim : 0 ≤ u.im := by
    rw [hu, cpow_ofReal_im]
    exact mul_nonneg (by positivity)
      (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos]))
  have hure1 : u.re ≤ 1 := (re_le_norm u).trans hn'.le
  have huim1 : u.im ≤ 1 := (im_le_norm u).trans hn'.le
  refine ⟨(if κ.point.1 = 0 then u.re else 1 - u.re, if κ.point.2 = 0 then u.im else 1 - u.im),
    mk_mem_prod ?_ ?_, ?_⟩
  · split_ifs <;> constructor <;> linarith
  · split_ifs <;> constructor <;> linarith
  have hfold : foldPoint κ (if κ.point.1 = 0 then u.re else 1 - u.re,
      if κ.point.2 = 0 then u.im else 1 - u.im) = u := by
    apply Complex.ext <;> cases κ <;>
      simp [foldPoint, Corner.point, abs_of_nonneg, hure, huim]
  refine ⟨by rw [hfold]; exact hn', ?_⟩
  rw [chamber, hfold, hu, ← cpow_mul, ← ofReal_mul, inv_mul_cancel₀ κ.exponent_pos.ne',
    ofReal_one, cpow_one]
  · rw [im_mul_ofReal, log_im]
    linarith [Real.pi_pos]
  · rw [im_mul_ofReal, log_im]
    linarith [Real.pi_pos]

theorem continuous_chamber (κ : Corner) : Continuous (chamber κ) := by
  have hf : Continuous (foldPoint κ) := by
    have h : foldPoint κ = fun q : ℝ × ℝ =>
        ((|q.1 - κ.point.1| : ℝ) : ℂ) + ((|q.2 - κ.point.2| : ℝ) : ℂ) * I :=
      funext fun q => (re_add_im (foldPoint κ q)).symm
    rw [h]
    fun_prop
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases eq_or_ne (foldPoint κ q) 0 with h0 | h0
  · have h := continuousAt_cpow_zero_of_re_pos
      (z := (κ.exponent : ℂ)) (by simpa using κ.exponent_pos)
    exact ContinuousAt.comp (g := fun p : ℂ × ℂ => p.1 ^ p.2)
      (f := fun q => (foldPoint κ q, (κ.exponent : ℂ))) (by rw [h0]; exact h)
      (hf.continuousAt.prodMk continuousAt_const)
  · refine hf.continuousAt.cpow continuousAt_const ?_
    rcases (abs_nonneg (q.1 - κ.point.1)).lt_or_eq with h | h
    · exact .inl h
    · exact .inr fun e => h0 (Complex.ext h.symm e)

theorem antitone_chartWeights {w : ℂ} (hw : InChamber κ w) (hn : ‖w‖ ≤ 1) :
    Antitone (chartWeights κ w) ∧ ∀ k, 0 ≤ chartWeights κ w k := by
  obtain ⟨hre, him, hc⟩ := hw
  have hre1 := (re_le_norm w).trans hn
  have him1 := (im_le_norm w).trans hn
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h30 := Real.sqrt_nonneg 3
  have h32 : Real.sqrt 3 ≤ 2 := by nlinarith
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hB : Real.sqrt 3 * w.im ≤ 2 := by nlinarith
  have hc' : κ = .centre → w.im ≤ Real.sqrt 3 * w.re := fun h => by
    have h4 : w.im ^ 2 ≤ (Real.sqrt 3 * w.re) ^ 2 := by
      rw [mul_pow, sq (Real.sqrt 3), h3]
      nlinarith [hc h, norm_nonneg w]
    exact (abs_le_of_sq_le_sq' h4 (mul_nonneg h30 hre)).2
  refine ⟨Fin.antitone_iff_succ_le.2 fun j => ?_, fun k => ?_⟩
  · cases κ <;> fin_cases j <;>
      simp [chartWeights, planeWeights, Corner.base] <;> try nlinarith [hc' rfl]
    all_goals nlinarith
  · cases κ <;> fin_cases k <;>
      simp [chartWeights, planeWeights, Corner.base] <;> nlinarith

/-- Weights of a plane coordinate have the equalities of those of the point of the quarter. -/
theorem degenerates_chartWeights (hq : q ∈ box) (hn : ‖foldPoint κ q‖ < 1) :
    Degenerates (weights (3 / 4) q) (chartWeights κ (chamber κ q)) ∧
      Degenerates (chartWeights κ (chamber κ q)) (weights (3 / 4) q) := by
  have h3 := three_quarters_mem
  have h30 := Real.sqrt_nonneg 3
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨hx, hy⟩ := mem_prod.1 hq
  have hd1 : |q.1 - κ.point.1| < 1 := lt_of_le_of_lt
    (by simpa [foldPoint] using abs_re_le_norm (foldPoint κ q)) hn
  have hd2 : |q.2 - κ.point.2| < 1 := lt_of_le_of_lt
    (by simpa [foldPoint] using abs_im_le_norm (foldPoint κ q)) hn
  have hx0 : q.1 = 0 → κ = .crossing ∨ κ = .upperSide := fun h => by
    cases κ <;> simp [Corner.point, h] at hd1 ⊢
  have hx1 : q.1 = 1 → κ = .lowerSide ∨ κ = .centre := fun h => by
    cases κ <;> simp [Corner.point, h] at hd1 ⊢
  have hy0 : q.2 = 0 → κ = .crossing ∨ κ = .lowerSide := fun h => by
    cases κ <;> simp [Corner.point, h] at hd2 ⊢
  have hy1 : q.2 = 1 → κ = .upperSide ∨ κ = .centre := fun h => by
    cases κ <;> simp [Corner.point, h] at hd2 ⊢
  have hn1 : ‖chamber κ q‖ ≤ 1 := by
    rw [norm_chamber]
    exact Real.rpow_le_one (norm_nonneg _) hn.le κ.exponent_pos.le
  obtain ⟨hre, him, -⟩ := inChamber_chamber κ q
  have hre1 := (re_le_norm (chamber κ q)).trans hn1
  have him1 := (im_le_norm (chamber κ q)).trans hn1
  have hB : Real.sqrt 3 * (chamber κ q).im ≤ 2 := by nlinarith
  have hwallA := onFirstWall_chamber (κ := κ) (q := q)
  have hwallB := im_chamber (κ := κ) (q := q)
  have hA := eq_point_of_onFirstWall (κ := κ) (q := q)
  have hBz := eq_point_of_im_eq_zero (κ := κ) (q := q)
  constructor
  · refine .of_neighbours (antitone_weights h3 hq) ?_ ?_ ?_ ?_
    · intro h
      have h0 : q.1 = 0 := by
        simp only [weights_zero, weights_one] at h
        nlinarith [halfWidth_pos h3 hy]
      rcases hx0 h0 with rfl | rfl <;>
        simp_all [OnFirstWall, chartWeights, planeWeights, Corner.base, Corner.point]
    · intro h
      have h1 : q.1 = 1 := by
        have hw := halfWidth_pos h3 hy
        have : (1 - q.1) * halfWidth (3 / 4) q.2 = 0 := by
          simp only [weights_one, weights_two] at h
          simp only [halfWidth] at h ⊢
          linarith
        nlinarith
      rcases hx1 h1 with rfl | rfl <;>
        simp_all [OnFirstWall, chartWeights, planeWeights, Corner.base, Corner.point]
      have : Real.sqrt 3 * (Real.sqrt 3 * (chamber .centre q).re) =
          3 * (chamber .centre q).re := by
        rw [← mul_assoc, Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      rw [hwallA] at this
      linarith
    · intro h
      have h1 : q.2 = 1 := by
        simp only [weights_two, weights_three] at h
        linarith
      rcases hy1 h1 with rfl | rfl <;>
        simp_all [chartWeights, planeWeights, Corner.base, Corner.point]
    · intro j hj
      have h2 : 0 < weights (3 / 4) q 2 := by rw [weights_two]; nlinarith [hy.2]
      have hj3 : j = 3 := by
        by_contra hne
        linarith [antitone_weights h3 hq (show j ≤ 2 by omega)]
      subst hj3
      have h0 : q.2 = 0 := by rw [weights_three] at hj; linarith
      rcases hy0 h0 with rfl | rfl <;>
        simp_all [chartWeights, planeWeights, Corner.base, Corner.point]
  · refine .of_neighbours (antitone_chartWeights (inChamber_chamber κ q) hn1).1 ?_ ?_ ?_ ?_
    · intro h
      have h0 : q.1 = 0 := by
        cases κ <;>
          simp [chartWeights, planeWeights, Corner.base, OnFirstWall, Corner.point] at h hA
        all_goals first
          | exact hA (by linarith)
          | nlinarith
      simp [h0]
    · intro h
      have h1 : q.1 = 1 := by
        cases κ <;>
          simp [chartWeights, planeWeights, Corner.base, OnFirstWall, Corner.point] at h hA
        all_goals first
          | exact hA (by nlinarith)
          | nlinarith
      simp [h1, halfWidth]
    · intro h
      have h1 : q.2 = 1 := by
        cases κ <;>
          simp [chartWeights, planeWeights, Corner.base, Corner.point] at h hBz
        all_goals first
          | exact hBz (by nlinarith)
          | nlinarith
      simp [h1]
      ring
    · intro j hj
      have h0 : q.2 = 0 ∧ j = 3 := by
        cases κ <;> fin_cases j <;>
          simp [chartWeights, planeWeights, Corner.base, Corner.point] at hj hBz
        all_goals first
          | exact ⟨hBz hj, rfl⟩
          | nlinarith
      simp [h0.1, h0.2]

/-- Change of the sign of the last weight. -/
def adjust (b : Bool) (f : Fin 4 → ℝ) : Fin 4 → ℝ :=
  bif b then ![f 0, f 1, f 2, -f 3] else f

/-- A symmetry of the weights at a corner, with the change across the triangle on the circle of a
triangle. -/
def IsSymmetry (κ : Corner) (h : Equiv.Perm (Fin 4)) (b : Bool) : Prop :=
  κ.classes ∘ h = κ.classes ∧ (b = true → κ.OnLower)

/-- The sign of a symmetry. -/
def symmetrySign (h : Equiv.Perm (Fin 4)) (b : Bool) : ℤˣ :=
  Equiv.Perm.sign h * bif b then -1 else 1

/-- A complex number or its conjugate, by a sign. -/
def orientConj (ε : ℤˣ) (z : ℂ) : ℂ := if ε = 1 then z else conj z

@[simp] theorem orientConj_one (z : ℂ) : orientConj 1 z = z := rfl

@[simp] theorem orientConj_neg_one (z : ℂ) : orientConj (-1) z = conj z := if_neg (by decide)

theorem orientConj_mul (ε : ℤˣ) (z z' : ℂ) :
    orientConj ε (z * z') = orientConj ε z * orientConj ε z' := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

theorem orientConj_orientConj (ε δ : ℤˣ) (z : ℂ) :
    orientConj ε (orientConj δ z) = orientConj (ε * δ) z := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
    simp

theorem norm_orientConj (ε : ℤˣ) (z : ℂ) : ‖orientConj ε z‖ = ‖z‖ := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

theorem continuous_orientConj (ε : ℤˣ) : Continuous (orientConj ε) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact continuous_id
  · exact Complex.continuous_conj.congr fun z => (orientConj_neg_one z).symm

/-- The permutations keeping the classes at a corner. -/
def Corner.symmetries : Corner → List (Equiv.Perm (Fin 4))
  | .crossing => [1, Equiv.swap 0 1]
  | .lowerSide => [1, Equiv.swap 1 2]
  | .upperSide => [1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3]
  | .centre => [1, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 1 3,
      Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 2 3 * Equiv.swap 1 2]

theorem symm_cases (κ : Corner) (h : Equiv.Perm (Fin 4)) (hh : κ.classes ∘ h = κ.classes) :
    h ∈ κ.symmetries := by
  revert κ h
  decide

/-- A symmetry acts on plane coordinates by a rotation, with a conjugation when it is odd, and
carries weights of plane coordinates to such weights. -/
theorem exists_rotation {h : Equiv.Perm (Fin 4)} {b : Bool} (hs : IsSymmetry κ h b) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ (κ ≠ .centre → α = 1 ∨ α = -1) ∧
      ∀ w, proj κ (adjust b (chartWeights κ w ∘ h.symm)) = α * orientConj (symmetrySign h b) w ∧
        adjust b (chartWeights κ w ∘ h.symm) =
          chartWeights κ (α * orientConj (symmetrySign h b) w) := by
  obtain ⟨hh, hb⟩ := hs
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  suffices H : ∃ α : ℂ, ‖α‖ = 1 ∧ (κ ≠ .centre → α = 1 ∨ α = -1) ∧
      ∀ w, adjust b (chartWeights κ w ∘ h.symm) =
        chartWeights κ (α * orientConj (symmetrySign h b) w) by
    obtain ⟨α, h1, h2, H⟩ := H
    exact ⟨α, h1, h2, fun w => ⟨by rw [H w, proj_chartWeights], H w⟩⟩
  have mem := symm_cases κ h hh
  cases κ <;> simp only [Corner.symmetries, List.mem_cons, List.not_mem_nil, or_false] at mem <;>
    (try cases b) <;> simp only [Corner.OnLower, imp_false, not_true] at hb
  case crossing.false | crossing.true | lowerSide.false | lowerSide.true | upperSide.false =>
    rcases mem with rfl | rfl | rfl | rfl <;>
      first
        | (refine ⟨1, by simp, fun _ => .inl rfl, fun w => funext fun k => ?_⟩
           fin_cases k <;>
             simp [adjust, chartWeights, planeWeights, Corner.base, symmetrySign,
               Equiv.Perm.one_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
                   Equiv.swap_apply_def] <;>
             ring_nf
           done)
        | (refine ⟨-1, by simp, fun _ => .inr rfl, fun w => funext fun k => ?_⟩
           fin_cases k <;>
             simp [adjust, chartWeights, planeWeights, Corner.base, symmetrySign,
               Equiv.Perm.one_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
                   Equiv.swap_apply_def] <;>
             ring_nf
           done)
  case centre.false =>
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnorm : ∀ s : ℝ, s * s = 1 → ‖(⟨-1 / 2, s * (Real.sqrt 3 / 2)⟩ : ℂ)‖ = 1 := by
      intro s hs
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      nlinarith
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | (refine ⟨1, by simp, fun h => absurd rfl h, fun w => funext fun k => ?_⟩
           fin_cases k <;>
             simp [adjust, chartWeights, planeWeights, Corner.base, symmetrySign,
               Equiv.Perm.one_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
                 Equiv.swap_apply_def, Complex.mul_re, Complex.mul_im] <;>
             ring_nf <;> simp only [hsq] <;> ring_nf
           done)
        | (refine ⟨⟨-1 / 2, 1 * (Real.sqrt 3 / 2)⟩, hnorm 1 (by norm_num),
             fun h => absurd rfl h, fun w => funext fun k => ?_⟩
           fin_cases k <;>
             simp [adjust, chartWeights, planeWeights, Corner.base, symmetrySign,
               Equiv.Perm.one_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
                 Equiv.swap_apply_def, Complex.mul_re, Complex.mul_im] <;>
             ring_nf <;> simp only [hsq] <;> ring_nf
           done)
        | (refine ⟨⟨-1 / 2, -1 * (Real.sqrt 3 / 2)⟩, hnorm (-1) (by norm_num),
             fun h => absurd rfl h, fun w => funext fun k => ?_⟩
           fin_cases k <;>
             simp [adjust, chartWeights, planeWeights, Corner.base, symmetrySign,
               Equiv.Perm.one_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
                 Equiv.swap_apply_def, Complex.mul_re, Complex.mul_im] <;>
             ring_nf <;> simp only [hsq] <;> ring_nf
           done)

/-- Every plane coordinate is the image of one in the chamber under a symmetry. -/
theorem exists_symmetry_chamber (κ : Corner) (z : ℂ) :
    ∃ h b w, IsSymmetry κ h b ∧ InChamber κ w ∧ ‖w‖ = ‖z‖ ∧
      proj κ (adjust b (chartWeights κ w ∘ Equiv.symm h)) = z := by
  have key : ∀ h b, IsSymmetry κ h b → ∀ w, InChamber κ w →
      proj κ (adjust b (chartWeights κ w ∘ Equiv.symm h)) = z →
      ∃ h b w, IsSymmetry κ h b ∧ InChamber κ w ∧ ‖w‖ = ‖z‖ ∧
        proj κ (adjust b (chartWeights κ w ∘ Equiv.symm h)) = z := fun h b hs w hw he => by
    obtain ⟨α, hα, -, H⟩ := exists_rotation hs
    refine ⟨h, b, w, hs, hw, ?_, he⟩
    rw [← he, (H w).1, norm_mul, hα, one_mul, norm_orientConj]
  cases κ
  case crossing =>
    refine key (if 0 ≤ z.re then 1 else Equiv.swap 0 1) (decide (z.im < 0)) ?_ ⟨|z.re|, |z.im|⟩
      ⟨abs_nonneg _, abs_nonneg _, nofun⟩ ?_
    · refine ⟨?_, fun _ => trivial⟩
      split_ifs <;> decide
    · by_cases hr : 0 ≤ z.re <;> by_cases hi : z.im < 0 <;>
        apply Complex.ext <;>
        simp [hr, hi, adjust, chartWeights, planeWeights, Corner.base, proj,
          Equiv.Perm.one_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
            Equiv.swap_apply_def, abs_of_nonneg, abs_of_neg, not_le.1, not_lt.1] <;>
        linarith
  case lowerSide =>
    refine key (if 0 ≤ z.re then 1 else Equiv.swap 1 2) (decide (z.im < 0)) ?_ ⟨|z.re|, |z.im|⟩
      ⟨abs_nonneg _, abs_nonneg _, nofun⟩ ?_
    · refine ⟨?_, fun _ => trivial⟩
      split_ifs <;> decide
    · by_cases hr : 0 ≤ z.re <;> by_cases hi : z.im < 0 <;>
        apply Complex.ext <;>
        simp [hr, hi, adjust, chartWeights, planeWeights, Corner.base, proj,
          Equiv.Perm.one_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
            Equiv.swap_apply_def, abs_of_nonneg, abs_of_neg, not_le.1, not_lt.1] <;>
        linarith
  case upperSide =>
    refine key ((if 0 ≤ z.re then 1 else Equiv.swap 0 1) *
      if 0 ≤ z.im then 1 else Equiv.swap 2 3) false ?_ ⟨|z.re|, |z.im|⟩
      ⟨abs_nonneg _, abs_nonneg _, nofun⟩ ?_
    · refine ⟨?_, nofun⟩
      split_ifs <;> decide
    · by_cases hr : 0 ≤ z.re <;> by_cases hi : 0 ≤ z.im <;>
        apply Complex.ext <;>
        simp [hr, hi, adjust, chartWeights, planeWeights, Corner.base, proj,
          Equiv.Perm.one_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
            Equiv.swap_apply_def, abs_of_nonneg, abs_of_neg, not_le.1] <;>
        linarith
  case centre =>
    -- the three numbers whose order decides the symmetry
    set v : Fin 4 → ℝ := planeWeights .centre z with hv
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hchamber : ∀ h : Equiv.Perm (Fin 4), Corner.centre.classes ∘ h = Corner.centre.classes →
        v (h 2) ≤ v (h 1) → v (h 3) ≤ v (h 2) →
        ∃ h b w, IsSymmetry Corner.centre h b ∧ InChamber Corner.centre w ∧ ‖w‖ = ‖z‖ ∧
          proj Corner.centre (adjust b (chartWeights Corner.centre w ∘ Equiv.symm h)) = z := by
      intro h hh h12 h23
      have hsum : v (h 1) + v (h 2) + v (h 3) = 0 := by
        have mem := symm_cases .centre h hh
        simp only [Corner.symmetries, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hv, planeWeights,
            Equiv.Perm.one_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
                Equiv.swap_apply_def] <;> ring
      set w : ℂ := ⟨v (h 1) / 2, (v (h 2) - v (h 3)) * (Real.sqrt 3 / 6)⟩
      have hw : InChamber .centre w := by
        have hre : 0 ≤ w.re := by simp only [w]; linarith
        refine ⟨hre, by simp only [w]; exact mul_nonneg (by linarith) (by positivity),
          fun _ => ?_⟩
        refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
        rw [Complex.sq_norm, Complex.normSq_mk]
        simp only [w]
        have hd : (v (h 2) - v (h 3)) ^ 2 ≤ 9 * v (h 1) ^ 2 := by
          nlinarith [mul_nonneg
            (show 0 ≤ 3 * v (h 1) - (v (h 2) - v (h 3)) by linarith)
            (show 0 ≤ 3 * v (h 1) + (v (h 2) - v (h 3)) by linarith)]
        have hs : (v (h 2) - v (h 3)) * (Real.sqrt 3 / 6) * ((v (h 2) - v (h 3)) *
            (Real.sqrt 3 / 6)) = (v (h 2) - v (h 3)) ^ 2 / 12 := by
          ring_nf
          rw [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
          ring
        rw [hs]
        linarith
      refine key h false ⟨hh, nofun⟩ w hw ?_
      have hval : ∀ k, chartWeights Corner.centre w k = Corner.centre.base k + v (h k) / 32 := by
        intro k
        have h0 : h 0 = 0 := by
          have mem := symm_cases .centre h hh
          simp only [Corner.symmetries, List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hv0 : v 0 = 0 := by simp [hv, planeWeights]
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        fin_cases k <;> simp [chartWeights, planeWeights, w, h0, hv0] <;>
          ring_nf <;> (try simp only [hsq]) <;> linarith
      have heq : adjust false (chartWeights Corner.centre w ∘ h.symm) =
          chartWeights Corner.centre z := funext fun k => by
        show chartWeights Corner.centre w (h.symm k) = _
        rw [hval, Equiv.apply_symm_apply, chartWeights,
          show Corner.centre.base (h.symm k) = Corner.centre.base k from by
            have := congrFun ((Corner.base_comp_eq_iff _ h).2 hh) (h.symm k)
            rw [comp_apply, Equiv.apply_symm_apply] at this
            exact this.symm]
      rw [heq, proj_chartWeights]
    rcases le_total (v 2) (v 1) with a | a <;> rcases le_total (v 3) (v 2) with b | b <;>
      rcases le_total (v 3) (v 1) with c | c
    all_goals first
      | exact hchamber 1 (by decide) a b
      | exact hchamber (Equiv.swap 2 3) (by decide) c b
      | exact hchamber (Equiv.swap 1 2) (by decide) a c
      | exact hchamber (Equiv.swap 1 3) (by decide) b a
      | exact hchamber (Equiv.swap 1 2 * Equiv.swap 2 3) (by decide) b c
      | exact hchamber (Equiv.swap 2 3 * Equiv.swap 1 2) (by decide) c a

/-- The oriented coordinate of a quarter of a flag of sign `χ`. -/
def zCoord (χ : ℤˣ) (q : ℝ × ℝ) : ℂ := orientConj (-χ) ⟨q.1, q.2⟩

/-- The oriented coordinate of a corner. -/
def cornerCoord (κ : Corner) (χ : ℤˣ) : ℂ := zCoord χ κ.point

/-- The plane coordinate, as a function of the oriented coordinate. -/
def germ (κ : Corner) (χ : ℤˣ) (Z : ℂ) : ℂ :=
  (κ.turn * (Z - cornerCoord κ χ)) ^ (κ.exponent : ℂ)

/-- The inverse of `germ`. -/
def germInverse (κ : Corner) (χ : ℤˣ) (w : ℂ) : ℂ :=
  cornerCoord κ χ + κ.turn * w ^ ((κ.exponent⁻¹ : ℝ) : ℂ)

theorem turn_mul_self (κ : Corner) : κ.turn * κ.turn = 1 := by cases κ <;> simp [Corner.turn]

theorem germInverse_germ (κ : Corner) (χ : ℤˣ) (Z : ℂ) :
    germInverse κ χ (germ κ χ Z) = Z := by
  rw [germInverse, germ, ← cpow_mul, ← ofReal_mul, mul_inv_cancel₀ κ.exponent_pos.ne',
    ofReal_one, cpow_one, ← mul_assoc, turn_mul_self, one_mul, add_sub_cancel]
  all_goals
    rw [im_mul_ofReal, log_im]
    nlinarith [neg_pi_lt_arg (κ.turn * (Z - cornerCoord κ χ)),
      arg_le_pi (κ.turn * (Z - cornerCoord κ χ)), κ.exponent_pos, Real.pi_pos,
      show κ.exponent ≤ 1 by cases κ <;> norm_num [Corner.exponent]]

theorem germ_zCoord (χ : ℤˣ) (hq : q ∈ box) :
    germ κ χ (zCoord χ q) = orientConj (-χ * κ.foldSign) (chamber κ q) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := mem_prod.1 hq
  have hfold : κ.turn * (zCoord χ q - cornerCoord κ χ) =
      orientConj (-χ * κ.foldSign) (foldPoint κ q) := by
    rcases Int.units_eq_one_or χ with rfl | rfl <;> cases κ <;> apply Complex.ext <;>
      simp [zCoord, cornerCoord, foldPoint, Corner.point, Corner.turn, Corner.foldSign,
        abs_of_nonneg, abs_of_nonpos, a, b, c, d] <;>
      ring
  rw [germ, hfold, chamber]
  rcases Int.units_eq_one_or (-χ * κ.foldSign) with e | e <;> rw [e]
  · simp
  · rw [orientConj_neg_one, orientConj_neg_one, conj_cpow _ _ (ne_of_lt
      ((arg_foldPoint_mem κ q).2.trans_lt (by linarith [Real.pi_pos]))), conj_ofReal]

theorem re_turn_mul_nonneg (χ : ℤˣ) (hq : q ∈ box) :
    0 ≤ (κ.turn * (zCoord χ q - cornerCoord κ χ)).re := by
  obtain ⟨⟨a, b⟩, -⟩ := mem_prod.1 hq
  rcases Int.units_eq_one_or χ with rfl | rfl <;> cases κ <;>
    simp [zCoord, cornerCoord, Corner.point, Corner.turn, a, b]

theorem turn_mul_mem_slitPlane (χ : ℤˣ) (hq : q ∈ box) (hne : q ≠ κ.point) :
    κ.turn * (zCoord χ q - cornerCoord κ χ) ∈ slitPlane := by
  have hre := re_turn_mul_nonneg (κ := κ) χ hq
  rcases hre.lt_or_eq with h | h
  · exact .inl h
  · refine .inr fun him => hne ?_
    rcases Int.units_eq_one_or χ with rfl | rfl <;> cases κ <;>
      simp [zCoord, cornerCoord, Corner.point, Corner.turn] at h him ⊢ <;>
      exact Prod.ext (by linarith) (by linarith)

theorem germ_mem_slitPlane (χ : ℤˣ) (hq : q ∈ box) (hne : q ≠ κ.point) :
    germ κ χ (zCoord χ q) ∈ slitPlane := by
  have hu := turn_mul_mem_slitPlane χ hq hne
  have hre := re_turn_mul_nonneg (κ := κ) χ hq
  unfold germ
  set u := κ.turn * (zCoord χ q - cornerCoord κ χ)
  by_cases hκ : κ = .centre
  · subst hκ
    refine .inl ?_
    rw [cpow_ofReal_re]
    refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 (slitPlane_ne_zero hu)) _) ?_
    have := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre)
    simp only [Corner.exponent]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · rwa [show κ.exponent = 1 by cases κ <;> first | rfl | exact absurd rfl hκ, ofReal_one,
      cpow_one]

theorem analyticAt_germ (χ : ℤˣ) (hq : q ∈ box) (hne : q ≠ κ.point) :
    AnalyticAt ℂ (germ κ χ) (zCoord χ q) :=
  (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).cpow analyticAt_const
    (turn_mul_mem_slitPlane χ hq hne)

theorem analyticAt_germInverse (χ : ℤˣ) (hq : q ∈ box) (hne : q ≠ κ.point) :
    AnalyticAt ℂ (germInverse κ χ) (germ κ χ (zCoord χ q)) :=
  analyticAt_const.add (analyticAt_const.mul
    (analyticAt_id.cpow analyticAt_const (germ_mem_slitPlane χ hq hne)))

end Canon.Kuperberg.TriangulationDiagram

end
