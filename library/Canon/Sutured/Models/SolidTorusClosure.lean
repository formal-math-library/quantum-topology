/-
The three-torus as a closure of the solid torus with two meridional sutures.
-/
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.TopManifold.Corner
import Canon.Sutured.Models.BallClosure
import Canon.Sutured.Models.SolidTorusSquare

/-!
# The closure of the solid torus on the three-torus

The meridian square `[-1, 1]²` and the rectangle `[-1, 1] × [1, 3]`, glued along their vertical
sides and then bottom to top, make a torus.  So the solid torus with two meridional sutures has,
with an annulus as auxiliary surface, a closure on the three-torus, the last coordinate being the
longitude.

## Main definitions

* `Sutured.SolidTorus.Torus3`: the three-torus over the half-space.
* `Sutured.SolidTorus.closure`: the closure.
* `Sutured.SolidTorus.discDual`: the longitude, dual to the capped meridional disc of the great
  circle.
-/

namespace Sutured.SolidTorus

open scoped Manifold ContDiff Topology
open Module Set Manifold Filter
open Sutured.Test (CircleTimes circleTimesMk circleTimesCoord ballDual circleSphereCoord
  circleSphereCoord_inr_zero)

noncomputable section

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- The three-torus charted over the half-space. -/
abbrev Torus3 : Type := CircleTimes TorusOverHalfSpace

/-- The point with three given angles. -/
def mk3 (q : Circle × Circle × Circle) : Torus3 :=
  circleTimesMk (q.1, TorusOverHalfSpace.ofProd q.2)

/-- The three angles of a point. -/
def coord3 (y : Torus3) : Circle × Circle × Circle :=
  ((circleTimesCoord y).1, TorusOverHalfSpace.ofProd.symm (circleTimesCoord y).2)

@[simp] theorem coord3_mk3 (q : Circle × Circle × Circle) : coord3 (mk3 q) = q := by
  simp [coord3, mk3]

@[simp] theorem mk3_coord3 (y : Torus3) : mk3 (coord3 y) = y := by
  simp [coord3, mk3]

theorem mk3_injective : Function.Injective mk3 :=
  Function.LeftInverse.injective coord3_mk3

theorem contMDiff_mk3 :
    ContMDiff ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) (𝓡∂ 3) ∞ mk3 :=
  Test.contMDiff_circleTimesMk.comp
    (contMDiff_fst.prodMk (TorusOverHalfSpace.ofProd.contMDiff.comp contMDiff_snd))

theorem contMDiff_coord3 :
    ContMDiff (𝓡∂ 3) ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) ∞ coord3 :=
  (contMDiff_fst.comp Test.contMDiff_circleTimesCoord).prodMk
    (TorusOverHalfSpace.ofProd.symm.contMDiff.comp
      (contMDiff_snd.comp Test.contMDiff_circleTimesCoord))

/-- The map of the solid torus. -/
def inclM (p : SolidTorus) : Torus3 :=
  mk3 (Circle.exp (Real.pi * height p), Circle.exp (Real.pi / 2 * width p), longitude p)

/-- The map of the thickened annulus. -/
def inclT (p : Icc (-1 : ℝ) 1 × (Circle × unitInterval)) : Torus3 :=
  mk3 (Circle.exp (Real.pi * (p.1 : ℝ)), Circle.exp (Real.pi / 2 * (1 + 2 * (p.2.2 : ℝ))), p.2.1)

theorem continuous_inclM : Continuous inclM :=
  contMDiff_mk3.continuous.comp
    ((Circle.exp.continuous.comp (continuous_const.mul continuous_height)).prodMk
      ((Circle.exp.continuous.comp (continuous_const.mul continuous_width)).prodMk
        contMDiff_longitude.continuous))

theorem continuous_inclT : Continuous inclT :=
  contMDiff_mk3.continuous.comp
    ((Circle.exp.continuous.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))).prodMk
      ((Circle.exp.continuous.comp (continuous_const.mul (continuous_const.add (continuous_const.mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))).prodMk
        (continuous_fst.comp continuous_snd)))

/-- Two numbers with the same image under `t ↦ exp (π i t / 2)` differ by a multiple of four. -/
theorem exists_of_exp_quarter_eq {a b : ℝ}
    (h : Circle.exp (Real.pi / 2 * a) = Circle.exp (Real.pi / 2 * b)) :
    ∃ m : ℤ, a = b + 4 * m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  refine ⟨m, mul_left_cancel₀ (show Real.pi / 2 ≠ 0 by positivity) ?_⟩
  rw [hm]; ring

theorem exp_quarter_injOn {a b : ℝ} (hab : |a - b| ≤ 2)
    (h : Circle.exp (Real.pi / 2 * a) = Circle.exp (Real.pi / 2 * b)) : a = b := by
  obtain ⟨m, hm⟩ := exists_of_exp_quarter_eq h
  obtain ⟨h1, h2⟩ := abs_le.1 hab
  have hm1 : (m : ℝ) < 1 := by linarith
  have hm2 : (-1 : ℝ) < m := by linarith
  have e1 : m < 1 := by exact_mod_cast hm1
  have e2 : -1 < m := by exact_mod_cast hm2
  obtain rfl : m = 0 := by omega
  simpa using hm

/-- The boundary circle of the annulus at the suture `i`. -/
def edge (i : Fin 2) : C(Circle, Circle × unitInterval) :=
  ⟨fun z => (turn i z, if i = 0 then 0 else 1), by
    refine Continuous.prodMk ?_ continuous_const
    unfold turn
    split_ifs
    exacts [continuous_inv, continuous_id]⟩

theorem glue_eq (i : Fin 2) (z : Circle) (t : Icc (-1 : ℝ) 1) :
    inclT (t, edge i z) = inclM (collar i (z, (t : ℝ))) := by
  obtain ⟨h1, h2⟩ := coords_collar i z (t := (t : ℝ)) (abs_le.2 t.2)
  simp only [inclT, inclM, h1, h2, longitude_collar]
  refine congrArg mk3 (Prod.ext rfl (Prod.ext ?_ rfl))
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp [edge, side]
  · exact Circle.exp_eq_exp.2 ⟨1, by simp [edge, side]; ring⟩

/-- Both closed surfaces go onto the torus of height `±1`. -/
theorem image_union_eq {s : ℝ} (hs : s ^ 2 = 1) :
    inclM '' {p | height p = s} ∪ inclT '' {p | (p.1 : ℝ) = s} =
      {y | (coord3 y).1 = Circle.exp Real.pi} := by
  have habs : |s| ≤ 1 := (sq_le_one_iff_abs_le_one s).1 hs.le
  have he := Test.exp_pi_mul_eq_exp_pi hs
  ext y
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩)
    · simp [inclM, show height x = s from hx, he]
    · simp [inclT, show (p.1 : ℝ) = s from hp, he]
  · intro hy
    obtain ⟨⟨a, b, c⟩, rfl⟩ : ∃ q, mk3 q = y := ⟨_, mk3_coord3 y⟩
    simp only [mem_ofPred_eq, coord3_mk3] at hy
    subst hy
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ : ℝ, |θ| ≤ 2 ∧ Circle.exp (Real.pi / 2 * θ) = b := by
      refine ⟨2 * Complex.arg (b : ℂ) / Real.pi, ?_, ?_⟩
      · rw [abs_div, abs_mul, abs_two, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
        linarith [Complex.abs_arg_le_pi (b : ℂ)]
      · rw [show Real.pi / 2 * (2 * Complex.arg (b : ℂ) / Real.pi) = Complex.arg (b : ℂ) by
          field_simp, Circle.exp_arg]
    obtain ⟨hθ1, hθ2⟩ := abs_le.1 hθ
    rcases le_or_gt |θ| 1 with h1 | h1
    · obtain ⟨p, e1, e2, e3⟩ := exists_coords habs h1 c
      exact Or.inl ⟨p, e1, by simp [inclM, e1, e2, e3, he]⟩
    rcases lt_abs.1 h1 with h1 | h1
    · refine Or.inr ⟨(⟨s, abs_le.1 habs⟩, c, ⟨(θ - 1) / 2, ⟨by linarith, by linarith⟩⟩), rfl, ?_⟩
      simp only [inclT, he, show (1 : ℝ) + 2 * ((θ - 1) / 2) = θ by ring]
    · refine Or.inr ⟨(⟨s, abs_le.1 habs⟩, c, ⟨(θ + 3) / 2, ⟨by linarith, by linarith⟩⟩), rfl, ?_⟩
      simp only [inclT, he]
      exact congrArg mk3 (Prod.ext rfl (Prod.ext (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩) rfl))

theorem cover_univ : range inclM ∪ range inclT = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨⟨a, b, c⟩, rfl⟩ : ∃ q, mk3 q = y := ⟨_, mk3_coord3 y⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, |t| ≤ 1 ∧ Circle.exp (Real.pi * t) = a := by
    refine ⟨Complex.arg (a : ℂ) / Real.pi, ?_, ?_⟩
    · rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
      exact Complex.abs_arg_le_pi _
    · rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ : ℝ, |θ| ≤ 2 ∧ Circle.exp (Real.pi / 2 * θ) = b := by
    refine ⟨2 * Complex.arg (b : ℂ) / Real.pi, ?_, ?_⟩
    · rw [abs_div, abs_mul, abs_two, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
      linarith [Complex.abs_arg_le_pi (b : ℂ)]
    · rw [show Real.pi / 2 * (2 * Complex.arg (b : ℂ) / Real.pi) = Complex.arg (b : ℂ) by
        field_simp, Circle.exp_arg]
  obtain ⟨hθ1, hθ2⟩ := abs_le.1 hθ
  rcases le_or_gt |θ| 1 with h1 | h1
  · obtain ⟨p, e1, e2, e3⟩ := exists_coords ht h1 c
    exact Or.inl ⟨p, by simp [inclM, e1, e2, e3]⟩
  rcases lt_abs.1 h1 with h1 | h1
  · refine Or.inr ⟨(⟨t, abs_le.1 ht⟩, c, ⟨(θ - 1) / 2, ⟨by linarith, by linarith⟩⟩), ?_⟩
    simp only [inclT, show (1 : ℝ) + 2 * ((θ - 1) / 2) = θ by ring]
  · refine Or.inr ⟨(⟨t, abs_le.1 ht⟩, c, ⟨(θ + 3) / 2, ⟨by linarith, by linarith⟩⟩), ?_⟩
    simp only [inclT]
    exact congrArg mk3 (Prod.ext rfl (Prod.ext (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩) rfl))

theorem injOn_inclM {s : ℝ} (hs : s ^ 2 = 1) : InjOn inclM {p | height p ≠ s} := by
  intro x hx x' hx' h
  have h' := mk3_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨ha, hb, hc⟩ := h'
  refine ext_coords (Test.exp_pi_mul_injOn hs (abs_height_le x) (abs_height_le x') hx hx' ha)
    (exp_quarter_injOn ?_ hb) hc
  rw [abs_le]
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_width_le x)
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_width_le x')
  constructor <;> linarith

theorem injOn_inclT {s : ℝ} (hs : s ^ 2 = 1) :
    InjOn inclT {p : Icc (-1 : ℝ) 1 × (Circle × unitInterval) | (p.1 : ℝ) ≠ s} := by
  intro p hp p' hp' h
  have h' := mk3_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨ha, hb, hc⟩ := h'
  refine Prod.ext (Subtype.ext (Test.exp_pi_mul_injOn hs (abs_le.2 p.1.2) (abs_le.2 p'.1.2)
    hp hp' ha)) (Prod.ext hc (Subtype.ext ?_))
  have hp2 := p.2.2.2
  have hp2' := p'.2.2.2
  have e := exp_quarter_injOn (a := 1 + 2 * (p.2.2 : ℝ)) (b := 1 + 2 * (p'.2.2 : ℝ))
    (abs_le.2 ⟨by linarith [hp2.1, hp2'.2], by linarith [hp2.2, hp2'.1]⟩) hb
  linarith

theorem meet_annulus {s : ℝ} (hs : s ^ 2 = 1) {x : SolidTorus} (hx : height x ≠ s)
    {t : Icc (-1 : ℝ) 1} (ht : (t : ℝ) ≠ s) {y : Circle × unitInterval}
    (h : inclM x = inclT (t, y)) :
    ∃ (i : Fin 2) (z : Circle), y = edge i z ∧ x = collar i (z, (t : ℝ)) := by
  have h' := mk3_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨ha, hb, hc⟩ := h'
  have hh := Test.exp_pi_mul_injOn hs (abs_height_le x) (abs_le.2 t.2) hx ht ha
  obtain ⟨m, hm⟩ := exists_of_exp_quarter_eq hb
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_width_le x)
  have hy1 : (0 : ℝ) ≤ y.2 := y.2.2.1
  have hy2 : (y.2 : ℝ) ≤ 1 := y.2.2.2
  have hm1 : (m : ℝ) ≤ 0 := by linarith
  have hm2 : (-1 : ℝ) ≤ m := by linarith
  have e1 : m ≤ 0 := by exact_mod_cast hm1
  have e2 : -1 ≤ m := by exact_mod_cast hm2
  obtain rfl | rfl : m = 0 ∨ m = -1 := by omega
  · simp only [Int.cast_zero, mul_zero, add_zero] at hm
    have hy : y.2 = 0 := Subtype.ext (show (y.2 : ℝ) = 0 by linarith)
    have hw : width x = side 0 := by
      simp [side]; linarith [congrArg Subtype.val hy]
    refine ⟨0, turn 0 (longitude x), ?_, ?_⟩
    · refine Prod.ext ?_ (by simp [edge, hy])
      show y.1 = turn 0 (turn 0 (longitude x))
      rw [turn_turn, hc]
    · conv_lhs => rw [eq_collar_of_width hw, hh]
  · push_cast at hm
    have hy : y.2 = 1 := Subtype.ext (show (y.2 : ℝ) = 1 by linarith)
    have hw : width x = side 1 := by
      have : (y.2 : ℝ) = 1 := congrArg Subtype.val hy
      simp [side]; linarith
    refine ⟨1, turn 1 (longitude x), ?_, ?_⟩
    · refine Prod.ext ?_ (by simp [edge, hy])
      show y.1 = turn 1 (turn 1 (longitude x))
      rw [turn_turn, hc]
    · conv_lhs => rw [eq_collar_of_width hw, hh]

/-! ### The differential of the map of the solid torus -/

theorem contMDiffAt_inclM {p : SolidTorus} (hp : p ∈ sutures.cornersᶜ) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ inclM p := by
  have he : ∀ k : ℝ, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (k * t) := fun k =>
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  exact contMDiff_mk3.contMDiffAt.comp p
    (((he Real.pi).contMDiffAt.comp p (contMDiffAt_height hp)).prodMk
      (((he (Real.pi / 2)).contMDiffAt.comp p (contMDiffAt_width hp)).prodMk
        (contMDiff_longitude p)))

/-- The angle near one is the argument. -/
theorem log_im_exp_mul_conj {k a b : ℝ} (h : |k * (a - b)| < Real.pi) :
    (Complex.log ((Circle.exp (k * a) : ℂ) * (starRingEnd ℂ) (Circle.exp (k * b) : ℂ))).im =
      k * (a - b) := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Circle.exp_neg, ← Circle.exp_add,
    show k * a + -(k * b) = k * (a - b) by ring, Complex.log_im]
  exact Circle.arg_exp (abs_lt.1 h).1 (abs_lt.1 h).2.le

/-- Off the corners the map of the solid torus has bijective differential: the coordinates, and
with them the point, can be read smoothly from the three angles. -/
theorem bijective_mfderiv_inclM {p : SolidTorus} (hp : p ∈ sutures.cornersᶜ) :
    Function.Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) inclM p) := by
  set h₀ := height p with hh₀
  set X₀ := width p with hX₀
  let e₀ : ℂ := (Circle.exp (Real.pi * h₀) : ℂ)
  let e₁ : ℂ := (Circle.exp (Real.pi / 2 * X₀) : ℂ)
  let K : ℂ × ℂ × ℂ → ℝ × ℝ × ℂ := fun q =>
    (h₀ + (Complex.log (q.1 * starRingEnd ℂ e₀)).im / Real.pi,
      X₀ + (Complex.log (q.2.1 * starRingEnd ℂ e₁)).im / (Real.pi / 2), q.2.2)
  let ang : Torus3 → ℂ × ℂ × ℂ := fun y =>
    (((coord3 y).1 : ℂ), ((coord3 y).2.1 : ℂ), ((coord3 y).2.2 : ℂ))
  let G : Torus3 → Space := fun y => recover (K (ang y))
  have hang : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ ang :=
    (contMDiff_circle_coe.comp (contMDiff_fst.comp contMDiff_coord3)).prodMk_space
      ((contMDiff_circle_coe.comp (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_coord3))).prodMk_space
        (contMDiff_circle_coe.comp (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_coord3))))
  have hpoint : ang (inclM p) = (e₀, e₁, (longitude p : ℂ)) := by
    simp [ang, inclM, e₀, e₁, ← hh₀, ← hX₀]
  have hone : ∀ a : Circle, (a : ℂ) * starRingEnd ℂ (a : ℂ) = 1 := fun a => by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hK : ContDiffAt ℝ ∞ K (e₀, e₁, (longitude p : ℂ)) := by
    have hl : ∀ (u : ℂ × ℂ × ℂ → ℂ) (e : ℂ) (k : ℝ), ContDiff ℝ ∞ u →
        u (e₀, e₁, (longitude p : ℂ)) * starRingEnd ℂ e = 1 →
        ContDiffAt ℝ ∞ (fun q => (Complex.log (u q * starRingEnd ℂ e)).im / k)
          (e₀, e₁, (longitude p : ℂ)) := by
      intro u e k hu h1
      refine ContDiffAt.div_const ?_ k
      exact Complex.imCLM.contDiff.contDiffAt.comp _
        (ContDiffAt.comp (g := Complex.log) _
          ((Complex.contDiffAt_log (by rw [h1]; exact Complex.one_mem_slitPlane)).restrict_scalars ℝ)
          (hu.mul contDiff_const).contDiffAt)
    exact (contDiffAt_const.add (hl Prod.fst e₀ Real.pi contDiff_fst (hone _))).prodMk
      ((contDiffAt_const.add (hl (fun q => q.2.1) e₁ (Real.pi / 2)
        (contDiff_fst.comp contDiff_snd) (hone _))).prodMk
        (contDiff_snd.comp contDiff_snd).contDiffAt)
  have hKp : K (e₀, e₁, (longitude p : ℂ)) = (h₀, X₀, (longitude p : ℂ)) := by
    simp only [K]
    rw [show e₀ * starRingEnd ℂ e₀ = 1 from hone _, show e₁ * starRingEnd ℂ e₁ = 1 from hone _]
    simp
  have hG : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Space) ∞ G (inclM p) := by
    refine ContMDiffAt.comp (g := fun q => recover (K q)) (inclM p) ?_ (hang _)
    rw [hpoint]
    refine (ContDiffAt.comp (g := recover) _ ?_ hK).contMDiffAt
    rw [hKp]
    exact contDiffAt_recover (abs_height_le p) (abs_width_le p)
  have hGi : G ∘ inclM =ᶠ[𝓝 p] ambient := by
    have h1 : ∀ᶠ q in 𝓝 p, |Real.pi * (height q - h₀)| < Real.pi ∧
        |Real.pi / 2 * (width q - X₀)| < Real.pi := by
      refine ((continuous_const.mul (continuous_height.sub continuous_const)).abs.continuousAt
        |>.eventually_lt continuousAt_const ?_).and
        ((continuous_const.mul (continuous_width.sub continuous_const)).abs.continuousAt
        |>.eventually_lt continuousAt_const ?_)
      all_goals simp [← hh₀, ← hX₀, Real.pi_pos]
    filter_upwards [h1] with q hq
    show recover (K (ang (inclM q))) = q.ambient
    rw [← recover_coords q]
    refine congrArg recover ?_
    simp only [K, ang, e₀, e₁, inclM, coord3_mk3]
    rw [log_im_exp_mul_conj hq.1, log_im_exp_mul_conj hq.2]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · field_simp; ring
    · field_simp; ring
  have hI : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) inclM p :=
    (contMDiffAt_inclM hp).mdifferentiableAt (by simp)
  have hc := mfderiv_comp p (hG.mdifferentiableAt (by simp)) hI
  rw [hGi.mfderiv_eq] at hc
  have hamb : Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) ambient p) := fun v w h => by
    refine (bijective_mfderiv_val p).1 ?_
    refine mfderiv_coe_sphere_injective (n := 3) p.val ?_
    exact (mvfderiv_ambient p v).symm.trans (h.trans (mvfderiv_ambient p w))
  have hi : Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) inclM p) := fun v w h => hamb
    ((DFunLike.congr_fun hc v).trans
      ((congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) G (inclM p)) h).trans (DFunLike.congr_fun hc w).symm))
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) inclM p).toLinearMap
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := D)).1 hi⟩

theorem exists_orientation :
    ∃ oY : Manifold.Orientation (𝓡∂ 3) Torus3,
      ∀ x ∈ sutures.cornersᶜ, orientation.PreservesAt oY inclM x := by
  let oY : Manifold.Orientation (𝓡∂ 3) Torus3 :=
    EuclideanProdOverHalfSpace.orientation circleSphereCoord circleSphereCoord_inr_zero
      (Surface.circleOrientation.prod TorusOverHalfSpace.orientation)
  obtain ⟨p₀, h0, h1, -⟩ := exists_coords (h := 0) (X := 0) (by simp) (by simp) 1
  have hp₀ : p₀ ∈ sutures.cornersᶜ := by
    intro h
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    rcases hq with hq | hq <;>
      · have := (coords_collar i q.1 (t := q.2) (by simp [hq])).1
        change height (collar i q) = q.2 at this
        change height (collar i q) = 0 at h0
        linarith
  have hf : ∀ x ∈ sutures.cornersᶜ, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) 1 inclM x :=
    fun x hx => (contMDiffAt_inclM hx).of_le (by simp)
  have hb := fun x (hx : x ∈ sutures.cornersᶜ) => bijective_mfderiv_inclM hx
  rcases Orientation.preservesAt_or_neg orientation oY (hb _ hp₀) with h | h
  · exact ⟨oY, fun x hx => h.of_isPreconnected isPreconnected_compl_corners hf hb hp₀ hx⟩
  · exact ⟨-oY, fun x hx => h.of_isPreconnected isPreconnected_compl_corners hf hb hp₀ hx⟩

/-- The orientation of the three-torus that is that of the solid torus. -/
def torusOrientation : Manifold.Orientation (𝓡∂ 3) Torus3 := exists_orientation.choose

/-- The linear map of space onto the vertical plane that gives the slice. -/
def sliceMap : Space →L[ℝ] Test.Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[Real.sqrt 2 * v 0, 0, Real.sqrt 2 * v 1]
      map_add' := fun v w => by ext j; fin_cases j <;> simp [mul_add]
      map_smul' := fun r v => by ext j; fin_cases j <;> simp [mul_left_comm] }

theorem sliceMap_apply (v : Space) :
    sliceMap v = !₂[Real.sqrt 2 * v 0, 0, Real.sqrt 2 * v 1] := rfl

theorem mvfderiv_slice (x : SolidTorus) (ν : TangentSpace (𝓡∂ 3) x) :
    mvfderiv (𝓡∂ 3) slice x ν = sliceMap (mvfderiv (𝓡∂ 3) ambient x ν) := by
  have h := DFunLike.congr_fun (mfderiv_comp x
    (sliceMap.differentiableAt.mdifferentiableAt (x := x.ambient))
    ((contMDiff_ambient x).mdifferentiableAt (by simp))) ν
  have he : slice = sliceMap ∘ ambient := rfl
  rw [he]
  refine h.trans ?_
  rw [mfderiv_eq_fderiv, sliceMap.fderiv]
  rfl

/-- The map to the ball that forgets the longitude. -/
def sliceBall (p : SolidTorus) : ClosedBall 3 := ClosedBall.mk (slice p) (norm_slice_le p)

theorem contMDiff_sliceBall : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ sliceBall :=
  ClosedBall.contMDiff_mk contMDiff_slice _

/-- On `R₊` off the annuli the height increases outwards. -/
theorem mvfderiv_height_pos {x : SolidTorus} (hx : x ∈ sutures.rPlus) (hc : x ∈ sutures.cornersᶜ)
    (ν : TangentSpace (𝓡∂ 3) x) (hν : IsOutwardPointing (𝓡∂ 3) x ν) :
    0 < mvfderiv (𝓡∂ 3) height x ν := by
  have hcap : sliceBall x ∈ Test.cap 1 :=
    (Test.drumHeight_eq_iff_mem_cap (one_pow 2) _).1 ((height_eq_one_iff x).2 hx)
  have hsm : sliceBall x ∈ Test.drumSmoothSet := by
    rw [Test.drumSmoothSet, mem_compl_iff, Test.mem_edgeCircles_iff]
    exact (drumDisc_slice_pos hc).ne'
  set ν' := mfderiv (𝓡∂ 3) (𝓡∂ 3) sliceBall x ν
  have hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) sliceBall x :=
    (contMDiff_sliceBall x).mdifferentiableAt (by simp)
  have hout : IsOutwardPointing (𝓡∂ 3) (sliceBall x) ν' := by
    rw [ClosedBall.isOutwardPointing_iff_inner_pos hcap.1]
    set w := mvfderiv (𝓡∂ 3) ambient x ν
    have hw : mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → Test.Space) (sliceBall x) ν' =
        !₂[Real.sqrt 2 * w 0, 0, Real.sqrt 2 * w 1] := by
      have h1 := DFunLike.congr_fun (mfderiv_comp x
        ((ClosedBall.contMDiff_val (sliceBall x)).mdifferentiableAt (by simp)) hd) ν
      have he : (ClosedBall.val ∘ sliceBall : SolidTorus → Test.Space) = slice := rfl
      rw [he] at h1
      rw [← sliceMap_apply]
      exact h1.symm.trans (mvfderiv_slice x ν)
    rw [hw]
    have := ambient_deriv_of_outward hν
    simp [sliceBall, ClosedBall.mk, ClosedBall.val, slice, PiLp.inner_apply, Fin.sum_univ_three, w]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h := Test.mvfderiv_drumHeight_pos hcap hsm ν' hout
  have hh : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : ClosedBall 3 => Test.drumHeight y.val)
      (sliceBall x) :=
    ((Test.contDiffAt_drumHeight (Test.drumDisc_pos hsm)
      (Test.drumDen_pos (sliceBall x).norm_val_le)).contMDiffAt.comp _
        (ClosedBall.contMDiff_val _)).mdifferentiableAt (by simp)
  have h1 := DFunLike.congr_fun (mfderiv_comp x hh hd) ν
  have he : ((fun y : ClosedBall 3 => Test.drumHeight y.val) ∘ sliceBall) = height := rfl
  rw [he] at h1
  exact h.trans_eq h1.symm

/-- The closure of the solid torus on the three-torus. -/
def closure : sutures.Closure torusOrientation where
  T := Circle × unitInterval
  genusT := 0
  isOfType := Surface.isOfType_cylinder
  edge := edge
  edge_isEmbedding i := ((edge i).continuous.isClosedEmbedding fun z z' h => by
    have e : turn i z = turn i z' := congrArg Prod.fst h
    exact (turn_turn i z).symm.trans ((congrArg (turn i) e).trans (turn_turn i z'))).isEmbedding
  edge_disjoint := by
    intro i j hij
    change Fin 2 at i j
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    have e := congrArg (fun q : Circle × unitInterval => (q.2 : ℝ)) h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      first | exact hij rfl | simp [edge] at e
  boundary_eq := by
    rw [TopManifold.boundary_circle_prod_unitInterval]
    ext ⟨c, w⟩
    constructor
    · rintro (h | h)
      · exact mem_iUnion.2 ⟨(0 : Fin 2), turn 0 c, Prod.ext (turn_turn 0 c) h.symm⟩
      · exact mem_iUnion.2 ⟨(1 : Fin 2), turn 1 c, Prod.ext (turn_turn 1 c) h.symm⟩
    · intro h
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
      change Fin 2 at i
      rw [← hz]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
  inclM := ⟨inclM, continuous_inclM⟩
  inclT := ⟨inclT, continuous_inclT⟩
  glue := glue_eq
  cover := cover_univ
  injOn_inclM_plus := (injOn_inclM (by norm_num : (-1 : ℝ) ^ 2 = 1)).mono fun x hx h =>
    hx ((height_eq_neg_one_iff x).1 h)
  injOn_inclM_minus := (injOn_inclM (one_pow 2)).mono fun x hx h => hx ((height_eq_one_iff x).1 h)
  injOn_inclT_plus := injOn_inclT (by norm_num)
  injOn_inclT_minus := injOn_inclT (one_pow 2)
  meet_plus _ hx _ ht _ h :=
    meet_annulus (s := -1) (by norm_num) (fun e => hx ((height_eq_neg_one_iff _).1 e)) ht h
  meet_minus _ hx _ ht _ h :=
    meet_annulus (s := 1) (one_pow 2) (fun e => hx ((height_eq_one_iff _).1 e)) ht h
  top_eq_bottom := by
    show inclM '' sutures.rPlus ∪ inclT '' _ = inclM '' sutures.rMinus ∪ inclT '' _
    rw [show sutures.rPlus = {p | height p = 1} from Set.ext fun p => (height_eq_one_iff p).symm,
      show sutures.rMinus = {p | height p = -1} from
        Set.ext fun p => (height_eq_neg_one_iff p).symm]
    exact (image_union_eq (one_pow 2)).trans (image_union_eq (by norm_num)).symm
  contMDiffOn_inclM := fun x hx => (contMDiffAt_inclM hx).contMDiffWithinAt
  positive x hx := by
    obtain ⟨A, hA, hAo⟩ := exists_orientation.choose_spec x hx
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x) :=
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).adjustToOrientation (orientation.toFun x)
    have hb : b.orientation = orientation.toFun x := Basis.orientation_adjustToOrientation _ _
    refine ⟨b, b.map A, hb, ?_, fun j => hA _⟩
    rw [Basis.orientation_map, hb]
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  dual := ballDual
  contMDiff_dual := Test.contMDiff_ballDual
  norm_dual _ := (norm_neg _).trans (Circle.norm_coe _)
  dual_eq_one y := by
    show _ ↔ y ∈ inclM '' sutures.rPlus ∪ inclT '' _
    rw [show sutures.rPlus = {p | height p = 1} from Set.ext fun p => (height_eq_one_iff p).symm,
      image_union_eq (one_pow 2)]
    simp only [ballDual, mem_ofPred_eq, coord3, ← Circle.coe_inj, Circle.coe_exp,
      Complex.exp_pi_mul_I]
    exact neg_eq_iff_eq_neg
  dual_regular y _ := Test.ballDual_regular y
  dual_outward := fun x hx ν hν => by
    have hc : x ∈ sutures.cornersᶜ := fun h => hx.2 <| by
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨i, q, ?_, rfl⟩
      rcases hq with h | h <;> simp [h]
    show 0 < Manifold.angularForm (𝓡∂ 3) ballDual (inclM x)
      (fun _ => mfderiv (𝓡∂ 3) (𝓡∂ 3) inclM x ν)
    rw [Test.angularForm_comp ((contMDiffAt_inclM hc).mdifferentiableAt (by simp)) ν,
      show ballDual ∘ inclM = fun y : SolidTorus =>
        -Complex.exp ((Real.pi * height y : ℝ) * Complex.I) from
        funext fun y => by simp [ballDual, inclM, mk3, Circle.coe_exp],
      Test.angularForm_neg_exp (h := height) ((contMDiffAt_height hc).mdifferentiableAt (by simp)) ν]
    exact half_pos (mvfderiv_height_pos hx.1 hc ν hν)

/-- The longitude as a function to the circle in the plane. -/
def discDual (y : Torus3) : ℂ := ((coord3 y).2.2 : ℂ)

theorem contMDiff_discDual : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ discDual :=
  contMDiff_circle_coe.comp (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_coord3))

theorem discDual_regular (y : Torus3) : Manifold.angularForm (𝓡∂ 3) discDual y ≠ 0 := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ : ∃ q, mk3 q = y := ⟨_, mk3_coord3 y⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective c
  set γ : ℝ → Torus3 := fun t => mk3 (a, b, Circle.exp t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ :=
    contMDiff_mk3.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_circleExp))
  intro h
  have hcomp : discDual ∘ γ = fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) :=
    funext fun t => by simp [discDual, γ, Circle.coe_exp]
  have hd : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
    simpa using (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).cexp
  have h1 := DFunLike.congr_fun (mfderiv_comp θ
    (contMDiff_discDual.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℂ) discDual
      (γ θ)) (hγ.mdifferentiableAt (by simp))) (1 : ℝ)
  rw [hcomp, mfderiv_eq_fderiv] at h1
  have h2 : mvfderiv (𝓡∂ 3) discDual (γ θ) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) γ θ (1 : ℝ)) =
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.I :=
    h1.symm.trans (by
      show fderiv ℝ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) θ (1 : ℝ) = _
      rw [hd.hasFDerivAt.fderiv]
      simp)
  have h3 := DFunLike.congr_fun h fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) γ θ (1 : ℝ)
  rw [Test.angularForm_apply] at h3
  change (2 * Real.pi)⁻¹ * ((starRingEnd ℂ (discDual (γ θ))) *
    mvfderiv (𝓡∂ 3) discDual (γ θ) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) γ θ (1 : ℝ))).im = 0 at h3
  rw [h2, show discDual (γ θ) = Complex.exp ((θ : ℂ) * Complex.I) from congrFun hcomp θ,
    ← mul_assoc, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I] at h3
  simp [Real.pi_ne_zero] at h3

end

end Sutured.SolidTorus
