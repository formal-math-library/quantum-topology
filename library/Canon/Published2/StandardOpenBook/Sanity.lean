import Canon.Published2.StandardOpenBook
import Canon.Manifold3.OpenBook
import Canon.Lemmas.Manifold3.SphereOpenBook
import Mathlib.Tactic

/-!
# Tests for the standard open book of the three-sphere

The pages are spherical caps bounded by the unit circle, the parametrisations are homeomorphisms
from the flat unit disc onto the pages, and stereographic projection carries an open book of the
three-sphere, in the sense of the library, to these pages.
-/

namespace Published2.StandardOpenBook.Sanity

open Complex Metric Set
open scoped OnePoint Manifold

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {θ : Circle} {w : ℂ}

private theorem sq_add_sq (θ : Circle) : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe θ
  rw [normSq_apply] at this
  linarith

private theorem norm_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  ring

private theorem norm_sq' (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- The points of three-space in a page. -/
theorem coe_mem_page_iff {x : EuclideanSpace ℝ (Fin 3)} : (x : OnePoint _) ∈ page θ ↔
    ∃ r : ℝ, 0 ≤ r ∧ 1 - ‖x‖ ^ 2 = r * (θ : ℂ).re ∧ 2 * x 2 = r * (θ : ℂ).im := by
  simp [page, Complex.ext_iff]

/-- The point at infinity lies in the page of angle `-1` only. -/
theorem infty_mem_page_iff : ∞ ∈ page θ ↔ θ = -1 := by
  constructor
  · rintro ⟨r, hr, h⟩
    have h' : r = 1 := by
      simpa [abs_of_nonneg hr, Circle.norm_coe] using (congrArg norm h).symm
    simp only [OnePoint.elim_infty, h', ofReal_one, one_mul] at h
    exact Circle.ext h.symm
  · rintro rfl
    exact ⟨1, zero_le_one, by simp⟩

/-- The denominator of the parametrisation. -/
private noncomputable def den (θ : Circle) (w : ℂ) : ℝ :=
  1 + ‖w‖ ^ 2 + (θ : ℂ).re * (1 - ‖w‖ ^ 2)

private theorem den_nonneg (hw : ‖w‖ ≤ 1) : 0 ≤ den θ w := by
  have h := sq_add_sq θ
  have hq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have ha : -1 ≤ (θ : ℂ).re := by nlinarith
  unfold den
  nlinarith [sq_nonneg ‖w‖]

private theorem den_eq_zero_iff (hw : ‖w‖ ≤ 1) : den θ w = 0 ↔ θ = -1 ∧ w = 0 := by
  have h := sq_add_sq θ
  have hq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have ha : -1 ≤ (θ : ℂ).re := by nlinarith
  constructor
  · intro hs
    unfold den at hs
    have hq : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
    have hw : w = 0 := by simpa using hq
    have ha : (θ : ℂ).re = -1 := by rw [hq] at hs; linarith
    have hb : (θ : ℂ).im = 0 := by rw [ha] at h; simpa using h
    exact ⟨Circle.ext (Complex.ext (by simpa using ha) (by simpa using hb)), hw⟩
  · rintro ⟨rfl, rfl⟩
    simp [den]

/-- The finite values of the parametrisation. -/
private noncomputable def point (θ : Circle) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (den θ w)⁻¹ • !₂[2 * w.re, 2 * w.im, (θ : ℂ).im * (1 - ‖w‖ ^ 2)]

private theorem pagePoint_of_den_ne_zero (h : den θ w ≠ 0) : pagePoint θ w = point θ w := if_neg h

private theorem pagePoint_of_den_eq_zero (h : den θ w = 0) : pagePoint θ w = ∞ := if_pos h

private theorem point_spec (hs : den θ w ≠ 0) :
    1 - ‖point θ w‖ ^ 2 = 2 * (1 - ‖w‖ ^ 2) / den θ w * (θ : ℂ).re ∧
      2 * point θ w 2 = 2 * (1 - ‖w‖ ^ 2) / den θ w * (θ : ℂ).im := by
  constructor
  · rw [point, norm_smul, mul_pow, norm_sq']
    simp
    field_simp
    unfold den
    linear_combination 4 * norm_sq w - (1 - ‖w‖ ^ 2) ^ 2 * sq_add_sq θ
  · simp [point]
    field_simp

/-- The parametrisation is a bijection from the flat unit disc onto the page. -/
theorem bijOn_pagePoint (θ : Circle) : BijOn (pagePoint θ) (closedBall 0 1) (page θ) := by
  have h := sq_add_sq θ
  refine ⟨fun w hw ↦ ?_, fun w hw w' hw' he ↦ ?_, fun x hx ↦ ?_⟩
  · have hw : ‖w‖ ≤ 1 := by simpa using hw
    by_cases hs : den θ w = 0
    · rw [pagePoint_of_den_eq_zero hs, infty_mem_page_iff]
      exact ((den_eq_zero_iff hw).1 hs).1
    · rw [pagePoint_of_den_ne_zero hs, coe_mem_page_iff]
      refine ⟨2 * (1 - ‖w‖ ^ 2) / den θ w, div_nonneg ?_ (den_nonneg hw), point_spec hs⟩
      nlinarith [norm_nonneg w]
  · have hw : ‖w‖ ≤ 1 := by simpa using hw
    have hw' : ‖w'‖ ≤ 1 := by simpa using hw'
    by_cases hs : den θ w = 0 <;> by_cases hs' : den θ w' = 0
    · rw [((den_eq_zero_iff hw).1 hs).2, ((den_eq_zero_iff hw').1 hs').2]
    · rw [pagePoint_of_den_eq_zero hs, pagePoint_of_den_ne_zero hs'] at he
      exact (OnePoint.infty_ne_coe _ he).elim
    · rw [pagePoint_of_den_eq_zero hs', pagePoint_of_den_ne_zero hs] at he
      exact (OnePoint.coe_ne_infty _ he).elim
    · rw [pagePoint_of_den_ne_zero hs, pagePoint_of_den_ne_zero hs'] at he
      have he := OnePoint.coe_injective he
      have h₁ := point_spec hs
      rw [he, (point_spec hs').1, (point_spec hs').2] at h₁
      have ht : (1 - ‖w‖ ^ 2) / den θ w = (1 - ‖w'‖ ^ 2) / den θ w' := by
        linear_combination (-(θ : ℂ).re * h₁.1 - (θ : ℂ).im * h₁.2) / 2 -
          ((1 - ‖w‖ ^ 2) / den θ w - (1 - ‖w'‖ ^ 2) / den θ w') * h
      have hd {v : ℂ} (hv : den θ v ≠ 0) :
          2 / den θ v = 1 + (1 - (θ : ℂ).re) * ((1 - ‖v‖ ^ 2) / den θ v) := by
        field_simp
        unfold den
        ring
      have hd : den θ w = den θ w' := by
        have := hd hs
        rw [ht, ← hd hs'] at this
        field_simp at this
        exact this.symm
      have h₀ := congrArg (· 0) he
      have h₁ := congrArg (· 1) he
      simp [point, hd, hs'] at h₀ h₁
      exact Complex.ext h₀ h₁
  · induction x with
    | infty =>
      obtain rfl := infty_mem_page_iff.1 hx
      exact ⟨0, by simp, pagePoint_of_den_eq_zero (by simp [den])⟩
    | coe x =>
      obtain ⟨r, hr, h₁, h₂⟩ := coe_mem_page_iff.1 hx
      have ha : (θ : ℂ).re ≤ 1 := by nlinarith
      obtain ⟨m, hm⟩ : ∃ m, m = 1 + (1 - (θ : ℂ).re) * r / 2 := ⟨_, rfl⟩
      have hm' : 0 < m := by nlinarith [mul_nonneg (sub_nonneg.2 ha) hr]
      let w : ℂ := ⟨x 0 / m, x 1 / m⟩
      have hw : 1 - ‖w‖ ^ 2 = r / m := by
        rw [norm_sq]
        rw [norm_sq'] at h₁
        simp only [w]
        field_simp
        rw [hm]
        linear_combination h₁ + (2 * x 2 + r * (θ : ℂ).im) / 4 * h₂ + r ^ 2 / 4 * h
      have hd : den θ w = 2 / m := by
        unfold den
        rw [hw, show ‖w‖ ^ 2 = 1 - r / m by linarith]
        field_simp
        rw [hm]
        ring
      refine ⟨w, ?_, ?_⟩
      · have : 0 ≤ r / m := by positivity
        rw [mem_closedBall_zero_iff]
        nlinarith [norm_nonneg w]
      · rw [pagePoint_of_den_ne_zero (by rw [hd]; positivity), point, hd, hw]
        congr 1
        ext i
        fin_cases i <;> simp [w] <;> field_simp
        linarith

/-- The parametrisation of a page is continuous, also at the point at infinity. -/
theorem continuousOn_pagePoint (θ : Circle) : ContinuousOn (pagePoint θ) (closedBall 0 1) := by
  intro w hw
  have hw : ‖w‖ ≤ 1 := by simpa using hw
  have hden : Continuous (den θ) := by unfold den; fun_prop
  by_cases hs : den θ w = 0
  · obtain ⟨rfl, rfl⟩ := (den_eq_zero_iff hw).1 hs
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, pagePoint_of_den_eq_zero hs]
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK ↦ ?_
    obtain ⟨R, hR, hKR⟩ := hK.2.isBounded.exists_pos_norm_le
    filter_upwards [ball_mem_nhds (0 : ℂ) (inv_pos.2 hR)] with w hw
    have hw : ‖w‖ < R⁻¹ := by simpa using hw
    by_cases h : den (-1) w = 0
    · exact .inr (pagePoint_of_den_eq_zero h)
    · refine .inl ⟨_, fun h' ↦ ?_, (pagePoint_of_den_ne_zero h).symm⟩
      have h₁ := hKR _ h'
      have h₂ := (point_spec h).1
      have h₃ : den (-1) w = 2 * ‖w‖ ^ 2 := by simp [den]; ring
      have h₄ : 0 < ‖w‖ := (norm_nonneg w).lt_of_ne fun h₄ ↦ h (by rw [h₃, ← h₄]; simp)
      have h₅ : ‖point (-1) w‖ ^ 2 = (‖w‖⁻¹) ^ 2 := by
        rw [h₃] at h₂
        simp at h₂
        field_simp at h₂ ⊢
        linarith
      have h₆ : R < ‖w‖⁻¹ := (lt_inv_comm₀ h₄ hR).1 hw
      have h₇ := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h₅
      linarith
  · refine ContinuousAt.continuousWithinAt ?_
    have h : pagePoint θ =ᶠ[nhds w] fun w ↦ point θ w := by
      filter_upwards [hden.continuousAt.eventually_ne hs] with w hw
      exact pagePoint_of_den_ne_zero hw
    refine ContinuousAt.congr ?_ h.symm
    refine OnePoint.continuous_coe.continuousAt.comp ?_
    exact (hden.continuousAt.inv₀ hs).smul (by fun_prop)

/-- The page of angle `1` is the flat unit disc, parametrised by the identity. -/
theorem pagePoint_one (w : ℂ) : pagePoint 1 w = (!₂[w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3)) := by
  have hs : den 1 w = 2 := by simp [den]; norm_num
  rw [pagePoint_of_den_ne_zero (by rw [hs]; norm_num), point, hs]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The page of angle `i` is the upper half of the unit sphere, with the north pole as centre. -/
theorem pagePoint_exp_zero :
    pagePoint (Circle.exp (Real.pi / 2)) 0 = (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
  have hθ : (Circle.exp (Real.pi / 2) : ℂ) = I := by
    rw [Circle.coe_exp]
    push_cast
    exact exp_pi_div_two_mul_I
  have hs : den (Circle.exp (Real.pi / 2)) 0 = 1 := by simp [den, hθ]
  rw [pagePoint_of_den_ne_zero (by rw [hs]; norm_num), point, hs]
  simp [hθ]

/-- The page of angle `-1` is the outside of the unit disc, with the point at infinity as centre. -/
theorem pagePoint_neg_one_zero : pagePoint (-1) 0 = ∞ :=
  pagePoint_of_den_eq_zero (by simp [den])

/-- The parametrisations of all pages agree on the unit circle. -/
theorem pagePoint_of_norm_eq_one (hw : ‖w‖ = 1) :
    pagePoint θ w = (!₂[w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3)) := by
  have hs : den θ w = 2 := by simp [den, hw]; norm_num
  rw [pagePoint_of_den_ne_zero (by rw [hs]; norm_num), point, hs]
  congr 1
  ext i
  fin_cases i <;> simp [hw]

/-- A page other than the two flat ones is a spherical cap over the unit circle. -/
theorem coe_mem_page_iff_cap (hθ : (θ : ℂ).im ≠ 0) {x : EuclideanSpace ℝ (Fin 3)} :
    (x : OnePoint _) ∈ page θ ↔
      x ∈ sphere !₂[0, 0, -((θ : ℂ).re / (θ : ℂ).im)] |(θ : ℂ).im|⁻¹ ∧ 0 ≤ (θ : ℂ).im * x 2 := by
  have h := sq_add_sq θ
  have h' : x ∈ sphere !₂[0, 0, -((θ : ℂ).re / (θ : ℂ).im)] |(θ : ℂ).im|⁻¹ ↔
      1 - ‖x‖ ^ 2 = 2 * x 2 * ((θ : ℂ).re / (θ : ℂ).im) := by
    rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), inv_pow, sq_abs,
      norm_sq', norm_sq']
    simp
    field_simp
    exact ⟨fun e ↦ mul_left_cancel₀ hθ (by linear_combination h - e),
      fun e ↦ by linear_combination h - (θ : ℂ).im * e⟩
  rw [h', coe_mem_page_iff]
  constructor
  · rintro ⟨r, hr, h₁, h₂⟩
    refine ⟨by rw [h₁, h₂]; field_simp, ?_⟩
    rw [show (θ : ℂ).im * x 2 = r * (θ : ℂ).im ^ 2 / 2 by linear_combination (θ : ℂ).im / 2 * h₂]
    positivity
  · rintro ⟨h₁, h₂⟩
    refine ⟨2 * ((θ : ℂ).im * x 2) / (θ : ℂ).im ^ 2, by positivity, ?_, by field_simp⟩
    rw [h₁]
    field_simp

private theorem eq_mul_iff {z : ℂ} {θ : Circle} :
    z = 0 ∨ (‖z‖⁻¹ : ℝ) • z = θ ↔ ∃ r : ℝ, 0 ≤ r ∧ z = r * θ := by
  constructor
  · rintro (rfl | h)
    · exact ⟨0, le_rfl, by simp⟩
    · refine ⟨‖z‖, norm_nonneg z, ?_⟩
      rw [← h]
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · rw [← real_smul, smul_inv_smul₀ (norm_ne_zero_iff.2 hz)]
  · rintro ⟨r, hr, rfl⟩
    rcases hr.eq_or_lt with rfl | hr
    · simp
    · right
      rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg hr.le, ← real_smul,
        inv_smul_smul₀ hr.ne']

/-- **Stereographic projection** of the three-sphere onto `ℝ³ ∪ {∞}` from the point
`(0, 0, -1, 0)`. -/
noncomputable def stereographic (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    OnePoint (EuclideanSpace ℝ (Fin 3)) :=
  if x.1 2 = -1 then ∞ else ↑((1 + x.1 2)⁻¹ • !₂[x.1 0, x.1 1, x.1 3])

/-- Stereographic projection carries the pages of an open book of the three-sphere, in the sense of
the library, to the pages of the standard open book. -/
theorem exists_openBook : ∃ B : Manifold3.OpenBook (Manifold.sphereOrientation 3),
    ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (θ : Circle),
      stereographic x ∈ page θ ↔ x ∈ B.binding.carrier ∨ B.proj x = θ := by
  let g := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4))
  have hg : 0 < LinearMap.det (g.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) := by
    simp [g]
  refine ⟨⟨1, one_pos, _, _, Manifold3.SphereBook.isOpenBook_disc g hg⟩, fun x θ ↦ ?_⟩
  have hP : Manifold3.SphereBook.discFun g x.1 = ⟨x.1 2, x.1 3⟩ := by
    apply Complex.ext <;> simp [Manifold3.SphereBook.discFun, g] <;> rfl
  have hx : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq x.1
    rw [mem_sphere_zero_iff_norm.1 x.2] at this
    simpa [Fin.sum_univ_four] using this.symm
  have h : x ∈ (Knot.SphereTube.greatCircle.mapDiffeo (Manifold3.SphereBook.move g)).carrier ↔
      Manifold3.SphereBook.discFun g x.1 = 0 := by
    rw [Knot.Link.carrier_mapDiffeo]
    show x ∈ _ ↔ Knot.OpenBook.z₂ (((Manifold3.SphereBook.move g).symm x : _) : _) = 0
    rw [← Manifold3.SphereBook.mem_greatCircle_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [Diffeomorph.symm_apply_apply]
    · exact fun hx => ⟨_, hx, Diffeomorph.apply_symm_apply _ _⟩
  refine Iff.trans ?_ ((or_congr_left h).trans eq_mul_iff).symm
  rw [hP]
  by_cases h2 : x.1 2 = -1
  · have h3 : x.1 3 = 0 := by
      rw [h2] at hx
      nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 3)]
    rw [stereographic, if_pos h2, h2, h3]
    simp [page, Complex.ext_iff]
  · have h0 : 0 ≤ 1 + x.1 2 := by
      nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 3)]
    replace h0 : 0 < 1 + x.1 2 := h0.lt_of_ne fun h ↦ h2 (by linarith)
    have h₁ : 1 - ‖(1 + x.1 2)⁻¹ • !₂[x.1 0, x.1 1, x.1 3]‖ ^ 2 = 2 / (1 + x.1 2) * x.1 2 := by
      rw [norm_smul, mul_pow, norm_sq']
      simp
      field_simp
      linear_combination -hx
    have h₂ : 2 * ((1 + x.1 2)⁻¹ • !₂[x.1 0, x.1 1, x.1 3]) 2 = 2 / (1 + x.1 2) * x.1 3 := by
      simp
      field_simp
    rw [stereographic, if_neg h2, coe_mem_page_iff, h₁, h₂]
    constructor
    · rintro ⟨r, hr, h₁, h₂⟩
      refine ⟨(1 + x.1 2) * r / 2, by positivity, Complex.ext ?_ ?_⟩
      · field_simp at h₁
        simp
        linarith
      · field_simp at h₂
        simp
        linarith
    · rintro ⟨r, hr, h⟩
      have h₁ : x.1 2 = r * (θ : ℂ).re := by simpa using congrArg re h
      have h₂ : x.1 3 = r * (θ : ℂ).im := by simpa using congrArg im h
      refine ⟨2 / (1 + x.1 2) * r, by positivity, ?_, ?_⟩
      · rw [mul_assoc, ← h₁]
      · rw [mul_assoc, ← h₂]

end Published2.StandardOpenBook.Sanity
