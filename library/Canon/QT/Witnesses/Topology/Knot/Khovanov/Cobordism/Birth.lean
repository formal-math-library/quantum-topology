import Canon.Topology.Knot.Khovanov.Cobordism.Movie
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

open Real Set CategoryTheory Limits
open scoped TensorProduct

namespace QT.Witnesses.Topology.Knot.Khovanov.Cobordism.Birth

noncomputable section

/-- The time `t`, cut off from above at `1`. -/
noncomputable def cl (t : ℝ) : ℝ :=
  min t 1

/-- The square of the radius of the birth disc at rescaled time `t`. With `c = min t 1` it is
`c (3 - c)² / 4`: this starts as a paraboloid at `t = 0`, equals `1` once `t ≥ 1`, and is `C¹`. -/
noncomputable def G (t : ℝ) : ℝ :=
  cl t * (3 - cl t) ^ 2 / 4

/-- The function which `hasDerivAt_G` shows to be the derivative of `G`. -/
noncomputable def G' (t : ℝ) : ℝ :=
  3 * (3 - cl t) * (1 - cl t) / 4

lemma continuous_cl : Continuous cl := Continuous.min continuous_id continuous_const

lemma continuous_G : Continuous G := by
  change Continuous fun t : ℝ => cl t * (3 - cl t) ^ 2 / 4
  exact (continuous_cl.mul ((continuous_const.sub continuous_cl).pow 2)).div_const 4

lemma continuous_G' : Continuous G' := by
  change Continuous fun t : ℝ => 3 * (3 - cl t) * (1 - cl t) / 4
  exact ((continuous_const.mul (continuous_const.sub continuous_cl)).mul
    (continuous_const.sub continuous_cl)).div_const 4

lemma G_of_le {t : ℝ} (ht : t ≤ 1) :
    G t = t * (3 - t) ^ 2 / 4 := by
  have hcl : cl t = t := min_eq_left ht
  rw [G, hcl]

lemma G_of_ge {t : ℝ} (ht : 1 ≤ t) :
    G t = 1 := by
  have hcl : cl t = 1 := min_eq_right ht
  rw [G, hcl]; norm_num

lemma G'_of_ge {t : ℝ} (ht : 1 ≤ t) :
    G' t = 0 := by
  have hcl : cl t = 1 := min_eq_right ht
  rw [G', hcl]; norm_num

lemma G'_zero : G' 0 = 9 / 4 := by
  have hcl : cl 0 = 0 := min_eq_left zero_le_one
  rw [G', hcl]; norm_num

lemma hasDerivAt_poly (t : ℝ) :
    HasDerivAt (fun r : ℝ => r * (3 - r) ^ 2 / 4)
      (3 * (3 - t) * (1 - t) / 4) t := by
  have hsq := ((hasDerivAt_id' t).const_sub 3).fun_pow 2
  have hall := ((hasDerivAt_id' t).fun_mul hsq).div_const 4
  exact hall.congr_deriv (by push_cast; ring)

lemma hasDerivAt_G (t : ℝ) :
    HasDerivAt G (G' t) t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hval : 3 * (3 - t) * (1 - t) / 4 = G' t := by
      rw [G', show cl t = t from min_eq_left hlt.le]
    have hev : G =ᶠ[nhds t] fun r : ℝ => r * (3 - r) ^ 2 / 4 := by
      filter_upwards [Iio_mem_nhds hlt] with r hr using G_of_le (mem_Iio.1 hr).le
    exact ((hasDerivAt_poly t).congr_of_eventuallyEq hev).congr_deriv hval
  · have hpoly : HasDerivWithinAt G (3 * (3 - 1) * (1 - 1) / 4) (Iic 1) 1 :=
      (hasDerivAt_poly 1).hasDerivWithinAt.congr
        (fun r hr => G_of_le (mem_Iic.1 hr)) (G_of_le le_rfl)
    have hleft : HasDerivWithinAt G 0 (Iic 1) 1 := hpoly.congr_deriv (by norm_num)
    have hright : HasDerivWithinAt G 0 (Ici 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr
        (fun r hr => G_of_ge (mem_Ici.1 hr)) (G_of_ge le_rfl)
    have hboth := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hboth
    exact hboth.congr_deriv (G'_of_ge le_rfl).symm
  · have hev : G =ᶠ[nhds t] fun _ : ℝ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with r hr using G_of_ge (mem_Ioi.1 hr).le
    rw [G'_of_ge hgt.le]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

lemma G_le_one {t : ℝ} (ht : 0 ≤ t) :
    G t ≤ 1 := by
  rcases le_total t 1 with hle | hge
  · rw [G_of_le hle]
    nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.2 hle), sq_nonneg (1 - t), ht]
  · exact (G_of_ge hge).le

lemma eq_zero_of_G_eq_zero {t : ℝ} (hG : G t = 0) :
    t = 0 := by
  rcases le_total t 1 with hle | hge
  · rw [G_of_le hle] at hG
    have hpos : 0 < (3 - t) ^ 2 := pow_pos (by linarith) 2
    have hprod : t * (3 - t) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.1 hprod).resolve_right hpos.ne'
  · exact absurd (hG.symm.trans (G_of_ge hge)) zero_ne_one

lemma G_pos {t : ℝ} (ht : 0 < t) :
    0 < G t := by
  rcases le_total t 1 with hle | hge
  · rw [G_of_le hle]
    have hpos : 0 < (3 - t) ^ 2 := pow_pos (by linarith) 2
    exact div_pos (mul_pos ht hpos) (by norm_num)
  · rw [G_of_ge hge]
    exact one_pos

/-- Time rescaled about the birth at `t = 1/2`, whose slab has half-width `1/16`:
`u = (t - 1/2) / (1/16)`. -/
def uu (t : ℝ) : ℝ := 16 * t - 8

/-- The birth disc. It lies in `z = 0` over the times `1/2 ≤ s ≤ 1`, and its slice at time `s` is
the circle `x² + y² = G(u(s))`. It begins with a paraboloid cap at time `1/2` and is the cylinder
on the unit circle from `s = 9/16` onwards, the two pieces meeting in a `C¹` way. -/
def birthDisc :
    Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  {w | w.1.2 = 0 ∧ w.2 ∈ Icc (1 / 2) 1 ∧ w.1.1.1 ^ 2 + w.1.1.2 ^ 2 = G (uu w.2)}

lemma uu_nonneg {q : ((ℝ × ℝ) × ℝ) × ℝ}
    (hq : q ∈ birthDisc) : 0 ≤ uu q.2 := by
  have hstart : 1 / 2 ≤ q.2 := hq.2.1.1
  unfold uu
  linarith

/-- The velocity `(-y, x, 0, 0)` of the rotation about the axis `x = y = 0`. -/
def rotVec (q : ((ℝ × ℝ) × ℝ) × ℝ) :
    ((ℝ × ℝ) × ℝ) × ℝ :=
  (((-q.1.1.2, q.1.1.1), 0), 0)

/-- The coefficient `k = 16 G'(u)` in the linearised equation `2x dx + 2y dy = k ds` of the
disc. -/
noncomputable def kk (q : ((ℝ × ℝ) × ℝ) × ℝ) : ℝ :=
  16 * G' (uu q.2)

/-- The normalising factor `N = √(k² + 4 (x² + y²))`. -/
noncomputable def NN (q : ((ℝ × ℝ) × ℝ) × ℝ) : ℝ :=
  Real.sqrt (kk q ^ 2 + 4 * (q.1.1.1 ^ 2 + q.1.1.2 ^ 2))

lemma xy_eq_zero {q : ((ℝ × ℝ) × ℝ) × ℝ}
    (hr : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0) :
    q.1.1.1 = 0 ∧ q.1.1.2 = 0 := by
  have hx := sq_nonneg q.1.1.1
  have hy := sq_nonneg q.1.1.2
  exact ⟨(pow_eq_zero_iff two_ne_zero).1 (show q.1.1.1 ^ 2 = 0 by linarith),
    (pow_eq_zero_iff two_ne_zero).1 (show q.1.1.2 ^ 2 = 0 by linarith)⟩

lemma uu_eq_zero {q : ((ℝ × ℝ) × ℝ) × ℝ}
    (hq : q ∈ birthDisc) (hr : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0) :
    uu q.2 = 0 :=
  eq_zero_of_G_eq_zero (hq.2.2.symm.trans hr)

lemma kk_of_zero {q : ((ℝ × ℝ) × ℝ) × ℝ}
    (hq : q ∈ birthDisc) (hr : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0) :
    kk q = 36 :=
  calc kk q = 16 * G' 0 := by rw [kk, uu_eq_zero hq hr]
    _ = 36 := by rw [G'_zero]; norm_num

lemma NN_pos {q : ((ℝ × ℝ) × ℝ) × ℝ}
    (hq : q ∈ birthDisc) : 0 < NN q := by
  unfold NN
  refine Real.sqrt_pos.2 ?_
  rcases eq_or_ne (q.1.1.1 ^ 2 + q.1.1.2 ^ 2) 0 with hr | hr
  · rw [kk_of_zero hq hr, hr]
    norm_num
  · have hpos : 0 < q.1.1.1 ^ 2 + q.1.1.2 ^ 2 := lt_of_le_of_ne (by positivity) hr.symm
    linarith [sq_nonneg (kk q)]

lemma NN_sq (q : ((ℝ × ℝ) × ℝ) × ℝ) :
    NN q ^ 2 = kk q ^ 2 + 4 * (q.1.1.1 ^ 2 + q.1.1.2 ^ 2) := by
  unfold NN
  exact Real.sq_sqrt (by positivity)

/-- First vector of the oriented frame. Away from the birth point it is `rotVec`; at the birth
point it is `-∂x`. -/
noncomputable def frameU (q : ((ℝ × ℝ) × ℝ) × ℝ) :
    ((ℝ × ℝ) × ℝ) × ℝ :=
  if q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0 then
    (((-1, 0), 0), 0)
  else
    rotVec q

/-- Second vector of the oriented frame. Away from the birth point it is
`(xk, yk, 0, 2r²) / (r² N)`; at the birth point it is `∂y`. -/
noncomputable def frameV (q : ((ℝ × ℝ) × ℝ) × ℝ) :
    ((ℝ × ℝ) × ℝ) × ℝ :=
  if q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0 then
    (((0, 1), 0), 0)
  else
    (((q.1.1.1 * kk q /
          ((q.1.1.1 ^ 2 + q.1.1.2 ^ 2) * NN q),
        q.1.1.2 * kk q /
          ((q.1.1.1 ^ 2 + q.1.1.2 ^ 2) * NN q)),
      0), 2 / NN q)

/-- The matrix of `u ∧ v`, the coordinates being ordered `x, y, z, t`. -/
def wedge (u v : ((ℝ × ℝ) × ℝ) × ℝ) : Fin 4 → Fin 4 → ℝ := fun a b =>
  ![u.1.1.1, u.1.1.2, u.1.2, u.2] a * ![v.1.1.1, v.1.1.2, v.1.2, v.2] b -
    ![u.1.1.1, u.1.1.2, u.1.2, u.2] b * ![v.1.1.1, v.1.1.2, v.1.2, v.2] a

/-- The matrix of the orienting `2`-vector of the birth disc, as a function of the coefficient
`k`, the planar coordinates `a`, `b` and the inverse norm `n = 1 / N`. -/
def tauM (k a b n : ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  ![![0, -k * n, 0, -2 * b * n],
    ![k * n, 0, 0, 2 * a * n],
    ![0, 0, 0, 0],
    ![2 * b * n, -2 * a * n, 0, 0]]

/-- The orienting `2`-vector of the birth disc at the point `q`. -/
noncomputable def tau (q : ((ℝ × ℝ) × ℝ) × ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  tauM (kk q) q.1.1.1 q.1.1.2 (NN q)⁻¹

lemma tau_eq_wedge {q : ((ℝ × ℝ) × ℝ) × ℝ}
    (hq : q ∈ birthDisc) :
    tau q = wedge (frameU q) (frameV q) := by
  have hN := (NN_pos hq).ne'
  rcases Classical.em (q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0) with hr | hr
  · obtain ⟨hx, hy⟩ := xy_eq_zero hr
    have hN36 : NN q = 36 := by
      have hsq := NN_sq q
      rw [kk_of_zero hq hr, hr] at hsq
      have hfac : (NN q - 36) * (NN q + 36) = 0 := by linear_combination hsq
      have hpos := NN_pos hq
      rcases mul_eq_zero.1 hfac with hz | hz
      · linarith
      · linarith
    simp only [hx, hy, hN36, kk_of_zero hq hr, frameV, frameU, tau]
    funext a b
    fin_cases a <;> fin_cases b <;>
      simp [wedge, tauM]
  · simp only [if_neg hr, frameV, frameU, tau]
    funext a b
    fin_cases a <;> fin_cases b <;>
      simp [rotVec, wedge, tauM] <;>
      field_simp
    ring

lemma tau_sum {q : ((ℝ × ℝ) × ℝ) × ℝ}
    (hq : q ∈ birthDisc) :
    ∑ a, ∑ b, tau q a b ^ 2 = 2 := by
  have hN := (NN_pos hq).ne'
  have hunit : (kk q ^ 2 + 4 * (q.1.1.1 ^ 2 + q.1.1.2 ^ 2)) * (NN q)⁻¹ ^ 2 = 1 := by
    rw [← NN_sq q, ← mul_pow, mul_inv_cancel₀ hN, one_pow]
  simp [Fin.sum_univ_four, tauM, tau]
  linear_combination 2 * hunit

/-- If a curve runs in `M` with velocity `w`, then a tangent `r` of its parameter set gives the
element `r • w` of the tangent cone of `M`. -/
lemma deriv_smul_mem_tangentConeAt
    {g : ℝ → ((ℝ × ℝ) × ℝ) × ℝ}
    {w : ((ℝ × ℝ) × ℝ) × ℝ} {J : Set ℝ} {t r : ℝ}
    {M : Set (((ℝ × ℝ) × ℝ) × ℝ)}
    (hg : HasDerivWithinAt g w J t) (hM : MapsTo g J M)
    (hr : r ∈ tangentConeAt ℝ J t) :
    r • w ∈ tangentConeAt ℝ M (g t) := by
  have himg := hg.hasFDerivWithinAt.mapsTo_tangent_cone hr
  have hmono := tangentConeAt_mono hM.image_subset himg
  simpa only [ContinuousLinearMap.toSpanSingleton_apply] using hmono

/-- The derivative of a function that is constant on `M` kills the tangent cone of `M`. -/
lemma fderiv_eq_zero_of_const
    {f : (((ℝ × ℝ) × ℝ) × ℝ) → ℝ}
    {f' : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ}
    {M : Set (((ℝ × ℝ) × ℝ) × ℝ)}
    {q v : ((ℝ × ℝ) × ℝ) × ℝ}
    (hderiv : HasFDerivWithinAt f f' M q)
    (hconst : ∀ z ∈ M, f z = f q)
    (hv : v ∈ tangentConeAt ℝ M q) :
    f' v = 0 := by
  have himg : f '' M ⊆ {f q} := by
    rintro _ ⟨z, hz, rfl⟩
    exact hconst z hz
  have hacc : ¬AccPt (f q) (Filter.principal {f q}) := by
    rw [accPt_iff_nhds]; push Not
    exact ⟨univ, Filter.univ_mem, fun z hz => hz.2⟩
  have hcone := hderiv.mapsTo_tangent_cone hv
  have hpoint := tangentConeAt_mono himg hcone
  exact tangentConeAt_subset_zero hacc hpoint

/-- The velocity of a curve in `M` lies in the span of the tangent cone of `M`, as soon as the
parameter set of the curve has a nonzero tangent `y` at the time in question. -/
lemma mem_span_of_curve
    {g : ℝ → ((ℝ × ℝ) × ℝ) × ℝ}
    {w q : ((ℝ × ℝ) × ℝ) × ℝ} {s : Set ℝ}
    {x y : ℝ} {M : Set (((ℝ × ℝ) × ℝ) × ℝ)}
    (hg : HasDerivAt g w x) (hM : MapsTo g s M)
    (hcone : y ∈ tangentConeAt ℝ s x) (hne : y ≠ 0) (hq : g x = q) :
    w ∈ Submodule.span ℝ (tangentConeAt ℝ M q) := by
  subst hq
  have hspan : y • w ∈ Submodule.span ℝ (tangentConeAt ℝ M (g x)) :=
    Submodule.subset_span
      (deriv_smul_mem_tangentConeAt hg.hasDerivWithinAt hM hcone)
  rw [← inv_smul_smul₀ hne w]
  exact Submodule.smul_mem _ _ hspan

lemma mem_tangentConeAt_Icc_right {a b x : ℝ}
    (hmem : x ∈ Icc a b) :
    b - x ∈ tangentConeAt ℝ (Icc a b) x := by
  refine mem_tangentConeAt_of_segment_subset ?_
  rw [segment_eq_Icc hmem.2]
  exact Icc_subset_Icc hmem.1 le_rfl

lemma mem_tangentConeAt_Icc_left {a b x : ℝ}
    (hmem : x ∈ Icc a b) :
    a - x ∈ tangentConeAt ℝ (Icc a b) x := by
  refine mem_tangentConeAt_of_segment_subset ?_
  rw [segment_symm, segment_eq_Icc hmem.1]
  exact Icc_subset_Icc le_rfl hmem.2

/-- The radius of the birth disc in the parameter `r` with `u = r²`, namely
`ρ(r) = r (3 - r²) / 2`. -/
noncomputable def rho (r : ℝ) : ℝ :=
  r * (3 - r ^ 2) / 2

lemma hasDerivAt_rho (r : ℝ) :
    HasDerivAt rho (3 * (1 - r ^ 2) / 2) r := by
  have hsq := ((hasDerivAt_id' r).fun_pow 2).const_sub 3
  have hall := ((hasDerivAt_id' r).fun_mul hsq).div_const 2
  refine hall.congr_deriv ?_
  push_cast
  ring

lemma rho_sq_eq_G {r : ℝ} (hlo : 0 ≤ r) (hhi : r ≤ 1) :
    rho r ^ 2 = G (uu ((8 + r ^ 2) / 16)) := by
  have htime : uu ((8 + r ^ 2) / 16) = r ^ 2 := by unfold uu; ring
  have hle : r ^ 2 ≤ 1 := pow_le_one₀ hlo hhi
  rw [htime, G_of_le hle, rho]
  ring

/-- The curve on the birth disc that leaves the birth point in the planar direction `(m, n)`. -/
noncomputable def meridian (m n r : ℝ) :
    ((ℝ × ℝ) × ℝ) × ℝ :=
  (((m * rho r, n * rho r), 0),
    (8 + r ^ 2) / 16)

lemma hasDerivAt_meridian (m n r : ℝ) :
    HasDerivAt (meridian m n)
      (((m * (3 * (1 - r ^ 2) / 2),
        n * (3 * (1 - r ^ 2) / 2)), 0), 2 * r / 16) r := by
  have htime : HasDerivAt (fun z : ℝ => (8 + z ^ 2) / 16) (2 * r / 16) r := by
    have hsq := (((hasDerivAt_id' r).fun_pow 2).const_add 8).div_const 16
    refine hsq.congr_deriv ?_
    push_cast
    ring
  have hrad := hasDerivAt_rho r
  exact ((((hrad.const_mul m).prodMk (hrad.const_mul n)).prodMk
    (hasDerivAt_const _ _)).prodMk htime)

lemma meridian_mapsTo {a b : ℝ}
    (hunit : a ^ 2 + b ^ 2 = 1) :
    MapsTo (meridian a b) (Icc 0 1) birthDisc := by
  intro r hr
  have hlo : 0 ≤ r ^ 2 := sq_nonneg r
  have hhi : r ^ 2 ≤ 1 := pow_le_one₀ hr.1 hr.2
  refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
  · change 1 / 2 ≤ (8 + r ^ 2) / 16
    linarith
  · change (8 + r ^ 2) / 16 ≤ 1
    linarith
  · change (a * rho r) ^ 2 + (b * rho r) ^ 2 = G (uu ((8 + r ^ 2) / 16))
    have hrho := rho_sq_eq_G hr.1 hr.2
    linear_combination hrho + rho r ^ 2 * hunit

/-- The line in the time direction through `q`; over a point of the unit circle it runs in the
birth disc. -/
def vertical (q : ((ℝ × ℝ) × ℝ) × ℝ) (t : ℝ) :
    ((ℝ × ℝ) × ℝ) × ℝ :=
  (q.1, t)

lemma vertical_mapsTo {q : ((ℝ × ℝ) × ℝ) × ℝ}
    (hq : q ∈ birthDisc) (hlate : 1 ≤ uu q.2) :
    MapsTo (vertical q) (Icc (9 / 16) 1) birthDisc := by
  intro t ht
  have hlo : 9 / 16 ≤ t := ht.1
  have hut : 1 ≤ uu t := by
    rw [uu]
    linarith
  refine ⟨hq.1, ⟨?_, ht.2⟩, ?_⟩
  · change 1 / 2 ≤ t
    linarith
  · change q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = G (uu t)
    exact hq.2.2.trans ((G_of_ge hlate).trans (G_of_ge hut).symm)

/-- The orbit of `q` under rotation of the `x, y` plane, with `α` the angle. -/
noncomputable def rotation (q : ((ℝ × ℝ) × ℝ) × ℝ) (α : ℝ) :
    ((ℝ × ℝ) × ℝ) × ℝ :=
  (((q.1.1.1 * cos α - q.1.1.2 * sin α,
      q.1.1.1 * sin α + q.1.1.2 * cos α),
    q.1.2), q.2)

lemma rotVec_mem_span {q : ((ℝ × ℝ) × ℝ) × ℝ}
    (hq : q ∈ birthDisc) :
    rotVec q ∈ Submodule.span ℝ (tangentConeAt ℝ birthDisc q) := by
  have horbit : MapsTo (rotation q) univ birthDisc := by
    intro α _
    refine ⟨hq.1, hq.2.1, ?_⟩
    change (q.1.1.1 * cos α - q.1.1.2 * sin α) ^ 2 +
      (q.1.1.1 * sin α + q.1.1.2 * cos α) ^ 2 = G (uu q.2)
    have hG : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = G (uu q.2) := hq.2.2
    linear_combination (q.1.1.1 ^ 2 + q.1.1.2 ^ 2) * sin_sq_add_cos_sq α + hG
  have hx : HasDerivAt (fun α : ℝ => q.1.1.1 * cos α - q.1.1.2 * sin α)
      (-q.1.1.2) 0 := by
    have hdiff := ((hasDerivAt_cos 0).const_mul q.1.1.1).sub
      ((hasDerivAt_sin 0).const_mul q.1.1.2)
    refine hdiff.congr_deriv ?_
    simp
  have hy : HasDerivAt (fun α : ℝ => q.1.1.1 * sin α + q.1.1.2 * cos α)
      q.1.1.1 0 := by
    have hsum := ((hasDerivAt_sin 0).const_mul q.1.1.1).add
      ((hasDerivAt_cos 0).const_mul q.1.1.2)
    refine hsum.congr_deriv ?_
    simp
  have hrot : HasDerivAt (rotation q) (rotVec q) 0 :=
    ((hx.prodMk hy).prodMk (hasDerivAt_const (0 : ℝ) q.1.2)).prodMk
      (hasDerivAt_const (0 : ℝ) q.2)
  have hstart : rotation q 0 = q := by
    simp only [rotation, cos_zero, mul_one, sin_zero, mul_zero, sub_zero, zero_add, Prod.mk.eta]
  exact mem_span_of_curve hrot horbit (y := 1)
    (by simp only [tangentConeAt_univ, mem_univ]) one_ne_zero hstart

lemma tangent_constraints {q v : ((ℝ × ℝ) × ℝ) × ℝ}
    (hq : q ∈ birthDisc)
    (hv : v ∈ tangentConeAt ℝ birthDisc q) :
    v.1.2 = 0 ∧
      q.1.1.1 * v.1.1.1 + q.1.1.2 * v.1.1.2 = kk q / 2 * v.2 := by
  -- the coordinates `x, y, z, t` as continuous linear functionals
  let fX : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp <|
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp <|
        ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ
  let fY : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp <|
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp <|
        ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ
  let fZ : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp <|
      ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ
  let fT : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ℝ) ℝ
  constructor
  · -- the disc lies in the hyperplane `z = 0`
    have hZ : HasFDerivWithinAt fZ fZ birthDisc q :=
      fZ.hasFDerivAt.hasFDerivWithinAt
    have hconst : ∀ z ∈ birthDisc, fZ z = fZ q := by
      intro z hz
      change z.1.2 = q.1.2
      exact hz.1.trans hq.1.symm
    have hZv : fZ v = 0 := fderiv_eq_zero_of_const hZ hconst hv
    exact hZv
  · -- the disc lies in the zero set of `x² + y² - G`
    have hX := fX.hasFDerivAt (x := q)
    have hY := fY.hasFDerivAt (x := q)
    have hT : HasFDerivAt (fun z => uu (fT z)) ((16 : ℝ) • fT) q := by
      have hmul := (fT.hasFDerivAt (x := q)).const_mul (16 : ℝ)
      exact hmul.sub_const 8
    have hG := (hasDerivAt_G (uu (fT q))).comp_hasFDerivAt q hT
    have hall := ((hX.mul hX).add (hY.mul hY)).sub hG
    have hlin := fderiv_eq_zero_of_const hall.hasFDerivWithinAt (fun z hz => by
      change
        z.1.1.1 * z.1.1.1 + z.1.1.2 * z.1.1.2 - G (uu z.2)
          = q.1.1.1 * q.1.1.1 + q.1.1.2 * q.1.1.2 - G (uu q.2)
      linear_combination hz.2.2 - hq.2.2) hv
    simp [fX, fY, fT] at hlin
    unfold kk
    linarith

lemma span_frame {q : ((ℝ × ℝ) × ℝ) × ℝ}
    (hq : q ∈ birthDisc) :
    Submodule.span ℝ {frameU q, frameV q} =
      Submodule.span ℝ (tangentConeAt ℝ birthDisc q) := by
  have hNpos := NN_pos hq
  have hNne : NN q ≠ 0 := hNpos.ne'
  have hunn := uu_nonneg hq
  apply le_antisymm
  · rw [Submodule.span_le]
    rcases Classical.em (q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0) with hr | hr
    · -- the meridians leave the birth point in all horizontal directions
      obtain ⟨hx, hy⟩ := xy_eq_zero hr
      have htime : q.2 = 1 / 2 := by
        have hu := uu_eq_zero hq hr
        rw [uu] at hu
        linarith
      have hrho : rho 0 = 0 := by simp [rho]
      have hbase (a b : ℝ) : meridian a b 0 = q := by
        ext
        · change a * rho 0 = q.1.1.1
          rw [hrho, mul_zero, hx]
        · change b * rho 0 = q.1.1.2
          rw [hrho, mul_zero, hy]
        · exact hq.1.symm
        · change (8 + (0 : ℝ) ^ 2) / 16 = q.2
          rw [htime]
          norm_num
      have hflat (a b : ℝ) (hunit : a ^ 2 + b ^ 2 = 1) :
          (((a, b), (0 : ℝ)), (0 : ℝ)) ∈
            Submodule.span ℝ (tangentConeAt ℝ birthDisc q) := by
        have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hvel := mem_span_of_curve (hasDerivAt_meridian a b 0)
          (meridian_mapsTo hunit) (mem_tangentConeAt_Icc_right hzero)
          (by norm_num) (hbase a b)
        have hscaled := Submodule.smul_mem _ (2 / 3 : ℝ) hvel
        convert hscaled using 1
        ext <;>
          simp only [smul_eq_mul, Prod.smul_mk] <;>
          ring
      rintro _ (rfl | rfl)
      · rw [SetLike.mem_coe, frameU, if_pos hr]
        exact hflat (-1) 0 (by norm_num)
      · rw [SetLike.mem_coe, frameV, if_pos hr]
        exact hflat 0 1 (by norm_num)
    · rintro _ (rfl | rfl)
      · rw [SetLike.mem_coe, frameU, if_neg hr]
        exact rotVec_mem_span hq
      · rw [SetLike.mem_coe, frameV, if_neg hr]
        rcases le_total (uu q.2) 1 with hcap | hcyl
        · -- before the cylinder starts, `q` lies on a meridian
          have hupos : 0 < uu q.2 := by
            refine lt_of_le_of_ne hunn fun hzero => hr ?_
            rw [hq.2.2, ← hzero]
            simp [G, cl]
          obtain ⟨s, hspos, hssq⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = uu q.2 :=
            ⟨Real.sqrt (uu q.2), Real.sqrt_pos.2 hupos, Real.sq_sqrt hunn⟩
          have hsle : s ≤ 1 := by nlinarith [hssq, hcap, hspos]
          have hsne : s ≠ 0 := hspos.ne'
          have hrpos : 0 < rho s := by
            have hthree : 0 < 3 - s ^ 2 := by linarith
            rw [rho]
            exact div_pos (mul_pos hspos hthree) two_pos
          have hrne : rho s ≠ 0 := hrpos.ne'
          have hheight : (8 + s ^ 2) / 16 = q.2 := by
            rw [hssq, uu]
            ring
          have hrad : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = rho s ^ 2 := by
            rw [rho_sq_eq_G hspos.le hsle, hheight]
            exact hq.2.2
          have hcoef : kk q = 24 * rho s * (1 - s ^ 2) / s := by
            have hcl : cl (uu q.2) = s ^ 2 := (min_eq_left hcap).trans hssq.symm
            rw [eq_div_iff hsne, kk, G', hcl, rho]
            ring
          have hunit : (q.1.1.1 / rho s) ^ 2 + (q.1.1.2 / rho s) ^ 2 = 1 := by
            rw [div_pow, div_pow, ← add_div, hrad]
            exact div_self (pow_ne_zero 2 hrne)
          have hback (c : ℝ) : c / rho s * rho s = c := by field_simp
          have hpoint : meridian (q.1.1.1 / rho s) (q.1.1.2 / rho s) s = q := by
            ext
            · exact hback q.1.1.1
            · exact hback q.1.1.2
            · exact hq.1.symm
            · exact hheight
          have hsmem : s ∈ Icc (0 : ℝ) 1 := ⟨hspos.le, hsle⟩
          have hvel := mem_span_of_curve (hasDerivAt_meridian _ _ s)
            (meridian_mapsTo hunit) (mem_tangentConeAt_Icc_left hsmem)
            (sub_ne_zero.2 hspos.ne) hpoint
          have hscaled := Submodule.smul_mem _ (16 / (s * NN q)) hvel
          convert hscaled using 1
          ext <;> simp only [smul_eq_mul, Prod.smul_mk]
          · rw [hcoef, hrad]
            field_simp <;> ring
          · rw [hcoef, hrad]
            field_simp <;> ring
          · simp
          · field_simp
        · -- over the unit circle, the frame vector points in the time direction
          have hcoef : kk q = 0 := by
            rw [kk, G'_of_ge hcyl, mul_zero]
          have hrad : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 1 :=
            hq.2.2.trans (G_of_ge hcyl)
          have hnorm : NN q = 2 := by
            have hsq := NN_sq q
            rw [hcoef, hrad] at hsq
            have hfac : (NN q - 2) * (NN q + 2) = 0 := by linear_combination hsq
            exact sub_eq_zero.1
              ((mul_eq_zero.1 hfac).resolve_right (add_pos hNpos two_pos).ne')
          have hmem : q.2 ∈ Icc (9 / 16 : ℝ) 1 := by
            refine ⟨?_, hq.2.1.2⟩
            rw [uu] at hcyl
            linarith
          have hline :
              HasDerivAt (vertical q) ((0 : (ℝ × ℝ) × ℝ), (1 : ℝ)) q.2 :=
            (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
          obtain ⟨d, hd, hdne⟩ :
              ∃ d : ℝ, d ∈ tangentConeAt ℝ (Icc (9 / 16 : ℝ) 1) q.2 ∧ d ≠ 0 := by
            rcases lt_or_eq_of_le hmem.2 with hlt | hend
            · exact ⟨_, mem_tangentConeAt_Icc_right hmem, sub_ne_zero.2 hlt.ne'⟩
            · exact ⟨_, mem_tangentConeAt_Icc_left hmem, by rw [hend]; norm_num⟩
          have hvel : ((0 : (ℝ × ℝ) × ℝ), (1 : ℝ)) ∈
              Submodule.span ℝ (tangentConeAt ℝ birthDisc q) :=
            mem_span_of_curve hline (vertical_mapsTo hq hcyl) hd hdne rfl
          convert hvel using 1
          rw [hcoef, hnorm]
          ext <;> simp
  · -- a tangent vector is recovered from the two linear constraints
    rw [Submodule.span_le]
    intro v hv
    obtain ⟨hflat, hrel⟩ := tangent_constraints hq hv
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
    rcases Classical.em (q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 0) with hr | hr
    · obtain ⟨hx, hy⟩ := xy_eq_zero hr
      rw [kk_of_zero hq hr, hx, hy] at hrel
      refine ⟨-v.1.1.1, v.1.1.2, ?_⟩
      simp only [if_pos hr, frameV, frameU]
      ext <;> simp [hflat] <;> linarith
    · have hrpos : 0 < q.1.1.1 ^ 2 + q.1.1.2 ^ 2 :=
        (add_nonneg (sq_nonneg q.1.1.1) (sq_nonneg q.1.1.2)).lt_of_ne' hr
      refine
        ⟨(q.1.1.1 * v.1.1.2 - q.1.1.2 * v.1.1.1) / (q.1.1.1 ^ 2 + q.1.1.2 ^ 2),
          v.2 * NN q / 2, ?_⟩
      simp only [if_neg hr, frameV, frameU, rotVec]
      ext <;>
        simp only [hflat, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
      · field_simp
        linear_combination (-2 * q.1.1.1) * hrel
      · field_simp
        linear_combination (-2 * q.1.1.2) * hrel
      · field_simp
        ring

open _root_.Khovanov

/-- The plane diagram without components. -/
def emptyDiagram :
    PlaneDiagram where
  n := 0
  toFun i := i.elim0
  smooth i := i.elim0
  periodic i := i.elim0
  eq i := i.elim0
  deriv_ne_zero i := i.elim0
  no_triple i := i.elim0
  transverse i := i.elim0
  finite := Set.finite_empty.subset fun _ ⟨i, _⟩ => i.elim0

lemma emptyDiagram_crossings :
    emptyDiagram.crossings = ∅ :=
  Set.subset_empty_iff.1 fun _ ⟨i, _⟩ => i.elim0

lemma emptyDiagram_image : emptyDiagram.image = ∅ := by
  refine Set.subset_empty_iff.1 fun q hq => ?_
  obtain ⟨_, ⟨j, rfl⟩, -⟩ := hq
  exact j.elim0

lemma emptyDiagram_link : emptyDiagram.link = ∅ := by
  refine Set.subset_empty_iff.1 fun q hq => ?_
  obtain ⟨_, ⟨j, rfl⟩, -⟩ := hq
  exact j.elim0

lemma emptyDiagram_crossingFinset :
    emptyDiagram.crossingFinset = ∅ :=
  Set.Finite.toFinset_eq_empty.mpr emptyDiagram_crossings

instance :
    IsEmpty emptyDiagram.crossingFinset where
  false := by
    rintro ⟨c, hc⟩
    rw [emptyDiagram_crossingFinset] at hc
    exact Finset.notMem_empty c hc

lemma emptyDiagram_numNeg :
    emptyDiagram.numNeg = 0 := by
  simp [emptyDiagram_crossingFinset, PlaneDiagram.numNeg]

lemma hasDerivAt_angle (t : ℝ) : HasDerivAt (fun t => 2 * π * t) (2 * π) t :=
  ((hasDerivAt_id' t).const_mul (2 * π)).congr_deriv (mul_one _)

lemma angle_add_one (t : ℝ) : 2 * π * (t + 1) = 2 * π * t + 2 * π := by
  rw [mul_add, mul_one]

lemma exists_int_of_sin_cos {a b : ℝ}
    (hsin : sin (2 * π * a) = sin (2 * π * b))
    (hcos : cos (2 * π * a) = cos (2 * π * b)) :
    ∃ m : ℤ, b = a + m := by
  have hexp : Circle.exp (2 * π * a) = Circle.exp (2 * π * b) := by
    ext : 1
    refine Complex.ext ?_ ?_ <;>
      simp only [hsin, hcos, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 hexp
  refine ⟨-j, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  push_cast
  linear_combination (-1 : ℝ) * hj

/-- The standard parametrisation `t ↦ ((cos 2πt, sin 2πt), 0)` of the round unknot. -/
noncomputable def roundFun (s : ℝ) :
    (ℝ × ℝ) × ℝ :=
  ((cos (2 * π * s), sin (2 * π * s)), 0)

lemma hasDerivAt_roundFun (s : ℝ) :
    HasDerivAt roundFun
      ((-sin (2 * π * s) * (2 * π), cos (2 * π * s) * (2 * π)), 0) s := by
  have hang := hasDerivAt_angle s
  exact HasDerivAt.prodMk (hang.cos.prodMk hang.sin) (hasDerivAt_const _ _)

lemma round_velocity (s : ℝ) :
    deriv (fun r => (roundFun r).1) s =
      (-sin (2 * π * s) * (2 * π), cos (2 * π * s) * (2 * π)) := by
  have hang := hasDerivAt_angle s
  exact (hang.cos.prodMk hang.sin).deriv

lemma round_proj_eq {a b : ℝ}
    (hab : (roundFun a).1 = (roundFun b).1) :
    roundFun a = roundFun b :=
  Prod.ext_iff.2 ⟨hab, rfl⟩

/-- The diagram of the round unknot: a single component without crossings. -/
noncomputable def roundUnknot :
    PlaneDiagram where
  n := 1
  toFun _ := roundFun
  smooth _ := by
    unfold roundFun
    fun_prop
  periodic _ a := by
    simp only [angle_add_one, roundFun, sin_add_two_pi, cos_add_two_pi]
  eq _ _ a b hab :=
    ⟨Subsingleton.elim _ _,
      exists_int_of_sin_cos (congrArg (·.1.2) hab) (congrArg (·.1.1) hab)⟩
  deriv_ne_zero _ a := by
    change deriv (fun r => (roundFun r).1) a ≠ 0
    rw [round_velocity]
    intro hzero
    have hx := congrArg Prod.fst hzero
    have hy := congrArg Prod.snd hzero
    simp only [Prod.fst_zero, Prod.snd_zero] at hx hy
    have hcos : cos (2 * π * a) = 0 :=
      (mul_eq_zero.1 hy).resolve_right Real.two_pi_pos.ne'
    have hsin : sin (2 * π * a) = 0 :=
      neg_eq_zero.1 ((mul_eq_zero.1 hx).resolve_right Real.two_pi_pos.ne')
    exact absurd (sin_sq_add_cos_sq (2 * π * a)) (by rw [hsin, hcos]; norm_num)
  no_triple _ _ _ _ _ _ hab _ := Or.inl (round_proj_eq hab)
  transverse _ _ _ _ hab hne := absurd (round_proj_eq hab) hne
  finite := Set.finite_empty.subset fun _ ⟨_, _, a, b, ha, hb, hne⟩ =>
    hne (round_proj_eq (ha.trans hb.symm))

lemma roundUnknot_crossings :
    roundUnknot.crossings = ∅ :=
  Set.subset_empty_iff.1 fun _ ⟨_, _, _, _, ha, hb, hne⟩ =>
    (hne (round_proj_eq (ha.trans hb.symm))).elim

lemma roundUnknot_crossingFinset :
    roundUnknot.crossingFinset = ∅ :=
  Set.Finite.toFinset_eq_empty.mpr roundUnknot_crossings

instance :
    IsEmpty roundUnknot.crossingFinset where
  false := by
    rintro ⟨c, hc⟩
    rw [roundUnknot_crossingFinset] at hc
    exact Finset.notMem_empty c hc

lemma roundUnknot_numNeg :
    roundUnknot.numNeg = 0 := by
  simp [roundUnknot_crossingFinset, PlaneDiagram.numNeg]

/-- The circle `x² + y² = 1`, `z = 0` in `ℝ³`. -/
def unitCircle : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1.1 ^ 2 + p.1.2 ^ 2 = 1 ∧ p.2 = 0}

lemma roundFun_mem (t : ℝ) : roundFun t ∈ unitCircle := by
  refine ⟨?_, rfl⟩
  simp only [roundFun]
  linarith [sin_sq_add_cos_sq (2 * π * t)]

lemma exists_roundFun {x : (ℝ × ℝ) × ℝ}
    (hp : x ∈ unitCircle) :
    ∃ s, roundFun s = x := by
  obtain ⟨hsq, hzero⟩ := hp
  set c : ℂ := ⟨x.1.1, x.1.2⟩
  have hnorm : ‖c‖ = 1 := by
    have hone : x.1.1 * x.1.1 + x.1.2 * x.1.2 = 1 := by linear_combination hsq
    rw [Complex.norm_def]
    simp only [Complex.normSq_apply, c]
    rw [hone, Real.sqrt_one]
  have hc : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm]; exact one_ne_zero)
  have harg : 2 * π * (Complex.arg c / (2 * π)) = Complex.arg c := by field_simp
  refine ⟨c.arg / (2 * π), ?_⟩
  simp only [roundFun, harg, Complex.cos_arg hc, Complex.sin_arg, hnorm, div_one]
  ext <;> simp only [c, hzero]

lemma roundUnknot_link :
    roundUnknot.link = unitCircle := by
  refine Set.Subset.antisymm (fun p hp => ?_) (fun p hp => ?_)
  · obtain ⟨_, ⟨_, rfl⟩, s, rfl⟩ := hp
    exact roundFun_mem s
  · obtain ⟨s, rfl⟩ := exists_roundFun hp
    exact mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, s, rfl⟩

lemma roundUnknot_image : roundUnknot.image = range fun t => (roundFun t).1 := by
  show (⋃ _ : Fin 1, range fun t => (roundFun t).1) = _
  exact iUnion_const _

lemma roundUnknot_image_sq {p : ℝ × ℝ}
    (hp : p ∈ roundUnknot.image) :
    p.1 ^ 2 + p.2 ^ 2 = 1 := by
  rw [roundUnknot_image] at hp
  rcases hp with ⟨s, rfl⟩
  exact (roundFun_mem s).1

lemma isConnected_roundUnknot_image :
    _root_.IsConnected roundUnknot.image := by
  have hcont : Continuous fun t => (roundFun t).1 := by unfold roundFun; fun_prop
  rw [roundUnknot_image]
  exact isConnected_range hcont

lemma one_mem_roundUnknot_image :
    ((1 : ℝ), (0 : ℝ)) ∈ roundUnknot.image := by
  rw [roundUnknot_image]
  refine ⟨0, ?_⟩
  simp [roundFun]

/-- The disc in which the birth takes place: the closed plane disc of radius `2` about the
origin. -/
def bigDisc : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ 4}

lemma mem_interior_bigDisc {q : ℝ × ℝ} (h : q.1 ^ 2 + q.2 ^ 2 < 4) : q ∈ interior bigDisc := by
  have hopen : IsOpen {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < 4} :=
    isOpen_lt (by fun_prop) continuous_const
  have hsub : {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < 4} ⊆ bigDisc := fun x hx =>
    show x.1 ^ 2 + x.2 ^ 2 ≤ 4 from le_of_lt hx
  exact interior_maximal hsub hopen h

lemma isClosedDisc_bigDisc :
    CurveDiagram.IsClosedDisc (ℝ × ℝ) bigDisc := by
  let e : ℂ ≃ₜ ℝ × ℝ :=
    (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).trans Complex.equivRealProdCLM.toHomeomorph
  have hnorm : ∀ w : ℂ, (e w).1 ^ 2 + (e w).2 ^ 2 = 4 * ‖w‖ ^ 2 := by
    intro w
    simp [e, Complex.normSq_apply, Complex.sq_norm]
    ring
  refine ⟨fun w => e w, ?_, Set.ext fun p => ⟨?_, fun hp => ?_⟩⟩
  · exact e.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  · rintro ⟨⟨w, hw⟩, rfl⟩
    have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    change (e w).1 ^ 2 + (e w).2 ^ 2 ≤ 4
    rw [hnorm]
    nlinarith [mul_nonneg (norm_nonneg w) (sub_nonneg.2 hw1)]
  · obtain ⟨w, rfl⟩ := e.surjective p
    have hle : (e w).1 ^ 2 + (e w).2 ^ 2 ≤ 4 := hp
    rw [hnorm] at hle
    refine ⟨⟨w, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
    nlinarith [norm_nonneg w]

/-- Passing from the empty diagram to the round unknot is a Morse move of index `0` supported in
`bigDisc`. -/
lemma birth_move :
    PlaneDiagram.IsMorseMove 0 bigDisc emptyDiagram roundUnknot := by
  have hin : roundUnknot.image ⊆ interior bigDisc := fun q hq =>
    mem_interior_bigDisc (by rw [roundUnknot_image_sq hq]; norm_num)
  have hbefore : emptyDiagram.image ∩ bigDisc = ∅ := by
    rw [emptyDiagram_image, empty_inter]
  have hfront : roundUnknot.image ∩ frontier bigDisc = ∅ :=
    eq_empty_iff_forall_notMem.2 fun q hq => hq.2.2 (hin hq.1)
  have hconn : _root_.IsConnected (roundUnknot.image ∩ bigDisc) := by
    have hmeet : roundUnknot.image ∩ bigDisc = roundUnknot.image :=
      inter_eq_left.2 (hin.trans interior_subset)
    simpa only [hmeet] using isConnected_roundUnknot_image
  have hindex : emptyDiagram.image ∩ bigDisc = ∅ ∧
      roundUnknot.image ∩ frontier bigDisc = ∅ ∧
        _root_.IsConnected (roundUnknot.image ∩ bigDisc) :=
    ⟨hbefore, hfront, hconn⟩
  refine ⟨isClosedDisc_bigDisc, ?_, ?_, ?_, hindex⟩
  · rw [emptyDiagram_crossings, empty_inter]
  · rw [roundUnknot_crossings, empty_inter]
  · rw [roundUnknot_link, emptyDiagram_link]
    refine Set.ext fun x =>
      ⟨fun hx => absurd hx.1 (Set.notMem_empty x), fun hx => ?_⟩
    have hcirc : x.1.1 ^ 2 + x.1.2 ^ 2 = 1 := hx.1.1
    exact (hx.2 (mem_interior_bigDisc (by linarith))).elim

lemma continuous_uu : Continuous uu := by
  unfold uu
  fun_prop

lemma isClosed_birthDisc :
    IsClosed birthDisc := by
  have hplane : IsClosed {p : ((ℝ × ℝ) × ℝ) × ℝ | p.1.2 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have htime : IsClosed ((Prod.snd : ((ℝ × ℝ) × ℝ) × ℝ → ℝ) ⁻¹' Icc (1 / 2) 1) :=
    isClosed_Icc.preimage continuous_snd
  have hradius : IsClosed {p : ((ℝ × ℝ) × ℝ) × ℝ | p.1.1.1 ^ 2 + p.1.1.2 ^ 2 = G (uu p.2)} :=
    isClosed_eq (by fun_prop) (continuous_G.comp (continuous_uu.comp continuous_snd))
  have hsplit : birthDisc = {p : ((ℝ × ℝ) × ℝ) × ℝ | p.1.2 = 0} ∩
      ((Prod.snd : ((ℝ × ℝ) × ℝ) × ℝ → ℝ) ⁻¹' Icc (1 / 2) 1 ∩
        {p : ((ℝ × ℝ) × ℝ) × ℝ | p.1.1.1 ^ 2 + p.1.1.2 ^ 2 = G (uu p.2)}) := by
    ext p
    simp only [birthDisc, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  rw [hsplit]
  exact hplane.inter (htime.inter hradius)

lemma isClosed_levelSet (r : ℝ) : IsClosed (levelSet birthDisc r) := by
  have hslice : Continuous fun x : (ℝ × ℝ) × ℝ => (x, r) := by fun_prop
  exact isClosed_birthDisc.preimage hslice

lemma levelSet_of_lt {r : ℝ} (hr : r < 1 / 2) : levelSet birthDisc r = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  have hge : (1 / 2 : ℝ) ≤ r := hx.2.1.1
  linarith

lemma levelSet_of_ge {r : ℝ}
    (hlow : 9 / 16 ≤ r) (hup : r ≤ 1) :
    levelSet birthDisc r = unitCircle := by
  have hG : G (uu r) = 1 := by
    refine G_of_ge ?_
    unfold uu
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ r := by linarith
  refine Set.ext fun x => ⟨fun hx => ⟨?_, hx.1⟩, fun hx => ⟨hx.2, ⟨hhalf, hup⟩, ?_⟩⟩
  · have hsq : x.1.1 ^ 2 + x.1.2 ^ 2 = G (uu r) := hx.2.2
    exact hsq.trans hG
  · have hsq : x.1.1 ^ 2 + x.1.2 ^ 2 = 1 := hx.1
    exact hsq.trans hG.symm

lemma levelSet_sq_le {r : ℝ} {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ levelSet birthDisc r) :
    p.1.1 ^ 2 + p.1.2 ^ 2 ≤ 1 := by
  have hG : G (uu r) ≤ 1 := G_le_one (uu_nonneg hp)
  have hsq : p.1.1 ^ 2 + p.1.2 ^ 2 = G (uu r) := hp.2.2
  exact hsq.trans_le hG

/-- The factor `λ(s) = (3 - min(u(s), 1)) / 2` by which the isotopy of the trace dilates space at
time `s`; it is at least `1`. -/
noncomputable def lam (r : ℝ) : ℝ :=
  (3 - cl (uu r)) / 2

lemma one_le_lam (r : ℝ) :
    1 ≤ lam r := by
  have hcl : cl (uu r) ≤ 1 := min_le_right _ _
  unfold lam
  linarith

/-- The ambient isotopy of the trace: at time `s` it dilates `ℝ³` by `λ(s)`. This turns the
standard paraboloid into a disc that joins the collar of the unknot in a `C¹` way. -/
noncomputable def theta (r : ℝ) :
    ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) :=
  Homeomorph.smulOfNeZero (lam r)
    (by exact (zero_lt_one.trans_le (one_le_lam r)).ne')

lemma continuous_theta :
    Continuous fun w : ℝ × ((ℝ × ℝ) × ℝ) => theta w.1 w.2 := by
  have hlam : Continuous lam := by
    unfold lam
    have := continuous_cl
    have := continuous_uu
    fun_prop
  change Continuous fun w : ℝ × ((ℝ × ℝ) × ℝ) => lam w.1 • w.2
  exact (hlam.comp continuous_fst).smul continuous_snd

lemma birth_trace :
    IsElementaryTrace birthDisc (some 0) bigDisc
      emptyDiagram (1 / 2) (1 / 16) := by
  refine ⟨theta, continuous_theta, ?_⟩
  intro r hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [emptyDiagram_link]
    refine Set.ext fun x =>
      ⟨fun hx => ?_, fun hx => absurd hx.1 (Set.notMem_empty x)⟩
    have hsmall := levelSet_sq_le hx.1
    exact (hx.2 (mem_interior_bigDisc (by linarith))).elim
  · have hle : uu r ≤ 1 := by
      unfold uu
      linarith [hr.2]
    have hlam : lam r = (3 - uu r) / 2 := by
      rw [lam, show cl (uu r) = uu r from min_eq_left hle]
    have hne : lam r ≠ 0 := (zero_lt_one.trans_le (one_le_lam r)).ne'
    have hrad : G (uu r) = lam r ^ 2 * uu r := by
      rw [hlam, G_of_le hle]
      ring
    have hresc : (r - 1 / 2) / (1 / 16) = uu r := by
      unfold uu
      ring
    ext x
    simp only [mem_image, Option.elim, theta, Homeomorph.smulOfNeZero_apply]
    constructor
    · rintro ⟨hx, -⟩
      obtain ⟨hz, ht, hsq⟩ :
          x.2 = 0 ∧ r ∈ Icc (1 / 2) 1 ∧ x.1.1 ^ 2 + x.1.2 ^ 2 = G (uu r) := hx
      have hu0 : 0 ≤ uu r := by
        unfold uu
        linarith [ht.1]
      have hsum :
          ((lam r)⁻¹ * x.1.1) ^ 2 + ((lam r)⁻¹ * x.1.2) ^ 2 = uu r := by
        calc ((lam r)⁻¹ * x.1.1) ^ 2 + ((lam r)⁻¹ * x.1.2) ^ 2
            = (lam r)⁻¹ ^ 2 * (x.1.1 ^ 2 + x.1.2 ^ 2) := by ring
          _ = uu r := by
            rw [hsq, hrad, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, one_mul]
      refine ⟨(lam r)⁻¹ • x, ?_, ?_⟩
      · simp only [standardHandle, levelSet, hresc, mem_ofPred_eq, smul_eq_mul,
          Prod.smul_snd, Prod.smul_fst, Fin.val_zero, OfNat.zero_ne_ofNat, zero_ne_one,
          if_false, one_mul]
        exact ⟨by rw [hz, mul_zero], by linarith, hr, hsum⟩
      · rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    · rintro ⟨y, hy, rfl⟩
      simp only [standardHandle, levelSet, hresc, mem_ofPred_eq, Fin.val_zero,
        OfNat.zero_ne_ofNat, zero_ne_one, if_false, one_mul] at hy
      obtain ⟨hz, -, -, hsq⟩ := hy
      have hu0 : 0 ≤ uu r := by
        rw [← hsq]
        positivity
      have hlev : lam r • y ∈ levelSet birthDisc r := by
        refine ⟨by simp [hz], ⟨by unfold uu at hu0; linarith, by linarith [hr.2]⟩, ?_⟩
        simp only [smul_eq_mul, Prod.smul_snd, Prod.smul_fst]
        rw [hrad, ← hsq]
        ring
      have hsmall := levelSet_sq_le hlev
      exact ⟨hlev, mem_interior_bigDisc (by linarith)⟩
  · exact closure_minimal (fun _ hx => hx.1) (isClosed_levelSet r)
  · exact fun hnone => absurd hnone (by simp)

section Graph

open Filter

/-- Let `f` be differentiable with differential `df` and vanish on `A`, and let `v` be a direction
with `df a v ≠ 0`, where `df · v` is continuous. Then two points of `A` close to `a` whose
difference is a multiple of `v` coincide: apply Rolle's theorem to `f` along the segment between
them. -/
lemma eventually_eq_of_sub_eq_smul
    {A : Set (((ℝ × ℝ) × ℝ) × ℝ)} {f : ((ℝ × ℝ) × ℝ) × ℝ → ℝ}
    {df : ((ℝ × ℝ) × ℝ) × ℝ → (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ}
    (hf : ∀ x, HasFDerivAt f (df x) x)
    {v : ((ℝ × ℝ) × ℝ) × ℝ} (hcont : Continuous fun x => df x v)
    (hzero : ∀ x ∈ A, f x = 0) (a : A) (hne : df a v ≠ 0) :
    ∀ᶠ w : A × A in nhds (a, a),
      ∀ r : ℝ, w.1.1 - w.2.1 = r • v → w.1 = w.2 := by
  have hopen : IsOpen {x | df x v ≠ 0} := isOpen_ne_fun hcont continuous_const
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hopen a.1 hne
  have hball : ∀ᶠ x in nhds a.1, x ∈ Metric.ball a.1 ρ := by
    filter_upwards [Metric.ball_mem_nhds a.1 hρ] with x hx using hx
  have hfst : ∀ᶠ w : A × A in nhds (a, a), w.1.1 ∈ Metric.ball a.1 ρ :=
    Filter.Tendsto.eventually
      ((continuous_subtype_val.comp continuous_fst).tendsto (a, a)) hball
  have hsnd : ∀ᶠ w : A × A in nhds (a, a), w.2.1 ∈ Metric.ball a.1 ρ :=
    Filter.Tendsto.eventually
      ((continuous_subtype_val.comp continuous_snd).tendsto (a, a)) hball
  filter_upwards [hfst, hsnd] with w hw₁ hw₂ r hdiff
  let g : ℝ → ℝ := fun t => f (w.2.1 + t • (w.1.1 - w.2.1))
  have hg : ∀ t, HasDerivAt g (df (w.2.1 + t • (w.1.1 - w.2.1)) ((1 : ℝ) • (w.1.1 - w.2.1))) t :=
    fun t => (hf _).comp_hasDerivAt t (((hasDerivAt_id t).smul_const _).const_add _)
  have hends : g 0 = g 1 := by
    simp only [g, zero_smul, add_zero, one_smul, add_sub_cancel, hzero _ w.1.2, hzero _ w.2.2]
  obtain ⟨t, ht, hcrit⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun t _ => (hg t).continuousAt.continuousWithinAt) hends (fun t _ => hg t)
  have hseg : w.2.1 + t • (w.1.1 - w.2.1) ∈ Metric.ball a.1 ρ :=
    (convex_ball _ _).add_smul_sub_mem hw₂ hw₁ ⟨ht.1.le, ht.2.le⟩
  rw [one_smul, hdiff, map_smul, smul_eq_mul] at hcrit
  rcases mul_eq_zero.1 hcrit with hr | hv
  · rw [hr, zero_smul, sub_eq_zero] at hdiff
    exact Subtype.ext hdiff
  · rw [hdiff] at hseg
    exact absurd hv (hsub hseg)

/-- The function `x² + y² - G(u(s))`, which vanishes on the birth disc. -/
noncomputable def birthEq (p : ((ℝ × ℝ) × ℝ) × ℝ) :
    ℝ :=
  p.1.1.1 * p.1.1.1 + p.1.1.2 * p.1.1.2 - G (uu p.2)

/-- The differential of `birthEq` at the point `p`, as a continuous linear form. -/
noncomputable def birthEq' (p : ((ℝ × ℝ) × ℝ) × ℝ) :
    (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ :=
  (2 * p.1.1.1) •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ _ ℝ).comp
          (ContinuousLinearMap.fst ℝ _ ℝ))) +
    (2 * p.1.1.2) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ _ ℝ).comp
          (ContinuousLinearMap.fst ℝ _ ℝ))) -
    (16 * G' (uu p.2)) •
      ContinuousLinearMap.snd ℝ _ ℝ

lemma birthEq'_apply (p w : ((ℝ × ℝ) × ℝ) × ℝ) :
    birthEq' p w =
      2 * p.1.1.1 * w.1.1.1 + 2 * p.1.1.2 * w.1.1.2 - 16 * G' (uu p.2) * w.2 := by
  simp [birthEq']

lemma hasFDerivAt_birthEq (p : ((ℝ × ℝ) × ℝ) × ℝ) :
    HasFDerivAt birthEq (birthEq' p) p := by
  let pt : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ _ ℝ
  let px : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ _ ℝ).comp
        (ContinuousLinearMap.fst ℝ _ ℝ))
  let py : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ _ ℝ).comp
        (ContinuousLinearMap.fst ℝ _ ℝ))
  have htime : HasFDerivAt (fun q : ((ℝ × ℝ) × ℝ) × ℝ => uu q.2) ((16 : ℝ) • pt) p := by
    have hscaled := (pt.hasFDerivAt (x := p)).const_mul (16 : ℝ)
    exact hscaled.sub_const 8
  have hrad := (hasDerivAt_G (uu p.2)).comp_hasFDerivAt p htime
  have hx := px.hasFDerivAt (x := p)
  have hy := py.hasFDerivAt (x := p)
  refine (((hx.mul hx).add (hy.mul hy)).sub hrad).congr_fderiv ?_
  ext w <;> simp [px, py, pt, birthEq'] <;> ring

/-- The vector `(2x, 2y, 0, -k)`, normal to the birth disc at `w`. -/
noncomputable def birthNormal (w : ((ℝ × ℝ) × ℝ) × ℝ) :
    ((ℝ × ℝ) × ℝ) × ℝ :=
  (((2 * w.1.1.1, 2 * w.1.1.2), 0), -kk w)

lemma birthEq'_normal (w : ((ℝ × ℝ) × ℝ) × ℝ) :
    birthEq' w (birthNormal w) = NN w ^ 2 := by
  rw [birthEq'_apply, NN_sq]
  simp only [birthNormal, kk]
  ring

/-- What the vanishing of the contraction `Δ ⌟ τ a` says in coordinates, for `Δ = b - c`: the
difference is orthogonal to the tangent plane at `a`. -/
lemma tau_graph_eqs {a b c : ((ℝ × ℝ) × ℝ) × ℝ}
    (hne : NN a ≠ 0)
    (hτ : ∀ j, ∑ i, (![b.1.1.1, b.1.1.2, b.1.2, b.2] i -
      ![c.1.1.1, c.1.1.2, c.1.2, c.2] i) * tau a i j = 0) :
    kk a * (b.1.1.2 - c.1.1.2) + 2 * a.1.1.2 * (b.2 - c.2) = 0 ∧
      kk a * (b.1.1.1 - c.1.1.1) + 2 * a.1.1.1 * (b.2 - c.2) = 0 ∧
      a.1.1.2 * (b.1.1.1 - c.1.1.1) - a.1.1.1 * (b.1.1.2 - c.1.1.2) = 0 := by
  have cancel : ∀ {t : ℝ}, t * (NN a)⁻¹ = 0 → t = 0 := fun ht =>
    (mul_eq_zero.1 ht).resolve_right (inv_ne_zero hne)
  have e₀ := hτ 0
  have e₁ := hτ 1
  have e₃ := hτ 3
  simp [Fin.sum_univ_four, tau, tauM] at e₀ e₁ e₃
  refine ⟨cancel ?_, cancel ?_, cancel ?_⟩
  · linear_combination e₀
  · linear_combination -e₁
  · linear_combination (-(1 / 2) : ℝ) * e₃

/-- If `Δ = b - c` is orthogonal to the tangent plane at `a`, then it is proportional to the
normal `birthNormal a`. -/
lemma sub_eq_smul_birthNormal {a b c : ((ℝ × ℝ) × ℝ) × ℝ}
    (hpos : 0 < NN a) (hflat : b.1.2 = c.1.2)
    (e₀ : kk a * (b.1.1.2 - c.1.1.2) + 2 * a.1.1.2 * (b.2 - c.2) = 0)
    (e₁ : kk a * (b.1.1.1 - c.1.1.1) + 2 * a.1.1.1 * (b.2 - c.2) = 0)
    (e₃ : a.1.1.2 * (b.1.1.1 - c.1.1.1) - a.1.1.1 * (b.1.1.2 - c.1.1.2) = 0) :
    b - c =
      ((2 * a.1.1.1 * (b.1.1.1 - c.1.1.1) + 2 * a.1.1.2 * (b.1.1.2 - c.1.1.2) -
        kk a * (b.2 - c.2)) / NN a ^ 2) • birthNormal a := by
  have hsq := NN_sq a
  have hne : NN a ^ 2 ≠ 0 := by positivity
  refine Prod.ext_iff.2 ⟨Prod.ext (Prod.ext ?_ ?_) ?_, ?_⟩
  all_goals
    simp only [birthNormal, smul_eq_mul, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd]
  all_goals field_simp
  · linear_combination kk a * e₁ + 4 * a.1.1.2 * e₃ + (b.1.1.1 - c.1.1.1) * hsq
  · linear_combination kk a * e₀ - 4 * a.1.1.1 * e₃ + (b.1.1.2 - c.1.1.2) * hsq
  · rw [hflat]; ring
  · linear_combination 2 * a.1.1.1 * e₁ + 2 * a.1.1.2 * e₀ + (b.2 - c.2) * hsq

end Graph

lemma continuous_NN :
    Continuous NN := by
  unfold NN kk
  have := continuous_uu
  have := continuous_G'
  fun_prop

/-- The birth disc, oriented by the bivector field `tau`: this is `(-∂x) ∧ ∂y` at the point where
the circle is born and `rotVec ∧ ∂t` along the collar of the unknot. -/
noncomputable def birthOrientation :
    SurfaceOrientation birthDisc where
  toFun w := tau w.1
  continuous_toFun := by
    have hNN : Continuous fun w : birthDisc => NN w.1 :=
      continuous_NN.comp continuous_subtype_val
    have hinv : Continuous fun w : birthDisc => (NN w.1)⁻¹ :=
      hNN.inv₀ fun w => (NN_pos w.2).ne'
    have hkk : Continuous fun w : birthDisc => kk w.1 := by
      unfold kk
      have := continuous_G'
      have := continuous_uu
      fun_prop
    refine continuous_pi fun k => continuous_pi fun l => ?_
    fin_cases k <;> fin_cases l <;> simp [tauM, tau]
    all_goals fun_prop
  exists_frame w :=
    ⟨frameU w.1, frameV w.1,
      span_frame w.2, tau_eq_wedge w.2, tau_sum w.2⟩
  locally_graph w := by
    have hpos := NN_pos w.2
    have hcont : Continuous fun x => birthEq' x (birthNormal w.1) := by
      simp only [birthEq'_apply]
      have := continuous_G'
      have := continuous_uu
      fun_prop
    have hne : birthEq' w.1 (birthNormal w.1) ≠ 0 := by
      rw [birthEq'_normal]
      positivity
    have hvan : ∀ b ∈ birthDisc, birthEq b = 0 := fun b hb => by
      simp only [birthEq, ← sq, hb.2.2, sub_self]
    have hnear := eventually_eq_of_sub_eq_smul hasFDerivAt_birthEq hcont hvan w hne
    filter_upwards [hnear] with b hb hτ
    obtain ⟨e₀, e₁, e₃⟩ := tau_graph_eqs hpos.ne' hτ
    exact hb _ (sub_eq_smul_birthNormal hpos (b.1.2.1.trans b.2.2.1.symm) e₀ e₁ e₃)

lemma orientation_frame_one
    (k : Fin roundUnknot.n) (a b : ℝ)
    (hmem : (roundUnknot.toFun k a, b) ∈ birthDisc)
    (hb : 1 / 2 + 1 / 16 < b) :
    let v := deriv (roundUnknot.toFun k) a
    let x : Fin 4 → ℝ := ![v.1.1, v.1.2, v.2, 0]
    ∃ r > 0, birthOrientation.toFun ⟨_, hmem⟩ =
      fun m m' => r * (x m * (if m' = 3 then 1 else 0) - x m' * (if m = 3 then 1 else 0)) := by
  have hvel : deriv (roundUnknot.toFun k) a =
      ((-sin (2 * π * a) * (2 * π), cos (2 * π * a) * (2 * π)), 0) :=
    (hasDerivAt_roundFun a).deriv
  have hflat : kk (roundFun a, b) = 0 := by
    have hone : 1 ≤ uu b := by
      unfold uu
      linarith
    simp only [kk, G'_of_ge hone, mul_zero]
  have hnorm : NN (roundFun a, b) = 2 := by
    have hcirc : (roundFun a).1.1 ^ 2 + (roundFun a).1.2 ^ 2 = 1 := (roundFun_mem a).1
    rw [NN, hflat, hcirc]
    rw [show (0 : ℝ) ^ 2 + 4 * 1 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hπ : π ≠ 0 := pi_ne_zero
  refine ⟨1 / (2 * π), one_div_pos.2 Real.two_pi_pos, ?_⟩
  show tau (roundFun a, b) = _
  simp only [tau, hflat, hnorm, hvel]
  funext m m'
  fin_cases m <;> fin_cases m' <;> simp [tauM, roundFun] <;> field_simp

/-- The movie presenting the birth of the round unknot. Its times are `0 < 1/2 < 1`; it passes
from the empty diagram to the round unknot by a single Morse move of index `0` supported in
`bigDisc`, with slabs of half-width `1/16`. -/
noncomputable def birthMovie :
    MoviePresentation birthDisc where
  k := 1
  time := ![0, 1 / 2, 1]
  strictMono := by
    rw [Fin.strictMono_iff_lt_succ]
    intro l
    fin_cases l <;> simp <;> norm_num
  time_zero := rfl
  time_last := rfl
  frame :=
    ![emptyDiagram, roundUnknot]
  index _ := some 0
  disc _ := bigDisc
  move l := by
    obtain rfl := Subsingleton.elim l 0
    exact birth_move
  subset q hq := show q.2 ∈ Icc 0 1 from ⟨by linarith [hq.2.1.1], hq.2.1.2⟩
  width := 1 / 16
  width_pos := by norm_num
  lt_time l := by
    fin_cases l <;> simp <;> norm_num
  isotopy _ _ := Homeomorph.refl _
  continuous_isotopy := fun _ => continuous_snd
  isotopy_eq_refl _ _ _ := rfl
  levelSet_eq l t ht hlow hupp := by
    fin_cases l
    · have hbefore := hupp (by decide)
      simp at hbefore
      rw [levelSet_of_lt (by linarith)]
      simp [emptyDiagram_link]
    · have hafter := hlow (by decide)
      simp at hafter ht
      rw [levelSet_of_ge (by linarith) ht.2]
      simp [roundUnknot_link]
  trace l := by
    obtain rfl := Subsingleton.elim l 0
    exact birth_trace
  orientation := birthOrientation
  orientation_frame l m a b hmem hb := by
    fin_cases l
    · exact m.elim0
    · simp at hb
      refine orientation_frame_one m a b hmem ?_
      rcases hb with h | h <;> linarith [h.1]

/-- The resolution cube of the empty diagram. There is only one, and all its resolutions are
empty. -/
def emptyResolutionCube :
    emptyDiagram.ResolutionCube where
  disc _ := ∅
  res _ := ∅
  pairwiseDisjoint := by
    rw [emptyDiagram_crossings]
    exact Set.pairwiseDisjoint_empty
  isResolution _ :=
    ⟨fun z hz => by simp [PlaneDiagram.oneResolved] at hz,
      fun _ => ∅,
      by
        rw [emptyDiagram_crossings]
        exact Set.pairwiseDisjoint_empty,
      by
        rw [emptyDiagram_image],
      fun z hz => absurd hz (by
        rw [emptyDiagram_crossings]
        exact Set.notMem_empty z)⟩
  isSmoothingAt _ z := isEmptyElim z
  eq_off _ z := isEmptyElim z
  eq_image_off := fun _ => by rw [emptyDiagram_image]
  finite := fun _ =>
    Finite.of_surjective _ ConnectedComponents.surjective_coe

instance (c : emptyDiagram.crossingFinset → Bool) :
    IsEmpty (ConnectedComponents
      (emptyResolutionCube.res c)) :=
  ⟨fun C => by
    rcases ConnectedComponents.surjective_coe C with ⟨z, -⟩
    exact Set.notMem_empty _ z.2⟩

/-- The ground ring `R = ℤ[c]`, graded by `deg c = 2`, regarded as an object of `R-mod0`. -/
def groundModule :
    GradedModule.{0} where
  carrier := GroundRing
  grading := GroundRing.grading
  isInternal :=
    DirectSum.Decomposition.isInternal
      (ℳ := GroundRing.grading)

lemma card_eq_zero_of_isEmpty
    {D : PlaneDiagram} [IsEmpty D.crossingFinset]
    (S : Finset D.crossingFinset) :
    S.card = 0 :=
  Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty S)

/-- The cube `V_∅`, whose single vertex is the empty tensor power `A^{⊗0} = R`. -/
def emptyCube :
    emptyDiagram.CubeOfResolutions where
  resolutions := emptyResolutionCube
  toCommCube :=
    (Functor.const _).obj groundModule
  vertexEquiv := fun _ =>
    (PiTensorProduct.isEmptyEquiv _).symm
  mem_grading S v d _ := by
    have hcard : (S.card : ℤ) = 0 := by simp [card_eq_zero_of_isEmpty]
    have hsum : ∑ k, d k = 0 := by rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hcard, hsum, add_zero]
    exact (congrArg (fun r => r ∈ GroundRing.grading 0)
      (PiTensorProduct.isEmptyEquiv_apply_tprod
        (R := GroundRing) (f := v))).mpr SetLike.GradedOne.one_mem
  isSaddle _ z := isEmptyElim z

instance (c : emptyDiagram.crossingFinset → Bool) :
    IsEmpty (ConnectedComponents
      (emptyCube.resolutions.res c)) :=
  inferInstanceAs
    (IsEmpty (ConnectedComponents
      (emptyResolutionCube.res c)))

/-- The resolution cube of the round unknot. As there are no crossings, its only resolution is
the image of the diagram itself. -/
def roundResolutionCube :
    roundUnknot.ResolutionCube where
  disc _ := ∅
  res _ := roundUnknot.image
  pairwiseDisjoint := by
    rw [roundUnknot_crossings]
    exact Set.pairwiseDisjoint_empty
  isResolution _ :=
    ⟨fun z hz => by simp [PlaneDiagram.oneResolved] at hz,
      fun _ => ∅,
      by
        rw [roundUnknot_crossings]
        exact Set.pairwiseDisjoint_empty,
      rfl,
      fun z hz => absurd hz (by
        rw [roundUnknot_crossings]
        exact Set.notMem_empty z)⟩
  isSmoothingAt _ z := isEmptyElim z
  eq_off _ z := isEmptyElim z
  eq_image_off _ := rfl
  finite := fun _ =>
    have : PreconnectedSpace ↥roundUnknot.image :=
      isPreconnected_iff_preconnectedSpace.mp
        isConnected_roundUnknot_image.isPreconnected
    Finite.of_subsingleton

instance (c : roundUnknot.crossingFinset → Bool) :
    Subsingleton (ConnectedComponents
      (roundResolutionCube.res c)) :=
  have : PreconnectedSpace ↥(roundResolutionCube.res c) :=
    isPreconnected_iff_preconnectedSpace.mp
      isConnected_roundUnknot_image.isPreconnected
  ConnectedComponents.subsingleton

/-- The single circle in a resolution of the round unknot, as the component of `(1, 0)`. -/
def theCircle (c : roundUnknot.crossingFinset → Bool) :
    ConnectedComponents
      (roundResolutionCube.res c) :=
  ConnectedComponents.mk
    ⟨((1 : ℝ), (0 : ℝ)), one_mem_roundUnknot_image⟩

/-- The identification of `A` with its tensor power over the circles, at the only vertex of the
cube of the round unknot. -/
def roundVertexEquiv (S : Finset roundUnknot.crossingFinset) :
    DualNumber GroundRing ≃ₗ[GroundRing]
      ⨂[GroundRing] _ : ConnectedComponents
        (roundResolutionCube.res fun q => decide (q ∈ S)), DualNumber GroundRing :=
  (PiTensorProduct.subsingletonEquiv
    (R := GroundRing) (s := fun _ => DualNumber GroundRing)
    (theCircle fun q => decide (q ∈ S))).symm

/-- The cube `V_O`, whose single vertex is `A^{⊗1} = A`, with the unknot as the one circle. -/
def roundCube :
    roundUnknot.CubeOfResolutions where
  resolutions := roundResolutionCube
  toCommCube :=
    (Functor.const _).obj frobeniusModule
  vertexEquiv S := roundVertexEquiv S
  mem_grading S v d hv := by
    have hcard : (S.card : ℤ) = 0 := by simp [card_eq_zero_of_isEmpty]
    have hsum : ∑ k, d k = d (theCircle fun q => decide (q ∈ S)) :=
      Fintype.sum_subsingleton _ _
    rw [hcard, hsum, add_zero]
    show (roundVertexEquiv S).symm (⨂ₜ[GroundRing] k, v k) ∈ frobeniusGrading _
    rw [roundVertexEquiv, LinearEquiv.symm_symm,
      PiTensorProduct.subsingletonEquiv_apply_tprod]
    exact hv _
  isSaddle _ z := isEmptyElim z

instance (c : roundUnknot.crossingFinset → Bool) :
    Subsingleton (ConnectedComponents
      (roundCube.resolutions.res c)) :=
  inferInstanceAs
    (Subsingleton (ConnectedComponents
      (roundResolutionCube.res c)))

lemma isZero_complex_X
    {D : PlaneDiagram} [IsEmpty D.crossingFinset]
    (V : D.CubeOfResolutions) (m : ℤ) (hm : m ≠ 0) :
    IsZero (V.signedCubeComplex.X m) := by
  show IsZero (⨁ fun S : {S : Finset D.crossingFinset // (S.card : ℤ) = m} =>
    V.signedCube.obj S.1)
  refine (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun S => ?_)
  have hS : (S.1.card : ℤ) = m := S.2
  have hcard : S.1.card = 0 := card_eq_zero_of_isEmpty S.1
  exact (hm (by omega)).elim

/-- What the birth does to circles: the empty set of circles of `∅` maps to the newborn one. -/
def birthPhi
    (c₀ : emptyDiagram.crossingFinset → Bool)
    (c₁ : roundUnknot.crossingFinset → Bool) :
    ConnectedComponents (emptyResolutionCube.res c₀) →
      ConnectedComponents (roundResolutionCube.res c₁) :=
  isEmptyElim

open Classical in
/-- The birth map on vertices, from `V_∅(S₀) = R` to `V_O(S₁) = A`. It is `mulAlong` for the empty
map of circles, that is, the unit `ι` with `ι(1) = 1`. -/
noncomputable def birthComp
    (S₀ : Finset emptyDiagram.crossingFinset)
    (S₁ : Finset roundUnknot.crossingFinset) :
    emptyCube.signedCube.obj S₀ ⟶
      roundCube.signedCube.obj S₁ :=
  ModuleCat.ofHom
    ((roundCube.vertexEquiv S₁).symm.toLinearMap ∘ₗ
      mulAlong GroundRing
        (birthPhi (fun q => decide (q ∈ S₀)) (fun q => decide (q ∈ S₁))) ∘ₗ
      (emptyCube.vertexEquiv S₀).toLinearMap)

/-- The chain map `C(∅) → C(O)` induced by the birth of the round unknot, given by
`ι : R → A`. -/
noncomputable def birthMap :
    emptyCube.signedCubeComplex ⟶
      roundCube.signedCubeComplex where
  f _ := biproduct.matrix fun M₀ M₁ => birthComp M₀.1 M₁.1
  comm' a b hab := by
    rcases eq_or_ne a 0 with ha | ha
    · subst ha
      have hb : b ≠ 0 := by simp at hab; omega
      exact (isZero_complex_X roundCube b hb).eq_of_tgt _ _
    · exact (isZero_complex_X emptyCube a ha).eq_of_src _ _

open Classical in
/-- On vertices the birth map `R → A` sends `1` to `1`, so it is the unit of Khovanov's
algebra. -/
theorem birthComp_apply_one
    (S₀ : Finset emptyDiagram.crossingFinset)
    (S₁ : Finset roundUnknot.crossingFinset) :
    (birthComp S₀ S₁).hom (1 : GroundRing) =
      (1 : DualNumber GroundRing) := by
  have hone :
      (PiTensorProduct.isEmptyEquiv (R := GroundRing)
          (s := fun _ => DualNumber GroundRing)
          (ι := ConnectedComponents
            (emptyResolutionCube.res fun q => decide (q ∈ S₀)))).symm 1
        = PiTensorProduct.tprod GroundRing (@isEmptyElim _ _ _) := by
    show (1 : GroundRing) •
      PiTensorProduct.tprod GroundRing (@isEmptyElim _ _ _) = _
    rw [one_smul]
  show (roundVertexEquiv S₁).symm
    (mulAlong GroundRing
      (birthPhi (fun q => decide (q ∈ S₀)) (fun q => decide (q ∈ S₁)))
      ((PiTensorProduct.isEmptyEquiv _).symm 1)) = 1
  rw [hone, mulAlong, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Finset.univ_eq_empty, Finset.prod_empty, roundVertexEquiv,
    LinearEquiv.symm_symm, PiTensorProduct.one_def,
    PiTensorProduct.subsingletonEquiv_apply_tprod,
    Pi.one_apply]

/-- The chain map `C(∅) → C(O)` of the birth is nonzero, since its degree `0` part is
`ι : R → A` and `ι(1) = 1`. -/
theorem birthMap_f_zero_ne_zero : birthMap.f 0 ≠ 0 := by
  intro hzero
  have K₀ : {S : Finset emptyDiagram.crossingFinset // (S.card : ℤ) = 0} := ⟨∅, rfl⟩
  have K₁ : {S : Finset roundUnknot.crossingFinset // (S.card : ℤ) = 0} := ⟨∅, rfl⟩
  have hentry := biproduct.matrix_components
    (f := fun S : {S : Finset emptyDiagram.crossingFinset // (S.card : ℤ) = 0} =>
      emptyCube.signedCube.obj S.1)
    (g := fun S : {S : Finset roundUnknot.crossingFinset // (S.card : ℤ) = 0} =>
      roundCube.signedCube.obj S.1) (fun M₀ M₁ => birthComp M₀.1 M₁.1) K₀ K₁
  have hcomp : birthComp K₀.1 K₁.1 = 0 := by
    rw [← hentry]
    exact (congrArg (fun g => _ ≫ g ≫ _) hzero).trans (by erw [zero_comp, comp_zero])
  have hunit := birthComp_apply_one K₀.1 K₁.1
  rw [hcomp] at hunit
  exact one_ne_zero (α := DualNumber GroundRing) hunit.symm

/-- The birth map between the normalised complexes, `C̄(∅) → C̄(O)`; both diagrams have
`n₋ = 0`. -/
noncomputable def birthStep :
    emptyCube.shiftedCubeComplex ⟶
      roundCube.shiftedCubeComplex :=
  (CochainComplex.shiftFunctor (ModuleCat.{0} GroundRing)
      (emptyDiagram.numNeg : ℤ)).map birthMap ≫
    eqToHom (by
      show _ = (CochainComplex.shiftFunctor _
        (roundUnknot.numNeg : ℤ)).obj roundCube.signedCubeComplex
      rw [emptyDiagram_numNeg,
        roundUnknot_numNeg])

lemma birthStep_f (k : ℤ) :
    birthStep.f k = birthMap.f (k + emptyDiagram.numNeg) ≫
      eqToHom (by
        show _ = roundCube.signedCubeComplex.X
          (k + roundUnknot.numNeg)
        rw [emptyDiagram_numNeg,
          roundUnknot_numNeg]) := by
  unfold birthStep
  erw [HomologicalComplex.comp_f,
    HomologicalComplex.eqToHom_f]
  rfl

lemma emptyDiagram_numPos :
    emptyDiagram.numPos = 0 := by
  simp [emptyDiagram_crossingFinset, PlaneDiagram.numPos]

lemma roundUnknot_numPos :
    roundUnknot.numPos = 0 := by
  simp [roundUnknot_crossingFinset, PlaneDiagram.numPos]

/-- Membership in `chainGrading` is preserved when the cohomological degree is replaced by an
equal one. -/
lemma eqToHom_mem_chainGrading
    {D : PlaneDiagram} (V : D.CubeOfResolutions) {m n : ℤ} (hmn : m = n)
    (hobj : V.signedCubeComplex.X m = V.signedCubeComplex.X n)
    (d : ℤ) {x : V.signedCubeComplex.X m} (hx : x ∈ V.chainGrading m d) :
    (eqToHom hobj).hom x ∈ V.chainGrading n d := by
  subst hmn
  simpa only [ModuleCat.hom_id, eqToHom_refl, LinearMap.id_apply] using hx

/-- The birth raises the quantum degree by one: `ι(r) = r · 1`, and `1` has degree `1`. -/
lemma birthMap_mem (m d : ℤ)
    (y : emptyCube.signedCubeComplex.X m)
    (hy : y ∈ emptyCube.chainGrading m d) :
    (birthMap.f m).hom y ∈
      roundCube.chainGrading m (d + 1) := by
  -- on each pair of vertices the birth map is multiplication of `1` by a scalar
  have hscalar : ∀ (S₀ : Finset emptyDiagram.crossingFinset)
      (S₁ : Finset roundUnknot.crossingFinset) (a : GroundRing),
      (birthComp S₀ S₁).hom a = a • (1 : DualNumber GroundRing) := by
    intro S₀ S₁ a
    have hsmul := (birthComp S₀ S₁).hom.map_smul a
      (show emptyCube.signedCube.obj S₀ from (1 : GroundRing))
    rw [← birthComp_apply_one S₀ S₁]
    exact (congrArg (birthComp S₀ S₁).hom (mul_one a).symm).trans hsmul
  -- the birth map on a single summand of the source
  have hsummand : ∀ M₀ : {T : Finset emptyDiagram.crossingFinset // (T.card : ℤ) = m},
      biproduct.ι (fun T : {T : Finset emptyDiagram.crossingFinset // (T.card : ℤ) = m} =>
        emptyCube.signedCube.obj T.1) M₀ ≫ birthMap.f m =
          ∑ M₁, birthComp M₀.1 M₁.1 ≫ biproduct.ι
            (fun T : {T : Finset roundUnknot.crossingFinset //
                (T.card : ℤ) = m} => roundCube.signedCube.obj T.1) M₁ := by
    intro M₀
    show _ ≫ biproduct.matrix _ = _
    rw [biproduct.ι_matrix]
    rw [biproduct.lift_eq]
  refine Submodule.iSup_induction _
    (motive := fun u => (birthMap.f m).hom u ∈ roundCube.chainGrading m (d + 1)) hy
    ?_ (by rw [map_zero]; exact zero_mem _)
    (fun u w hu hw => by rw [map_add]; exact add_mem hu hw)
  rintro M₀ _ ⟨s, hs, rfl⟩
  -- the same element `s`, read once at the vertex and once as a scalar
  let u : emptyCube.signedCube.obj M₀.1 := s
  let a : GroundRing := s
  have hsum : (birthMap.f m).hom ((biproduct.ι
      (fun T : {T : Finset emptyDiagram.crossingFinset // (T.card : ℤ) = m} =>
        emptyCube.signedCube.obj T.1) M₀).hom u) = ∑ M₁, (biproduct.ι
      (fun T : {T : Finset roundUnknot.crossingFinset //
          (T.card : ℤ) = m} => roundCube.signedCube.obj T.1) M₁).hom
        ((birthComp M₀.1 M₁.1).hom u) := by
    show (biproduct.ι
      (fun T : {T : Finset emptyDiagram.crossingFinset // (T.card : ℤ) = m} =>
        emptyCube.signedCube.obj T.1) M₀ ≫ birthMap.f m).hom u = _
    rw [hsummand M₀]
    erw [ModuleCat.hom_sum]
    erw [LinearMap.sum_apply]
    rfl
  show (birthMap.f m).hom ((biproduct.ι
    (fun T : {T : Finset emptyDiagram.crossingFinset // (T.card : ℤ) = m} =>
      emptyCube.signedCube.obj T.1) M₀).hom u) ∈ _
  rw [hsum]
  refine sum_mem fun M₁ _ => Submodule.mem_iSup_of_mem M₁ (Submodule.mem_map_of_mem ?_)
  have hval : (birthComp M₀.1 M₁.1).hom u = a • (1 : DualNumber GroundRing) :=
    hscalar M₀.1 M₁.1 a
  have hfst : TrivSqZeroExt.fst (a • (1 : DualNumber GroundRing)) = a := by
    rw [TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_one, smul_eq_mul, mul_one]
  have hsnd : TrivSqZeroExt.snd (a • (1 : DualNumber GroundRing)) = 0 := by
    rw [TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_one]
    exact smul_zero a
  show (birthComp M₀.1 M₁.1).hom u ∈ frobeniusGrading (d + 1)
  rw [hval]
  constructor
  · rw [hfst, add_sub_cancel_right]
    exact hs
  · rw [hsnd]
    exact zero_mem _

end

end QT.Witnesses.Topology.Knot.Khovanov.Cobordism.Birth
