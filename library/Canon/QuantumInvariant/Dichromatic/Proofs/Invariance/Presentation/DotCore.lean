/-
The core of the solid torus of a dot is isotopic in it to a round circle.
-/
import Canon.Bridge.Proofs.Kirby.DotTorusWinding
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Topology.CircleLift
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.AnnulusMotion

/-!
# Straightening the core of the solid torus of a dot

A dotted component fixes a tube only through its solid torus `{x ∈ S³ | ‖w x - c‖ ≤ ε}`.  Its core
is moved inside this torus to a round circle `{w = c'}` in one of its two directions: it is pushed
to a parallel on the boundary torus, the radius is made to record how far the parallel has turned,
the turns are unwound, and what is left is a loop in a planar annulus, which the smooth
Schoenflies theorem moves to the middle circle.

## Main results

* `HandleCalculus.exists_isotopicB_dotCircle`: one core is moved, the other components staying.
* `HandleCalculus.exists_isotopicB_dotCircles`: all the dotted components at once become round
  circles.
-/

open scoped Manifold ContDiff Real
open Set Metric Function Filter Topology Complex
open Kirby (secondCoord firstCoord overDisc)

noncomputable section

namespace HandleCalculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : E4) 1

private theorem fact_finrank : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

attribute [local instance] fact_finrank

/-! ### Plane curves and angles -/

/-- A smooth function gives a smooth curve in the unit circle. -/
private theorem contDiff_exp_comp {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : A → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => (Circle.exp (f x) : ℂ) := by
  simp only [Circle.coe_exp]
  exact contDiff_exp.comp ((ofRealCLM.contDiff.comp hf).mul contDiff_const)

/-- The velocity of a curve in the unit circle with a given angle. -/
private theorem deriv_exp_comp_eq_zero_iff {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (fun x => (Circle.exp (f x) : ℂ)) t = 0 ↔ deriv f t = 0 := by
  simp only [Circle.coe_exp]
  rw [((hf.hasDerivAt.ofReal_comp).mul_const I).cexp.deriv]
  simp [exp_ne_zero, I_ne_zero]

/-- A smooth curve in the unit circle has a smooth angle. -/
private theorem exists_contDiff_angle {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (h1 : ∀ t, ‖g t‖ = 1) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ t, g t = (Circle.exp (θ t) : ℂ) := by
  obtain ⟨θ, hθ, h⟩ := Circle.exists_contDiff_lift
    (c := fun t => ⟨g t, mem_sphere_zero_iff_norm.2 (h1 t)⟩) hg
  exact ⟨θ, hθ, fun t => congrArg Subtype.val (h t).symm⟩

/-- An angle of a periodic curve gains a fixed number of turns in a period. -/
private theorem exists_turns {g : ℝ → ℂ} {θ : ℝ → ℝ} (hg : Periodic g (2 * π))
    (hθ : Continuous θ) (hgθ : ∀ t, g t = (Circle.exp (θ t) : ℂ)) :
    ∃ d : ℤ, ∀ t, θ (t + 2 * π) = θ t + d * (2 * π) :=
  Circle.exists_int_of_exp_eq (F := fun t => θ (t + 2 * π)) (G := θ) (by fun_prop) hθ fun t =>
    Circle.ext (by rw [← hgθ, ← hgθ, hg t])

/-- A curve with a smooth left inverse onto a curve with nonzero velocity has nonzero velocity. -/
private theorem deriv_ne_zero_of_comp {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {γ : ℝ → A} {Φ : A → B} {p : ℝ → B} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hΦ : DifferentiableAt ℝ Φ (γ t)) (h : ∀ s, Φ (γ s) = p s)
    (hp : deriv p t ≠ 0) : deriv γ t ≠ 0 := fun h0 => hp <| by
  have e := hΦ.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  rw [h0, map_zero, show Φ ∘ γ = p from funext h] at e
  exact e.deriv

/-- The integral powers are smooth off the origin. -/
private theorem contDiffAt_zpow (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : ℂ => y ^ m) z := by
  cases m with
  | ofNat k => simpa using contDiffAt_id.pow k
  | negSucc k =>
    exact ((contDiffAt_id.pow (k + 1)).inv (pow_ne_zero _ hz)).congr_of_eventuallyEq
      (.of_forall fun y => zpow_negSucc y k)

/-- The length of the second coordinate is differentiable where it is not zero. -/
private theorem differentiableAt_norm_snd {x : ℂ × ℂ} (hx : 0 < ‖x.2‖) :
    DifferentiableAt ℝ (fun y : ℂ × ℂ => ‖y.2‖) x :=
  ((contDiffAt_norm (𝕜 := ℝ) (n := 1) (norm_pos_iff.1 hx)).differentiableAt one_ne_zero).comp x
    differentiableAt_snd

/-- The angle of a simple loop on the unit circle runs monotonely through one turn. -/
private theorem exists_angle_of_circleLoop {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : Periodic z (2 * π)) (h1 : ∀ t, ‖z t‖ = 1)
    (hinj : ∀ s t, z s = z t → ∃ k : ℤ, s - t = k * (2 * π)) (hd : ∀ t, deriv z t ≠ 0) :
    ∃ (σ : ℤ) (h : ℝ → ℝ), σ * σ = 1 ∧ ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧
      Periodic (fun t => h t - t) (2 * π) ∧ ∀ t, z t = (Circle.exp (σ * h t) : ℂ) := by
  obtain ⟨α, hα, hzα⟩ := exists_contDiff_angle hz h1
  obtain ⟨d, hdt⟩ := exists_turns hper hα.continuous hzα
  have hα' : ∀ t, deriv α t ≠ 0 := fun t h0 => hd t <| by
    rw [show z = fun s => (Circle.exp (α s) : ℂ) from funext hzα]
    exact (deriv_exp_comp_eq_zero_iff (hα.differentiable (by simp) t)).2 h0
  obtain ⟨σ, hσ, hσα⟩ : ∃ σ : ℤ, σ * σ = 1 ∧ ∀ t, 0 < (σ : ℝ) * deriv α t := by
    have hc : Continuous (deriv α) := hα.continuous_deriv (by simp)
    rcases (hα' 0).lt_or_gt with h | h
    · refine ⟨-1, rfl, fun t => ?_⟩
      by_contra ht
      obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, h.le⟩
        ⟨t, by simpa using ht⟩
      exact hα' x hx
    · refine ⟨1, rfl, fun t => ?_⟩
      by_contra ht
      obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, by simpa using ht⟩ ⟨0, h.le⟩
      exact hα' x hx
  have hσ' : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  set h : ℝ → ℝ := fun t => σ * α t with hh_def
  have hh : ContDiff ℝ ∞ h := contDiff_const.mul hα
  have hh' : ∀ t, 0 < deriv h t := fun t => by
    rw [hh_def, deriv_const_mul _ (hα.differentiable (by simp) t)]
    exact hσα t
  have hzh : ∀ t, z t = (Circle.exp (σ * h t) : ℂ) := fun t => by
    rw [hh_def, ← mul_assoc, hσ', one_mul, ← hzα]
  have he : ∀ t, h (t + 2 * π) = h t + (σ * d : ℤ) * (2 * π) := fun t => by
    simp only [hh_def, hdt]
    push_cast
    ring
  generalize σ * d = e at he
  refine ⟨σ, h, hσ, hh, hh', fun t => ?_, hzh⟩
  suffices e = 1 by
    show h (t + 2 * π) - (t + 2 * π) = h t - t
    rw [he, this, Int.cast_one]
    ring
  have h2π := Real.two_pi_pos
  have he0 : 0 < e := by
    have := strictMono_of_deriv_pos hh' (show (0 : ℝ) < 0 + 2 * π by linarith)
    rw [he] at this
    exact_mod_cast (pos_of_mul_pos_left (by linarith : (0 : ℝ) < e * (2 * π)) h2π.le)
  by_contra hne
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 0 + 2 * π by linarith)
    hh.continuous.continuousOn (show h 0 + 2 * π ∈ Ioo (h 0) (h (0 + 2 * π)) by
      have : (2 : ℝ) ≤ e := by exact_mod_cast (show (2 : ℤ) ≤ e by omega)
      rw [he]; exact ⟨by linarith, by nlinarith⟩)
  obtain ⟨k, hk⟩ := hinj x 0 <| by
    rw [hzh x, hzh 0, hx', mul_add, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  rw [sub_zero] at hk
  have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left (hk ▸ hx.1) h2π.le
  have hk1 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith [hx.2]) h2π.le
  have : (0 : ℤ) < k := by exact_mod_cast hk0
  have : k < 1 := by exact_mod_cast hk1
  omega

/-! ### Coordinates of the solid torus of a dot -/

variable {c : ℂ} {ε : ℝ}

/-- The point with coordinates `(ζ, ξ)` of the solid torus about the circle `{w = c}`. -/
private def dotPoint (c : ℂ) (ε : ℝ) (q : ℂ × ℂ) : E4 := overDisc (q.1, c + ε * q.2)

/-- The coordinates of a point over the open unit disc. -/
private def dotCoord (c : ℂ) (ε : ℝ) (x : E4) : ℂ × ℂ :=
  ((√(1 - ‖secondCoord x‖ ^ 2))⁻¹ • firstCoord x, (ε : ℂ)⁻¹ * (secondCoord x - c))

private theorem dotCoord_dotPoint (hε : 0 < ε) {q : ℂ × ℂ} (hq : ‖c + ε * q.2‖ < 1) :
    dotCoord c ε (dotPoint c ε q) = q := by
  have hs : √(1 - ‖c + ε * q.2‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by nlinarith [norm_nonneg (c + ε * q.2)])).ne'
  simp only [dotCoord, dotPoint, Kirby.secondCoord_overDisc, Kirby.firstCoord_overDisc]
  refine Prod.ext ?_ ?_
  · rw [real_smul, ofReal_inv, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hs)]
  · rw [add_sub_cancel_left, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hε.ne')]

private theorem dotPoint_dotCoord (hε : 0 < ε) {x : E4} (hx : ‖secondCoord x‖ < 1) :
    dotPoint c ε (dotCoord c ε x) = x := by
  have hs : √(1 - ‖secondCoord x‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by nlinarith [norm_nonneg (secondCoord x)])).ne'
  have hw : c + ε * (dotCoord c ε x).2 = secondCoord x := by
    rw [dotCoord, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hε.ne'), add_sub_cancel]
  refine Kirby.Straightening.ext_coords ?_ ?_
  · rw [dotPoint, hw, Kirby.firstCoord_overDisc]
    simp only [dotCoord, real_smul, ofReal_inv]
    rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 hs)]
  · rw [dotPoint, hw, Kirby.secondCoord_overDisc]

private theorem contDiffAt_dotPoint {q : ℂ × ℂ} (hq : ‖c + ε * q.2‖ < 1) :
    ContDiffAt ℝ ∞ (dotPoint c ε) q :=
  (Kirby.contDiffAt_overDisc (q := (q.1, c + ε * q.2)) hq).comp q
    (contDiffAt_fst.prodMk (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)))

private theorem contDiffAt_dotCoord {x : E4} (hx : ‖secondCoord x‖ < 1) :
    ContDiffAt ℝ ∞ (dotCoord c ε) x := by
  have hw := Kirby.Straightening.contDiff_secondCoord.contDiffAt (x := x)
  refine ContDiffAt.prodMk ?_
    ((contDiffAt_const (c := (ε : ℂ)⁻¹)).mul (hw.sub contDiffAt_const))
  have h : (0 : ℝ) < 1 - ‖secondCoord x‖ ^ 2 := by nlinarith [norm_nonneg (secondCoord x)]
  exact (((contDiffAt_const.sub (hw.norm_sq ℝ)).sqrt h.ne').inv (Real.sqrt_pos.2 h).ne').smul
    Kirby.Straightening.contDiff_firstCoord.contDiffAt

/-- A closed curve in the solid torus, in coordinates. -/
private structure IsTorusLoop (q : ℝ → ℂ × ℂ) : Prop where
  periodic : Periodic q (2 * π)
  norm_fst : ∀ t, ‖(q t).1‖ = 1
  norm_snd : ∀ t, ‖(q t).2‖ ≤ 1
  inj : ∀ s t, q s = q t → ∃ k : ℤ, s - t = k * (2 * π)
  deriv_ne : ∀ t, deriv q t ≠ 0

/-- A curve with a smooth left inverse onto a simple closed curve is a simple closed curve. -/
private theorem isTorusLoop_of_leftInverse {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {q : ℝ → ℂ × ℂ} (hq : ContDiff ℝ ∞ q) (hper : Periodic q (2 * π))
    (h1 : ∀ t, ‖(q t).1‖ = 1) (h2 : ∀ t, ‖(q t).2‖ ≤ 1) {p : ℝ → B}
    (hpi : ∀ s t, p s = p t → ∃ k : ℤ, s - t = k * (2 * π)) (hpd : ∀ t, deriv p t ≠ 0)
    {Φ : ℂ × ℂ → B} (hΦ : ∀ t, DifferentiableAt ℝ Φ (q t)) (h : ∀ t, Φ (q t) = p t) :
    IsTorusLoop q where
  periodic := hper
  norm_fst := h1
  norm_snd := h2
  inj s t e := hpi s t (by rw [← h, ← h, e])
  deriv_ne t := deriv_ne_zero_of_comp (hq.differentiable (by simp) t) (hΦ t) h (hpd t)

variable {n : ℕ}

/-- A link isotopic to `L'`, with the same components except the `i`-th, whose `i`-th component has
the coordinates `q`. -/
private def Reaches (c : ℂ) (ε : ℝ) (L' : Knot.Link (𝓡 3) S3 n) (i : Fin n) (q : ℝ → ℂ × ℂ) :
    Prop :=
  ∃ L'' : Knot.Link (𝓡 3) S3 n, L'.IsotopicB L'' ∧ (∀ j, j ≠ i → ∀ t, L'' j t = L' j t) ∧
    ∀ t, (L'' i t : E4) = dotPoint c ε (q t)

/-- A family of curves in the solid torus, run through while the other components wait outside. -/
private theorem Reaches.step (hε : 0 < ε) (hc : ‖c‖ + ε < 1) {L' : Knot.Link (𝓡 3) S3 n} {i : Fin n}
    (hoff : ∀ j, j ≠ i → ∀ t, ε < ‖secondCoord (L' j t : E4) - c‖) {F : ℝ → ℝ → ℂ × ℂ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (hloop : ∀ u ∈ Icc (0 : ℝ) 1, IsTorusLoop (F u))
    (h : Reaches c ε L' i (F 0)) : Reaches c ε L' i (F 1) := by
  obtain ⟨M, hM, hMj, hMi⟩ := h
  set σ := Real.smoothTransition
  have hl : ∀ u, IsTorusLoop (F (σ u)) := fun u =>
    hloop _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hd : ∀ u t, ‖c + ε * (F (σ u) t).2‖ < 1 := fun u t =>
    Kirby.norm_add_mul_lt_one hε.le hc ((hl u).norm_snd t)
  set g : ℝ × ℝ → E4 := fun p => dotPoint c ε (F (σ p.1) p.2)
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun p =>
    (contDiffAt_dotPoint (hd p.1 p.2)).comp (f := fun p : ℝ × ℝ => F (σ p.1) p.2) p
    (hF.contDiffAt.comp p
      ((Real.smoothTransition.contDiff.contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd))
  have hgS : ∀ p, g p ∈ S3 := fun p => mem_sphere_zero_iff_norm.2 <|
    (Kirby.norm_overDisc_eq_one_iff (q := ((F (σ p.1) p.2).1, _)) (hd p.1 p.2)).2
      ((hl p.1).norm_fst p.2)
  set G : ℝ → ℝ → S3 := fun u t => ⟨g (u, t), hgS (u, t)⟩
  have hGc : ∀ u, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (G u) := fun u =>
    Manifold.contMDiff_sphere_of_contDiff (hg.comp (contDiff_const.prodMk contDiff_id))
      fun t => hgS (u, t)
  have hGd : ∀ u t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (G u) t ≠ 0 := fun u t =>
    Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero ((hGc u).mdifferentiableAt (by simp))
      (deriv_ne_zero_of_comp (γ := fun s => g (u, s))
        ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t)
        ((contDiffAt_dotCoord (c := c) (ε := ε)
          (show ‖secondCoord (g (u, t))‖ < 1 from hd u t)).differentiableAt (by simp))
        (fun s => dotCoord_dotPoint hε (hd u s)) ((hl u).deriv_ne t))
  have hin : ∀ u t, ‖secondCoord (G u t : E4) - c‖ ≤ ε := fun u t => by
    show ‖secondCoord (overDisc _) - c‖ ≤ ε
    rw [Kirby.secondCoord_overDisc, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le ((hl u).norm_snd t)
  have hne : ∀ u, ∀ j, j ≠ i → ∀ s t, G u s ≠ M j t := fun u j hj s t e => by
    have := hoff j hj t
    rw [← hMj j hj t, ← e] at this
    exact absurd (hin u s) this.not_ge
  set N : ℝ → Knot.Link (𝓡 3) S3 n := fun u =>
    { isManifold := M.isManifold
      t2Space := M.t2Space
      toFun := update (fun j => M j) i (G u)
      contMDiff' := fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [update_self]; exact hGc u
        · rw [update_of_ne hj]; exact M.contMDiff j
      periodic' := fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [update_self]
          exact fun t => Subtype.ext (congrArg (dotPoint c ε) ((hl u).periodic t))
        · rw [update_of_ne hj]; exact M.periodic j
      mfderiv_ne_zero' := fun j t => by
        rcases eq_or_ne j i with rfl | hj
        · rw [update_self]; exact hGd u t
        · rw [update_of_ne hj]; exact M.mfderiv_ne_zero j t
      injective' := fun j k s t e => by
        rcases eq_or_ne j i with hj | hj <;> rcases eq_or_ne k i with hk | hk
        · rw [hj, hk, update_self] at e
          have e' := congrArg (fun x : S3 => dotCoord c ε (x : E4)) e
          simp only [G, g, dotCoord_dotPoint hε (hd _ _)] at e'
          exact ⟨hj.trans hk.symm, (hl u).inj _ _ e'⟩
        · rw [hj, update_self, update_of_ne hk] at e
          exact (hne u k hk s t e).elim
        · rw [hk, update_self, update_of_ne hj] at e
          exact (hne u j hj t s e.symm).elim
        · rw [update_of_ne hj, update_of_ne hk] at e
          exact M.injective e }
  have hN : ∀ u t, N u i t = G u t := fun u t => by
    show update (fun j => M j) i (G u) i t = _
    rw [update_self]
  have hNj : ∀ u j, j ≠ i → ∀ t, N u j t = M j t := fun u j hj t => by
    show update (fun j => M j) i (G u) j t = _
    rw [update_of_ne hj]
  refine ⟨N 1, hM.trans ⟨N, fun j => ?_, ?_, rfl⟩,
    fun j hj t => (hNj 1 j hj t).trans (hMj j hj t), fun t => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simp only [hN]
      exact Manifold.contMDiff_sphere_prod_of_contDiff hg hgS
    · simp only [hNj _ _ hj]
      exact (M.contMDiff j).comp contMDiff_snd
  · refine Knot.Link.ext fun j t => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [hN]
      refine Subtype.ext ?_
      simp [G, g, σ, Real.smoothTransition.zero, hMi]
    · exact hNj 0 j hj t
  · simp [hN, G, g, σ, Real.smoothTransition.one]

/-! ### The core is straightened -/

/-- The radius that records how far a curve on the torus has turned. -/
private def turnRadius (x : ℝ) : ℝ := 1 + Real.arctan x / π

private theorem turnRadius_mem (x : ℝ) : turnRadius x ∈ Ioo (1 / 2 : ℝ) (3 / 2) := by
  have h1 := Real.neg_pi_div_two_lt_arctan x
  have h2 := Real.arctan_lt_pi_div_two x
  have h3 : -(1 / 2) < Real.arctan x / π := by rw [lt_div_iff₀ Real.pi_pos]; linarith
  have h4 : Real.arctan x / π < 1 / 2 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
  constructor <;> simp only [turnRadius] <;> linarith

private theorem tan_turnRadius (x : ℝ) : Real.tan (π * (turnRadius x - 1)) = x := by
  rw [turnRadius, add_sub_cancel_left, mul_div_cancel₀ _ Real.pi_ne_zero, Real.tan_arctan]

/-- The point of the twisted annulus over a point of the plane. -/
private def bandPoint (m : ℤ) (z : ℂ) : ℂ × ℂ := (‖z‖⁻¹ • z, (‖z‖ / 2) • (‖z‖⁻¹ • z) ^ m)

private theorem norm_bandPoint (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ‖(bandPoint m z).1‖ = 1 ∧ ‖(bandPoint m z).2‖ = ‖z‖ / 2 := by
  have h : ‖‖z‖⁻¹ • z‖ = 1 := norm_smul_inv_norm hz
  refine ⟨h, ?_⟩
  rw [bandPoint, norm_smul, norm_zpow, h, one_zpow, mul_one, Real.norm_of_nonneg (by positivity)]

private theorem contDiffAt_bandPoint (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (bandPoint m) z := by
  have hn := contDiffAt_norm (𝕜 := ℝ) (n := ∞) hz
  have hu : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖⁻¹ • y) z :=
    (hn.inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id
  exact hu.prodMk ((hn.div_const 2).smul
    ((contDiffAt_zpow m (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hz)) hz)).comp
      (f := fun y : ℂ => ‖y‖⁻¹ • y) z hu))

/-- The point of the plane under a point of the twisted annulus. -/
private theorem bandPoint_inverse (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    (2 * ‖(bandPoint m z).2‖) • (bandPoint m z).1 = z := by
  rw [(norm_bandPoint m hz).2, mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), bandPoint,
    smul_inv_smul₀ (norm_ne_zero_iff.2 hz)]

variable {L : Knot.Link (𝓡 3) S3 n}

/-- The core of the solid torus of a dot goes once round it. -/
private theorem natAbs_degree_eq_one (T : Knot.Tube L) {i : Fin n} (hε : 0 < ε) (hc : ‖c‖ + ε < 1)
    (hT : T i '' (univ ×ˢ closedBall (0 : ℂ) 1) = {x : S3 | ‖secondCoord x - c‖ ≤ ε})
    {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθT : ∀ t, (dotCoord c ε (T i (t, 1) : E4)).1 = (Circle.exp (θ t) : ℂ)) {d : ℤ}
    (hd : ∀ t, θ (t + 2 * π) = θ t + d * (2 * π)) : d.natAbs = 1 := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨finrank_real_complex⟩
  let X := {x : S3 // ‖secondCoord x - c‖ ≤ ε}
  have hw : ∀ x : X, ‖secondCoord (x.1 : E4)‖ < 1 := fun x => by
    linarith [x.2, norm_sub_norm_le (secondCoord (x.1 : E4)) c]
  let P : C(X, Circle) :=
    ⟨fun x => ⟨(dotCoord c ε (x.1 : E4)).1, mem_sphere_zero_iff_norm.2 <|
      (Kirby.norm_overDisc_eq_one_iff (q := (_, c + ε * (dotCoord c ε (x.1 : E4)).2)) (by
        rw [dotCoord, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hε.ne'), add_sub_cancel]
        exact hw x)).1 ((congrArg norm (dotPoint_dotCoord hε (hw x))).trans
          (mem_sphere_zero_iff_norm.1 x.1.2))⟩,
      Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
        ((contDiffAt_dotCoord (c := c) (ε := ε) (hw x)).continuousAt.fst).comp
          (f := fun y : X => (y.1 : E4))
          (continuous_subtype_val.comp continuous_subtype_val).continuousAt) _⟩
  have hb : ∀ u : Circle, ‖secondCoord (overDisc ((u : ℂ), c)) - c‖ ≤ ε := fun u => by
    simp [Kirby.secondCoord_overDisc, hε.le]
  let β : C(Circle, X) := ⟨fun u => ⟨⟨overDisc ((u : ℂ), c), mem_sphere_zero_iff_norm.2
      (Kirby.norm_overDisc_circle u (by linarith [norm_nonneg c]))⟩, hb u⟩,
    ((Kirby.continuous_overDisc.comp
      (continuous_subtype_val.prodMk continuous_const)).subtype_mk _).subtype_mk _⟩
  let f : Circle × closedBall (0 : ℂ) 1 → X := fun r =>
    ⟨T.circleTube i (r.1, r.2), hT.subset ⟨(arg (r.1 : ℂ), (r.2 : ℂ)), ⟨trivial, r.2.2⟩, rfl⟩⟩
  have hfb : Bijective f := by
    refine ⟨fun r r' h => ?_, fun x => ?_⟩
    · have h' := T.injective_circleTube i (congrArg Subtype.val h)
      exact Prod.ext (Prod.ext_iff.1 h').1 (Subtype.ext (Prod.ext_iff.1 h').2)
    · obtain ⟨⟨t, w⟩, ⟨-, hw'⟩, e⟩ := hT.superset x.2
      exact ⟨(Circle.exp t, ⟨w, hw'⟩), Subtype.ext ((T.circleTube_exp i t w).trans e)⟩
  have hfc : Continuous f := ((T.isLocalDiffeomorph_circleTube i).contMDiff.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  obtain ⟨τ, hτ⟩ : ∃ τ : C(X, Circle), ∀ r, τ (f r) = r.1 :=
    let e : Circle × closedBall (0 : ℂ) 1 ≃ₜ X :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc
    ⟨⟨fun x => (e.symm x).1, continuous_fst.comp e.symm.continuous⟩,
      fun r => congrArg Prod.fst (e.symm_apply_apply r)⟩
  -- the curves with constant disc coordinate
  have hsb : ∀ s : unitInterval, ((s : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun s => by
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg s.2.1]; exact s.2.2
  let α : C(Circle, X) := ⟨fun u => f (u, ⟨_, hsb 0⟩),
    hfc.comp (continuous_id.prodMk continuous_const)⟩
  let α₁ : C(Circle, X) := ⟨fun u => f (u, ⟨_, hsb 1⟩),
    hfc.comp (continuous_id.prodMk continuous_const)⟩
  have hα₁ : α.Homotopic α₁ := ⟨{
    toFun := fun r => f (r.2, ⟨_, hsb r.1⟩)
    continuous_toFun := hfc.comp (continuous_snd.prodMk
      ((continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _))
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }⟩
  obtain ⟨u, -, hu⟩ := T.exists_homotopic_dotCircle_comp hε hc hT α β (fun t => by
    show T.circleTube i (Circle.exp t, _) = _
    simp [T.core]) fun _ => rfl
  have h1 : Circle.degree (τ.comp β) * Circle.degree u = 1 := by
    rw [← Circle.degree_comp, ContinuousMap.comp_assoc,
      ← Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl τ).comp hu),
      show τ.comp α = ContinuousMap.id Circle from ContinuousMap.ext fun z => hτ _,
      Circle.degree_id]
  have h2 : Circle.degree u = d := by
    have hPβ : P.comp β = ContinuousMap.id Circle := ContinuousMap.ext fun z => Circle.ext <| by
      have h := dotCoord_dotPoint (c := c) (q := ((z : ℂ), 0)) hε
        (by simpa using lt_of_le_of_lt (le_add_of_nonneg_right hε.le) hc)
      show (dotCoord c ε (overDisc ((z : ℂ), c))).1 = _
      simpa [dotPoint] using congrArg Prod.fst h
    have h := Circle.degree_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl P).comp (hα₁.symm.trans hu))
    rw [← ContinuousMap.comp_assoc, hPβ, ContinuousMap.id_comp] at h
    rw [← h]
    refine Circle.degree_eq_of_lift hθ (fun t => Circle.ext ?_) (hd 0)
    rw [← hθT]
    show _ = (dotCoord c ε ((f (Circle.exp t, _) : X).1 : E4)).1
    rw [show ((f (Circle.exp t, ⟨_, hsb 1⟩) : X).1 : S3) = T i (t, 1) from
      (T.circleTube_exp i t _).trans (by simp)]
  rw [h2] at h1
  exact Int.natAbs_eq_iff.2 ((Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact h1)))

/-- A curve of constant disc coordinate in the tube, in coordinates. -/
private theorem isTorusLoop_tubeCurve (T : Knot.Tube L) (i : Fin n) (hε : 0 < ε) (w : ℂ)
    (hw : ∀ t, ‖secondCoord (T i (t, w) : E4)‖ < 1)
    (hin : ∀ t, ‖secondCoord (T i (t, w) : E4) - c‖ ≤ ε) :
    IsTorusLoop fun t => dotCoord c ε (T i (t, w) : E4) := by
  have hm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => T i (t, w) :=
    Knot.Tube.contMDiff_comp_curve (T.contMDiff i) contDiff_id contDiff_const
  have hs : ContDiff ℝ ∞ fun t => (T i (t, w) : E4) :=
    contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (E := E4)).comp hm)
  have hd : ∀ t, deriv (fun s => (T i (s, w) : E4)) t ≠ 0 := fun t =>
    Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero (hm.mdifferentiableAt (by simp))
      (Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff i) (hasDerivAt_id t) (hasDerivAt_const t w)
        (Or.inl one_ne_zero) (T.mfderiv_injective i _))
  have hp : ∀ t, dotPoint c ε (dotCoord c ε (T i (t, w) : E4)) = (T i (t, w) : E4) := fun t =>
    dotPoint_dotCoord hε (hw t)
  have hlt : ∀ t, ‖c + ε * (dotCoord c ε (T i (t, w) : E4)).2‖ < 1 := fun t => by
    rw [dotCoord, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hε.ne'), add_sub_cancel]
    exact hw t
  refine isTorusLoop_of_leftInverse (Φ := dotPoint c ε) (p := fun t => (T i (t, w) : E4))
    (contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_dotCoord (hw t)).comp (f := fun t => (T i (t, w) : E4)) t hs.contDiffAt)
    (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun s t e => (T.injective (Subtype.ext e)).2.2) hd
    (fun t => (contDiffAt_dotPoint (hlt t)).differentiableAt (by simp)) hp
  · show dotCoord c ε (T i (t + 2 * π, w) : E4) = _
    rw [T.periodic i t w]
  · refine (Kirby.norm_overDisc_eq_one_iff
      (q := ((dotCoord c ε (T i (t, w) : E4)).1, _)) (hlt t)).1 ?_
    show ‖dotPoint c ε (dotCoord c ε (T i (t, w) : E4))‖ = 1
    rw [hp]
    exact mem_sphere_zero_iff_norm.1 (T i (t, w)).2
  · show ‖(ε : ℂ)⁻¹ * (secondCoord (T i (t, w) : E4) - c)‖ ≤ 1
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hε.le, inv_mul_le_one₀ hε]
    exact hin t

/-- The core reaches the parallel on the boundary torus. -/
private theorem exists_reaches_parallel (T : Knot.Tube L) {i : Fin n} (hε : 0 < ε)
    (hc : ‖c‖ + ε < 1)
    (hT : T i '' (univ ×ˢ closedBall (0 : ℂ) 1) = {x : S3 | ‖secondCoord x - c‖ ≤ ε})
    {L' : Knot.Link (𝓡 3) S3 n} (hi : ∀ t, L' i t = L i t)
    (hoff : ∀ j, j ≠ i → ∀ t, ε < ‖secondCoord (L' j t : E4) - c‖) :
    ∃ q : ℝ → ℂ × ℂ, ContDiff ℝ ∞ q ∧ IsTorusLoop q ∧ (∀ t, ‖(q t).2‖ = 1) ∧
      (∀ t, (q t).1 = (dotCoord c ε (T i (t, 1) : E4)).1) ∧ Reaches c ε L' i q := by
  have hin : ∀ t w, ‖w‖ ≤ 1 → ‖secondCoord (T i (t, w) : E4) - c‖ ≤ ε := fun t w hw =>
    hT.subset ⟨(t, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
  have hlt : ∀ t w, ‖w‖ ≤ 1 → ‖secondCoord (T i (t, w) : E4)‖ < 1 := fun t w hw => by
    linarith [hin t w hw, norm_sub_norm_le (secondCoord (T i (t, w) : E4)) c]
  have hTs : ContDiff ℝ ∞ fun p : ℝ × ℂ => (T i p : E4) := by
    have h := (contMDiff_coe_sphere (E := E4) (m := ∞)).comp (T.contMDiff i)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  have hu1 : ∀ u : ℝ, ‖((Real.smoothTransition u : ℝ) : ℂ)‖ ≤ 1 := fun u => by
    rw [norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg u)]
    exact Real.smoothTransition.le_one u
  set A : ℝ → ℝ → ℂ × ℂ :=
    fun u t => dotCoord c ε (T i (t, (Real.smoothTransition u : ℝ)) : E4)
    with hA_def
  have hA : ContDiff ℝ ∞ (uncurry A) := contDiff_iff_contDiffAt.2 fun p =>
    (contDiffAt_dotCoord (hlt p.2 _ (hu1 p.1))).comp
      (f := fun p : ℝ × ℝ => (T i (p.2, (Real.smoothTransition p.1 : ℝ)) : E4)) p
      (hTs.comp (contDiff_snd.prodMk (ofRealCLM.contDiff.comp
        (Real.smoothTransition.contDiff.comp contDiff_fst)))).contDiffAt
  have hback : ∀ u t, dotPoint c ε (A u t) = (T i (t, (Real.smoothTransition u : ℝ)) : E4) :=
    fun u t => dotPoint_dotCoord hε (hlt t _ (hu1 u))
  have hA2 : ∀ u t, ‖(A u t).2‖ ≤ 1 := fun u t => by
    show ‖(ε : ℂ)⁻¹ * _‖ ≤ 1
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hε.le, inv_mul_le_one₀ hε]
    exact hin t _ (hu1 u)
  have hAl : ∀ u, IsTorusLoop (A u) := fun u =>
    isTorusLoop_tubeCurve T i hε _ (fun t => hlt t _ (hu1 u)) fun t => hin t _ (hu1 u)
  have h0 : Reaches c ε L' i (A 0) :=
    ⟨L', Knot.Link.IsotopicB.refl L', fun _ _ _ => rfl, fun t => by
      rw [hback, hi, Real.smoothTransition.zero, ofReal_zero, T.core]⟩
  have hA1 : ContDiff ℝ ∞ (uncurry A ∘ fun t : ℝ => ((1 : ℝ), t)) :=
    hA.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)
  refine ⟨A 1, hA1, hAl 1, fun t => ?_, fun t => ?_,
    h0.step hε hc hoff hA fun u _ => hAl u⟩
  · refine le_antisymm (hA2 1 t) <| not_lt.1 fun h => ?_
    have hw : ‖secondCoord (T i (t, (1 : ℂ)) : E4) - c‖ < ε := by
      have e : secondCoord (T i (t, (1 : ℂ)) : E4) = c + ε * (A 1 t).2 := by
        rw [show (1 : ℂ) = ((Real.smoothTransition 1 : ℝ) : ℂ) by
          rw [Real.smoothTransition.one, ofReal_one], ← hback 1 t]
        exact Kirby.secondCoord_overDisc _
      rw [e, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hε.le]
      exact mul_lt_of_lt_one_right hε h
    obtain ⟨p, ⟨-, hp⟩, hpT⟩ := (T.image_ball_eq_of_dot hε hc hT).symm.subset hw
    rw [(T.injective hpT).2.1] at hp
    simp at hp
  · simp [hA_def, Real.smoothTransition.one]

/-- A radius linearly between `1` and a point of the unit interval. -/
private theorem convexRadius_mem {u r : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < (1 - u) + u * r ∧ (1 - u) + u * r ≤ 1 := by
  refine ⟨?_, by nlinarith [hu.1, hr.2]⟩
  rcases hu.1.eq_or_lt with rfl | h
  · norm_num
  · nlinarith [hu.2, mul_pos h hr.1]

/-- The radius of a curve on the boundary torus is made to record how far it has turned. -/
private theorem Reaches.recordTurns (hε : 0 < ε) (hc : ‖c‖ + ε < 1) {L' : Knot.Link (𝓡 3) S3 n}
    {i : Fin n} (hoff : ∀ j, j ≠ i → ∀ t, ε < ‖secondCoord (L' j t : E4) - c‖)
    {q : ℝ → ℂ × ℂ} (hqs : ContDiff ℝ ∞ q) (hq : IsTorusLoop q) (hq2 : ∀ t, ‖(q t).2‖ = 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψp : Periodic ψ (2 * π))
    (h : Reaches c ε L' i q) :
    Reaches c ε L' i fun t => ((q t).1, (turnRadius (ψ t) / 2) • (q t).2) := by
  set ρ : ℝ → ℝ := fun t => turnRadius (ψ t)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.add ((Real.contDiff_arctan.comp hψ).div_const π)
  have hρm : ∀ t, ρ t / 2 ∈ Ioo (0 : ℝ) 1 := fun t => by
    have := turnRadius_mem (ψ t)
    constructor <;> simp only [ρ] <;> linarith [this.1, this.2]
  set B : ℝ → ℝ → ℂ × ℂ := fun u t => ((q t).1, ((1 - u) + u * (ρ t / 2)) • (q t).2) with hB_def
  have hB : ContDiff ℝ ∞ (uncurry B) := (hqs.fst.comp contDiff_snd).prodMk
    (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul
      ((hρ.div_const 2).comp contDiff_snd))).smul (hqs.snd.comp contDiff_snd))
  have hBn : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ‖(B u t).2‖ = (1 - u) + u * (ρ t / 2) := fun u hu t => by
    rw [hB_def, norm_smul, hq2, mul_one, Real.norm_of_nonneg (convexRadius_mem hu (hρm t)).1.le]
  have hBl : ∀ u ∈ Icc (0 : ℝ) 1, IsTorusLoop (B u) := fun u hu =>
    have hpos : ∀ t, 0 < ‖(B u t).2‖ := fun t => by
      rw [hBn u hu t]; exact (convexRadius_mem hu (hρm t)).1
    isTorusLoop_of_leftInverse (Φ := fun x => (x.1, ‖x.2‖⁻¹ • x.2))
      (hB.comp (contDiff_const.prodMk contDiff_id))
      (fun t => by simp only [hB_def, ρ, hψp t, hq.periodic t]) hq.norm_fst
      (fun t => (hBn u hu t).trans_le (convexRadius_mem hu (hρm t)).2) hq.inj hq.deriv_ne
      (fun t => differentiableAt_fst.prodMk
        (((differentiableAt_norm_snd (hpos t)).inv (hpos t).ne').smul differentiableAt_snd))
      fun t => by
        refine Prod.ext rfl ?_
        show ‖(B u t).2‖⁻¹ • (B u t).2 = (q t).2
        rw [hBn u hu t]
        exact inv_smul_smul₀ (convexRadius_mem hu (hρm t)).1.ne' _
  have h1 := Reaches.step hε hc hoff hB hBl (by
    rwa [show B 0 = q from funext fun t => by simp [hB_def]])
  simpa [hB_def] using h1

/-- The turns of a curve whose radius records them are unwound, which leaves the twisted annulus
over a loop of the plane. -/
private theorem Reaches.unwind (hε : 0 < ε) (hc : ‖c‖ + ε < 1) {L' : Knot.Link (𝓡 3) S3 n}
    {i : Fin n} (hoff : ∀ j, j ≠ i → ∀ t, ε < ‖secondCoord (L' j t : E4) - c‖)
    {q : ℝ → ℂ × ℂ} (hq : IsTorusLoop q) {θ φ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hφ : ContDiff ℝ ∞ φ) (hqθ : ∀ t, (q t).1 = (Circle.exp (θ t) : ℂ))
    (hqφ : ∀ t, (q t).2 = (Circle.exp (φ t) : ℂ)) {d m : ℤ}
    (hd : ∀ t, θ (t + 2 * π) = θ t + d * (2 * π))
    (hψp : Periodic (fun t => φ t - m * θ t) (2 * π))
    (h : Reaches c ε L' i fun t =>
      ((q t).1, (turnRadius (φ t - m * θ t) / 2) • (q t).2)) :
    let γ := fun t => turnRadius (φ t - m * θ t) • (Circle.exp (θ t) : ℂ)
    IsTorusLoop (fun t => bandPoint m (γ t)) ∧ Reaches c ε L' i fun t => bandPoint m (γ t) := by
  intro γ
  set ψ : ℝ → ℝ := fun t => φ t - m * θ t with hψ_def
  have hψ : ContDiff ℝ ∞ ψ := hφ.sub (contDiff_const.mul hθ)
  set ρ : ℝ → ℝ := fun t => turnRadius (ψ t)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.add ((Real.contDiff_arctan.comp hψ).div_const π)
  have hρm : ∀ t, ρ t / 2 ∈ Ioo (0 : ℝ) 1 := fun t => by
    have := turnRadius_mem (ψ t)
    constructor <;> simp only [ρ] <;> linarith [this.1, this.2]
  set C : ℝ → ℝ → ℂ × ℂ := fun u t => ((Circle.exp (θ t) : ℂ),
    (ρ t / 2) • (Circle.exp ((1 - u) * ψ t + m * θ t) : ℂ)) with hC_def
  have hC : ContDiff ℝ ∞ (uncurry C) := (contDiff_exp_comp (hθ.comp contDiff_snd)).prodMk
    (((hρ.div_const 2).comp contDiff_snd).smul
      (contDiff_exp_comp (((contDiff_const.sub contDiff_fst).mul (hψ.comp contDiff_snd)).add
        (contDiff_const.mul (hθ.comp contDiff_snd)))))
  have hCn : ∀ u t, ‖(C u t).2‖ = ρ t / 2 := fun u t => by
    rw [hC_def, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (hρm t).1.le]
  have hCl : ∀ u, IsTorusLoop (C u) := fun u =>
    isTorusLoop_of_leftInverse
      (Φ := fun x => (x.1, (Circle.exp (Real.tan (π * (2 * ‖x.2‖ - 1))) : ℂ) * x.1 ^ m))
      (hC.comp (contDiff_const.prodMk contDiff_id))
      (fun t => by
        simp only [hC_def, ρ, show ψ (t + 2 * π) = ψ t from hψp t, hd]
        rw [show (1 - u) * ψ t + (m : ℝ) * (θ t + d * (2 * π)) =
          ((1 - u) * ψ t + m * θ t) + ((m * d : ℤ) : ℝ) * (2 * π) by push_cast; ring]
        simp only [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one])
      (fun t => Circle.norm_coe _) (fun t => (hCn u t).trans_le (hρm t).2.le) hq.inj hq.deriv_ne
      (fun t => by
        have hcos : Real.cos (π * (2 * ‖(C u t).2‖ - 1)) ≠ 0 := by
          rw [hCn u t, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]
          simp only [ρ, turnRadius, add_sub_cancel_left,
            mul_div_cancel₀ _ Real.pi_ne_zero]
          exact (Real.cos_arctan_pos _).ne'
        refine differentiableAt_fst.prodMk (DifferentiableAt.mul ?_ ?_)
        · have h1 : DifferentiableAt ℝ (fun x : ℂ × ℂ => π * (2 * ‖x.2‖ - 1)) (C u t) :=
            (((differentiableAt_norm_snd ((hρm t).1.trans_le (hCn u t).ge)).const_mul
              2).sub_const 1).const_mul π
          exact ((contDiff_exp_comp (f := fun y : ℝ => y) contDiff_id).differentiable (by simp)
            _).comp (C u t) ((Real.differentiableAt_tan.2 hcos).comp (g := Real.tan) (C u t) h1)
        · exact ((contDiffAt_zpow m (Circle.coe_ne_zero _)).differentiableAt
              (by simp)).comp (f := fun x : ℂ × ℂ => x.1) (C u t) differentiableAt_fst)
      fun t => by
        refine Prod.ext (hqθ t).symm ?_
        show (Circle.exp (Real.tan (π * (2 * ‖(C u t).2‖ - 1))) : ℂ) *
          (Circle.exp (θ t) : ℂ) ^ m = (q t).2
        rw [hCn u t, mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), tan_turnRadius, ← Circle.coe_zpow,
          ← Circle.exp_intCast_mul, ← Circle.coe_mul, ← Circle.exp_add, hqφ]
        congr 2
        simp only [hψ_def]
        ring
  have h1 := Reaches.step hε hc hoff hC (fun u _ => hCl u) (by
    rwa [show C 0 = fun t => ((q t).1, (ρ t / 2) • (q t).2) from funext fun t => by
      simp only [hC_def, hqθ, hqφ, sub_zero, one_mul,
        show ψ t + (m : ℝ) * θ t = φ t from sub_add_cancel _ _]])
  have e : (fun t => bandPoint m (γ t)) = C 1 := funext fun t => by
    have hρ0 : 0 < ρ t := by linarith [(hρm t).1]
    have hn : ‖γ t‖ = ρ t := by
      show ‖ρ t • (Circle.exp (θ t) : ℂ)‖ = _
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hρ0.le]
    have hu : ‖γ t‖⁻¹ • γ t = (Circle.exp (θ t) : ℂ) := by
      rw [hn]; exact inv_smul_smul₀ hρ0.ne' _
    refine Prod.ext hu ?_
    show (‖γ t‖ / 2) • (‖γ t‖⁻¹ • γ t) ^ m = _
    rw [hu, hn, ← Circle.coe_zpow, ← Circle.exp_intCast_mul]
    simp [hC_def]
  rw [e]
  exact ⟨hCl 1, h1⟩

/-- A loop that goes round the origin a nonzero number of times bounds no disc missing it. -/
private theorem no_disc_of_turns {γ : ℝ → ℂ} {θ : ℝ → ℝ} (hθ : Continuous θ) {d : ℤ}
    (hd : ∀ t, θ (t + 2 * π) = θ t + d * (2 * π)) (hd0 : d ≠ 0)
    (hγθ : ∀ t, ‖γ t‖⁻¹ • γ t = (Circle.exp (θ t) : ℂ)) :
    ¬ ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, F z ≠ 0) ∧
      ∀ s, F (circleMap 0 1 (2 * π * s)) = γ (2 * π * s) := by
  rintro ⟨F, hF, hF0, hFγ⟩
  have hm : ∀ p : unitInterval × Circle, (1 - (p.1 : ℝ)) • (p.2 : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    fun p => by
      rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by linarith [p.1.2.2])]
      linarith [p.1.2.1]
  have hc0 : Continuous fun p : unitInterval × Circle => F ((1 - (p.1 : ℝ)) • (p.2 : ℂ)) :=
    hF.comp_continuous (by fun_prop) hm
  let H : C(unitInterval × Circle, Circle) :=
    ⟨fun p => ⟨‖F ((1 - (p.1 : ℝ)) • (p.2 : ℂ))‖⁻¹ • F ((1 - (p.1 : ℝ)) • (p.2 : ℂ)),
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hF0 _ (hm p)))⟩,
      ((hc0.norm.inv₀ fun p => norm_ne_zero_iff.2 (hF0 _ (hm p))).smul hc0).subtype_mk _⟩
  have h : (H.comp ⟨fun z => (0, z), by fun_prop⟩).Homotopic
      (H.comp ⟨fun z => (1, z), by fun_prop⟩) :=
    ⟨{ toFun := H, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩
  have h1 : H.comp ⟨fun z => (1, z), by fun_prop⟩ =
      ContinuousMap.const Circle (H (1, 1)) := by
    refine ContinuousMap.ext fun z => Circle.ext ?_
    show ‖F ((1 - ((1 : unitInterval) : ℝ)) • (z : ℂ))‖⁻¹ • F _ =
      ‖F ((1 - ((1 : unitInterval) : ℝ)) • ((1 : Circle) : ℂ))‖⁻¹ • F _
    simp
  have h2 := Circle.degree_eq_of_homotopic h
  rw [h1, Circle.degree_const, Circle.degree_eq_of_lift (F := θ) (d := d) hθ
    (fun t => Circle.ext ?_) (hd 0)] at h2
  · exact hd0 h2
  · have e : F (Circle.exp t : ℂ) = γ t := by
      have h := hFγ (t / (2 * π))
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h
      simpa [circleMap, Circle.coe_exp] using h
    rw [← hγθ, ← e]
    show _ = ‖F ((1 - ((0 : unitInterval) : ℝ)) • ((Circle.exp t : Circle) : ℂ))‖⁻¹ • F _
    simp

/-- A loop in the planar annulus that goes round the origin is moved to the middle circle. -/
private theorem Reaches.middle (hε : 0 < ε) (hc : ‖c‖ + ε < 1) {L' : Knot.Link (𝓡 3) S3 n}
    {i : Fin n} (hoff : ∀ j, j ≠ i → ∀ t, ε < ‖secondCoord (L' j t : E4) - c‖) {m : ℤ}
    {γ : ℝ → ℂ} (hγs : ContDiff ℝ ∞ γ) (hγp : Periodic γ (2 * π))
    (hγn : ∀ t, ‖γ t‖ ∈ Ioo (1 / 4 : ℝ) (7 / 4))
    (hess : ¬ ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, F z ≠ 0) ∧ ∀ s, F (circleMap 0 1 (2 * π * s)) = γ (2 * π * s))
    (hloop : IsTorusLoop fun t => bandPoint m (γ t))
    (h : Reaches c ε L' i fun t => bandPoint m (γ t)) :
    ∃ z : ℝ → ℂ, ContDiff ℝ ∞ z ∧ Periodic z (2 * π) ∧ (∀ t, ‖z t‖ = 1) ∧
      (∀ s t, z s = z t → ∃ k : ℤ, s - t = k * (2 * π)) ∧ (∀ t, deriv z t ≠ 0) ∧
      Reaches c ε L' i fun t => bandPoint m (z t) := by
  have hγ0 : ∀ t, γ t ≠ 0 := fun t =>
    norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 4).trans (hγn t).1)
  have hγd : ∀ t, deriv γ t ≠ 0 := fun t => deriv_ne_zero_of_comp (Φ := bandPoint m)
    (hγs.differentiable (by simp) t)
    ((contDiffAt_bandPoint m (hγ0 t)).differentiableAt (by simp)) (fun _ => rfl) (hloop.deriv_ne t)
  have hplane : Canon.PlaneCurves.IsLoop fun s => γ (2 * π * s) :=
    { contDiff := hγs.comp (contDiff_const.mul contDiff_id)
      periodic := fun s => by
        show γ (2 * π * (s + 1)) = γ (2 * π * s)
        rw [mul_add, mul_one]; exact hγp _
      inj := fun s t e => by
        obtain ⟨j, hj⟩ := hloop.inj (2 * π * s) (2 * π * t) (congrArg (bandPoint m) e)
        refine ⟨-j, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
        push_cast
        linarith
      deriv_ne := fun s => by
        rw [deriv_comp_mul_left]
        exact smul_ne_zero Real.two_pi_pos.ne' (hγd _) }
  obtain ⟨M, ⟨K, -, hK, hfix⟩, hM⟩ := hplane.exists_motion_annulus (a := 1 / 4) (b := 7 / 4)
    (by norm_num) (by norm_num) (by norm_num) (fun s => hγn _) hess
  have hMc : ContDiff ℝ ∞ fun p : ℝ × ℂ => M.toFun p.1 p.2 := contMDiff_iff_contDiff.1 (by
    have := M.contMDiff_toFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this)
  have hMi : ∀ τ, ContDiff ℝ ∞ (M.invFun τ) := fun τ =>
    contMDiff_iff_contDiff.1 (M.contMDiff_invFun_apply τ)
  set z : ℝ → ℂ := fun t => M.invFun 1 (γ t) with hz_def
  have hzγ : ∀ t, M.toFun 1 (z t) = γ t := fun t => M.right_inv 1 _
  have hzs : ContDiff ℝ ∞ z := (hMi 1).comp hγs
  have hz1 : ∀ t, ‖z t‖ = 1 := fun t => by
    obtain ⟨x, hx, e⟩ := hM.superset (⟨t / (2 * π),
      congrArg γ (mul_div_cancel₀ _ Real.two_pi_pos.ne')⟩ : γ t ∈ range fun s => γ (2 * π * s))
    show ‖M.invFun 1 (γ t)‖ = 1
    rw [← e, M.left_inv]
    exact mem_sphere_zero_iff_norm.1 hx
  have hzi : ∀ s t, z s = z t → ∃ j : ℤ, s - t = j * (2 * π) := fun s t e =>
    hloop.inj s t (congrArg (bandPoint m) (by rw [← hzγ, ← hzγ, e]))
  have hzd : ∀ t, deriv z t ≠ 0 := fun t =>
    deriv_ne_zero_of_comp (Φ := M.toFun 1) (hzs.differentiable (by simp) t)
      (((contMDiff_iff_contDiff.1 (M.contMDiff_toFun_apply 1)).differentiable (by simp)) _) hzγ
      (hγd t)
  have hzp : Periodic z (2 * π) := fun t => congrArg (M.invFun 1) (hγp t)
  have hMa : ∀ τ t, ‖M.toFun τ (z t)‖ ∈ Ioo (1 / 4 : ℝ) (7 / 4) := fun τ t => by
    by_contra h
    have h2 := hfix τ _ fun hm => h (hK hm)
    rw [LeftInverse.injective (M.left_inv τ) h2, hz1 t] at h
    exact h ⟨by norm_num, by norm_num⟩
  have hM0 : ∀ τ t, M.toFun τ (z t) ≠ 0 := fun τ t =>
    norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 4).trans (hMa τ t).1)
  set D : ℝ → ℝ → ℂ × ℂ := fun u t => bandPoint m (M.toFun (1 - u) (z t)) with hD_def
  have hD : ContDiff ℝ ∞ (uncurry D) := contDiff_iff_contDiffAt.2 fun p =>
    (contDiffAt_bandPoint m (hM0 (1 - p.1) p.2)).comp
      (f := fun p : ℝ × ℝ => M.toFun (1 - p.1) (z p.2)) p
      (hMc.comp ((contDiff_const.sub contDiff_fst).prodMk (hzs.comp contDiff_snd))).contDiffAt
  have hDl : ∀ u, IsTorusLoop (D u) := fun u =>
    have hpos : ∀ t, 0 < ‖(D u t).2‖ := fun t => by
      rw [hD_def, (norm_bandPoint m (hM0 (1 - u) t)).2]
      linarith [(hMa (1 - u) t).1]
    isTorusLoop_of_leftInverse (Φ := fun x => M.invFun (1 - u) ((2 * ‖x.2‖) • x.1))
      (hD.comp (contDiff_const.prodMk contDiff_id))
      (fun t => by simp only [hD_def, hzp t]) (fun t => (norm_bandPoint m (hM0 _ t)).1)
      (fun t => (norm_bandPoint m (hM0 _ t)).2.trans_le (by linarith [(hMa (1 - u) t).2]))
      hzi hzd
      (fun t => ((hMi (1 - u)).differentiable (by simp) _).comp (D u t)
        (((differentiableAt_norm_snd (hpos t)).const_mul 2).smul differentiableAt_fst))
      fun t => by rw [hD_def, bandPoint_inverse m (hM0 _ t), M.left_inv]
  refine ⟨z, hzs, hzp, hz1, hzi, hzd, ?_⟩
  have h1 := Reaches.step hε hc hoff hD (fun u _ => hDl u) (by
    rwa [show D 0 = fun t => bandPoint m (γ t) from funext fun t => by
      show bandPoint m (M.toFun (1 - 0) (z t)) = _
      rw [sub_zero, hzγ]])
  simpa [hD_def, M.zero] using h1

/-- A parametrised middle circle is run through evenly and brought to a round circle. -/
private theorem Reaches.round (hε : 0 < ε) (hc : ‖c‖ + ε < 1) {L' : Knot.Link (𝓡 3) S3 n}
    {i : Fin n} (hoff : ∀ j, j ≠ i → ∀ t, ε < ‖secondCoord (L' j t : E4) - c‖) {m : ℤ}
    {z : ℝ → ℂ} (hzs : ContDiff ℝ ∞ z) (hzp : Periodic z (2 * π)) (hz1 : ∀ t, ‖z t‖ = 1)
    (hzi : ∀ s t, z s = z t → ∃ k : ℤ, s - t = k * (2 * π)) (hzd : ∀ t, deriv z t ≠ 0)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) (h : Reaches c ε L' i fun t => bandPoint m (z t)) :
    ∃ σ : ℤ, σ * σ = 1 ∧ Reaches c ε L' i fun t => ((Circle.exp (σ * t) : ℂ), ξ) := by
  obtain ⟨σ, a, hσ, ha, ha', hap, hza⟩ := exists_angle_of_circleLoop hzs hzp hz1 hzi hzd
  have hσ' : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  refine ⟨σ, hσ, ?_⟩
  set e : ℝ → ℝ → ℝ := fun u t => (1 - u) * a t + u * t with he_def
  have hes : ContDiff ℝ ∞ (uncurry e) :=
    ((contDiff_const.sub contDiff_fst).mul (ha.comp contDiff_snd)).add
      (contDiff_fst.mul contDiff_snd)
  have hed : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      HasDerivAt (e u) ((1 - u) * deriv a t + u * 1) t ∧ 0 < (1 - u) * deriv a t + u * 1 :=
    fun u hu t => by
      refine ⟨(((ha.differentiable (by simp) t).hasDerivAt).const_mul _).add
        ((hasDerivAt_id t).const_mul u), ?_⟩
      rcases hu.2.eq_or_lt with rfl | h1
      · simp
      · nlinarith [hu.1, mul_pos (sub_pos.2 h1) (ha' t)]
  have hej : ∀ u t (j : ℤ), e u (t + j * (2 * π)) = e u t + j * (2 * π) := fun u t j => by
    have : a (t + j * (2 * π)) - (t + j * (2 * π)) = a t - t := (hap.int_mul j) t
    simp only [he_def]
    linear_combination (1 - u) * this
  set E : ℝ → ℝ → ℂ × ℂ := fun u t => ((Circle.exp (σ * e u t) : ℂ),
    ((1 - u) / 2) • (Circle.exp (m * (σ * e u t)) : ℂ) + u • ξ) with hE_def
  have hE : ContDiff ℝ ∞ (uncurry E) := (contDiff_exp_comp (contDiff_const.mul hes)).prodMk
    ((((contDiff_const.sub contDiff_fst).div_const 2).smul
      (contDiff_exp_comp (contDiff_const.mul (contDiff_const.mul hes)))).add
        (contDiff_fst.smul contDiff_const))
  have hEl : ∀ u ∈ Icc (0 : ℝ) 1, IsTorusLoop (E u) := fun u hu =>
    isTorusLoop_of_leftInverse (Φ := Prod.fst) (hE.comp (contDiff_const.prodMk contDiff_id))
      (fun t => by
        have hj := hej u t 1
        rw [Int.cast_one, one_mul] at hj
        show ((Circle.exp (σ * e u (t + 2 * π)) : ℂ), ((1 - u) / 2) •
            (Circle.exp (m * (σ * e u (t + 2 * π))) : ℂ) + u • ξ) =
          ((Circle.exp (σ * e u t) : ℂ),
            ((1 - u) / 2) • (Circle.exp (m * (σ * e u t)) : ℂ) + u • ξ)
        rw [hj]
        generalize e u t = x
        rw [mul_add, mul_add, ← mul_assoc (m : ℝ) (σ : ℝ) (2 * π), ← Int.cast_mul]
        simp only [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one])
      (fun t => Circle.norm_coe _)
      (fun t => by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg
          (by linarith [hu.2]), Real.norm_of_nonneg hu.1]
        nlinarith [hu.1, hu.2])
      (fun s t es => by
        obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.ext es)
        refine ⟨σ * j, ?_⟩
        have hmono := strictMono_of_hasDerivAt_pos (fun x => (hed u hu x).1)
          fun x => (hed u hu x).2
        have := hmono.injective (a₁ := s) (a₂ := t + ((σ * j : ℤ) : ℝ) * (2 * π)) (by
          rw [hej]
          push_cast
          linear_combination (σ : ℝ) * hj - (e u s - e u t) * hσ')
        linarith)
      (fun t h0 => by
        have hd := (hed u hu t).1.const_mul (σ : ℝ)
        rw [deriv_exp_comp_eq_zero_iff hd.differentiableAt, hd.deriv, mul_eq_zero] at h0
        rcases h0 with h0 | h0
        · rw [h0, zero_mul] at hσ'
          exact zero_ne_one hσ'
        · exact (hed u hu t).2.ne' h0)
      (fun _ => differentiableAt_fst) fun _ => rfl
  have h1 := Reaches.step hε hc hoff hE hEl (by
    rwa [show E 0 = fun t => bandPoint m (z t) from funext fun t => by
      refine Prod.ext ?_ ?_
      · simp [hE_def, he_def, bandPoint, hza]
      · show _ = (‖z t‖ / 2) • (‖z t‖⁻¹ • z t) ^ m
        rw [hz1, inv_one, one_smul, hza, ← Circle.coe_zpow, ← Circle.exp_intCast_mul]
        simp [hE_def, he_def]])
  simpa [hE_def, he_def] using h1

/-- **The core of the solid torus of a dot is isotopic in it to a round circle** in one of its
two directions, and the other components, outside the torus, stay. -/
theorem exists_isotopicB_dotCircle (T : Knot.Tube L) {i : Fin n} (hε : 0 < ε) (hc : ‖c‖ + ε < 1)
    (hT : T i '' (univ ×ˢ closedBall (0 : ℂ) 1) = {x : S3 | ‖secondCoord x - c‖ ≤ ε})
    {L' : Knot.Link (𝓡 3) S3 n} (hi : ∀ t, L' i t = L i t)
    (hoff : ∀ j, j ≠ i → ∀ t, ε < ‖secondCoord (L' j t : E4) - c‖)
    {c' : ℂ} (hc' : ‖c' - c‖ ≤ ε) :
    ∃ (b : Bool) (L'' : Knot.Link (𝓡 3) S3 n), L'.IsotopicB L'' ∧
      (∀ j, j ≠ i → ∀ t, L'' j t = L' j t) ∧
        ∀ t, (L'' i t : E4) = overDisc ((Circle.exp (Knot.Link.flip b t) : ℂ), c') := by
  obtain ⟨q, hqs, hq, hq2, hq1, h0⟩ := exists_reaches_parallel T hε hc hT hi hoff
  obtain ⟨θ, hθ, hqθ⟩ := exists_contDiff_angle hqs.fst hq.norm_fst
  obtain ⟨φ, hφ, hqφ⟩ := exists_contDiff_angle hqs.snd hq2
  obtain ⟨d, hd⟩ := exists_turns (fun t => congrArg Prod.fst (hq.periodic t)) hθ.continuous hqθ
  obtain ⟨k, hk⟩ := exists_turns (fun t => congrArg Prod.snd (hq.periodic t)) hφ.continuous hqφ
  have hd1 : d.natAbs = 1 := natAbs_degree_eq_one T hε hc hT hθ.continuous
    (fun t => by rw [← hqθ t, hq1 t]) hd
  have hd0 : d ≠ 0 := fun h => by simp [h] at hd1
  have hdd : (d : ℝ) * d = 1 := by
    rcases Int.natAbs_eq_iff.1 hd1 with h | h <;> simp [h]
  have hψp : Periodic (fun t => φ t - ((k * d : ℤ) : ℝ) * θ t) (2 * π) := fun t => by
    simp only [hd, hk]
    push_cast
    linear_combination -(k : ℝ) * (2 * π) * hdd
  have h1 := h0.recordTurns hε hc hoff hqs hq hq2 (hφ.sub (contDiff_const.mul hθ)) hψp
  obtain ⟨hl, h2⟩ := h1.unwind hε hc hoff hq hθ hφ hqθ hqφ hd hψp
  set γ : ℝ → ℂ :=
    fun t => turnRadius (φ t - ((k * d : ℤ) : ℝ) * θ t) • (Circle.exp (θ t) : ℂ) with hγ_def
  have hγn : ∀ t, ‖γ t‖ = turnRadius (φ t - ((k * d : ℤ) : ℝ) * θ t) := fun t => by
    rw [hγ_def, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by linarith [(turnRadius_mem (φ t - ((k * d : ℤ) : ℝ) * θ t)).1])]
  have hγp : Periodic γ (2 * π) := fun t => by
    simp only [hγ_def]
    rw [show φ (t + 2 * π) - ((k * d : ℤ) : ℝ) * θ (t + 2 * π) =
      φ t - ((k * d : ℤ) : ℝ) * θ t from hψp t, hd, Circle.exp_add, Circle.exp_int_mul_two_pi,
      mul_one]
  have hess := no_disc_of_turns (γ := γ) hθ.continuous hd hd0 fun t => by
    rw [hγn]
    exact inv_smul_smul₀
      (by linarith [(turnRadius_mem (φ t - ((k * d : ℤ) : ℝ) * θ t)).1] : (0 : ℝ) < _).ne' _
  have hγs : ContDiff ℝ ∞ γ := (contDiff_const.add
    ((Real.contDiff_arctan.comp (hφ.sub (contDiff_const.mul hθ))).div_const π)).smul
      (contDiff_exp_comp hθ)
  obtain ⟨z, hzs, hzp, hz1, hzi, hzd, h3⟩ := h2.middle hε hc hoff hγs hγp (fun t => by
    rw [hγn]
    constructor <;> linarith [(turnRadius_mem (φ t - ((k * d : ℤ) : ℝ) * θ t)).1,
      (turnRadius_mem (φ t - ((k * d : ℤ) : ℝ) * θ t)).2]) hess hl
  obtain ⟨σ, hσ, L'', g1, g2, g3⟩ := h3.round hε hc hoff hzs hzp hz1 hzi hzd
    (ξ := (ε : ℂ)⁻¹ * (c' - c)) (by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hε.le, inv_mul_le_one₀ hε]
      exact hc')
  refine ⟨decide (σ = -1), L'', g1, g2, fun t => (g3 t).trans ?_⟩
  show overDisc (_, c + ε * ((ε : ℂ)⁻¹ * (c' - c))) = _
  rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 hε.ne'), add_sub_cancel]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hσ with rfl | rfl <;> simp [Knot.Link.flip]

/-- **All dotted components become round circles.**  Up to a choice of directions, the link is
isotopic to the link in which the component `i` with a dot is the circle `{w = c' i}` and the other
components are unchanged. -/
theorem exists_isotopicB_dotCircles (T : Knot.Tube L) {d : Set (Fin n)} {c : Fin n → ℂ} {ε : ℝ}
    (hconf : Kirby.IsDotConfiguration (c '' d) ε)
    (hT : ∀ i ∈ d, T i '' (univ ×ˢ closedBall (0 : ℂ) 1) = {x : S3 | ‖secondCoord x - c i‖ ≤ ε})
    (c' : Fin n → ℂ) (hc' : ∀ i ∈ d, ‖c' i - c i‖ ≤ ε) :
    ∃ (b : Fin n → Bool) (L' : Knot.Link (𝓡 3) S3 n), (L.reorient b).IsotopicB L' ∧
      (∀ i ∈ d, ∀ t, (L' i t : E4) = overDisc ((Circle.exp t : ℂ), c' i)) ∧
        ∀ i ∉ d, b i = false ∧ ∀ t, L' i t = L i t := by
  classical
  obtain ⟨-, hε, hlt, hsep⟩ := hconf
  have hci : ∀ i ∈ d, ‖c i‖ + ε < 1 := fun i hi => hlt _ ⟨i, hi, rfl⟩
  suffices ∀ s : Finset (Fin n), ↑s ⊆ d → ∃ (b : Fin n → Bool) (L' : Knot.Link (𝓡 3) S3 n),
      L.IsotopicB L' ∧
      (∀ i ∈ s, ∀ t, (L' i t : E4) = overDisc ((Circle.exp (Knot.Link.flip (b i) t) : ℂ), c' i)) ∧
        ∀ i ∉ s, b i = false ∧ ∀ t, L' i t = L i t by
    obtain ⟨b, L', h1, h2, h3⟩ := this d.toFinset (coe_toFinset d).subset
    refine ⟨b, L'.reorient b, h1.reorient b, fun i hi t => ?_, fun i hi => ?_⟩
    · rw [Knot.Link.reorient_apply, h2 i (mem_toFinset.2 hi)]
      cases b i <;> simp [Knot.Link.flip]
    · obtain ⟨hb, hL⟩ := h3 i (mt mem_toFinset.1 hi)
      exact ⟨hb, fun t => by rw [Knot.Link.reorient_apply, hb, hL]; rfl⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => false, L, Knot.Link.IsotopicB.refl L, by simp⟩
  | @insert a s ha ih =>
    intro hs
    rw [Finset.coe_insert, insert_subset_iff] at hs
    obtain ⟨b, L', h1, h2, h3⟩ := ih hs.2
    have hin : ∀ j ∈ d, (T j (0, 0) : S3) ∈ {x : S3 | ‖secondCoord x - c j‖ ≤ ε} := fun j hj =>
      (hT j hj).subset ⟨(0, 0), ⟨trivial, by simp⟩, rfl⟩
    have hoff : ∀ j, j ≠ a → ∀ t, ε < ‖secondCoord (L' j t : E4) - c a‖ := fun j hj t => by
      by_cases hjs : j ∈ s
      · rw [h2 j hjs t, Kirby.secondCoord_overDisc]
        have hjd := hs.2 hjs
        have hne : c j ≠ c a := fun e => hj <| by
          obtain ⟨p, -, hp⟩ := (hT a hs.1).superset (e ▸ hin j hjd)
          exact (T.injective hp).1.symm
        have h := hsep _ ⟨j, hjd, rfl⟩ _ ⟨a, hs.1, rfl⟩ hne
        have := norm_sub_le_norm_sub_add_norm_sub (c j) (c' j) (c a)
        rw [norm_sub_rev (c j) (c' j)] at this
        linarith [hc' j hjd]
      · rw [(h3 j hjs).2 t]
        by_contra hle
        obtain ⟨p, -, hp⟩ := (hT a hs.1).superset (not_lt.1 hle)
        rw [← T.core j t] at hp
        exact hj (T.injective hp).1.symm
    obtain ⟨e, L'', g1, g2, g3⟩ := exists_isotopicB_dotCircle T hε (hci a hs.1) (hT a hs.1)
      (h3 a ha).2 hoff (hc' a hs.1)
    refine ⟨update b a e, L'', h1.trans g1, fun i hi t => ?_, fun i hi => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi'
      · rw [update_self]; exact g3 t
      · rw [update_of_ne (ne_of_mem_of_not_mem hi' ha), g2 i (ne_of_mem_of_not_mem hi' ha) t]
        exact h2 i hi' t
    · rw [Finset.mem_insert, not_or] at hi
      exact ⟨by rw [update_of_ne hi.1]; exact (h3 i hi.2).1,
        fun t => (g2 i hi.1 t).trans ((h3 i hi.2).2 t)⟩

end HandleCalculus
