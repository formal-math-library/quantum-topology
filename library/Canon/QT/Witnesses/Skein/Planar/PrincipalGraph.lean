import Canon.Skein.Planar.PrincipalGraph
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue

open Set Metric Filter Topology PlanarAlgebra
open scoped ContDiff

noncomputable section

namespace QT.Witnesses.Skein.Planar.PrincipalGraph

lemma isOrientedDiffeo_refl : IsOrientedDiffeo (Homeomorph.refl ℂ) := by
  refine ⟨contDiff_id, contDiff_id, fun z => ?_⟩
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ)) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
  rw [h, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact zero_lt_one

lemma dist_sq_eq (z c : ℂ) : dist z c ^ 2 = (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]; ring

lemma mem_ball_iff_sq (z c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    z ∈ ball c r ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 < r ^ 2 := by
  rw [mem_ball, ← dist_sq_eq, sq_lt_sq₀ dist_nonneg hr]

lemma mem_closedBall_iff_sq (z c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    z ∈ closedBall c r ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall, ← dist_sq_eq, sq_le_sq₀ dist_nonneg hr]

lemma mem_sphere_iff_sq (z c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    z ∈ sphere c r ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 = r ^ 2 := by
  rw [mem_sphere, ← dist_sq_eq]
  exact ⟨fun h => by rw [h], fun h => by nlinarith [dist_nonneg (x := z) (y := c)]⟩

/-- A point approached along `a + e v`, `e ↓ 0`, from inside `S` lies in the closure of `S`. -/
lemma mem_closure_of_ray {S : Set ℂ} (a v : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ e ∈ Ioo 0 δ, a + (e : ℂ) * v ∈ S) : a ∈ closure S := by
  have ht : Tendsto (fun e : ℝ => a + (e : ℂ) * v) (𝓝[>] 0) (𝓝 a) := by
    have : Continuous fun e : ℝ => a + (e : ℂ) * v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht (mem_of_superset (Ioo_mem_nhdsGT hδ) h)

/-- A connected component of `F ⊆ {g ≠ 0}` through a point with `g > 0` is `F ∩ {g > 0}` when
that set is preconnected. -/
lemma connectedComponentIn_eq_pos {F : Set ℂ} {g : ℂ → ℝ} (hg : Continuous g)
    (hF : ∀ z ∈ F, g z ≠ 0) (hP : IsPreconnected (F ∩ {z | 0 < g z})) {x : ℂ} (hx : x ∈ F)
    (hgx : 0 < g x) : connectedComponentIn F x = F ∩ {z | 0 < g z} := by
  refine Subset.antisymm (fun y hy => ?_) (hP.subset_connectedComponentIn ⟨hx, hgx⟩
    inter_subset_left)
  have hyF := connectedComponentIn_subset F x hy
  refine ⟨hyF, show 0 < g y from lt_of_not_ge fun hle => ?_⟩
  have hlt : g y < 0 := lt_of_le_of_ne hle (hF y hyF)
  obtain ⟨w, hw, hw0⟩ := isPreconnected_connectedComponentIn.intermediate_value hy
    (mem_connectedComponentIn hx) hg.continuousOn ⟨hlt.le, hgx.le⟩
  exact hF w (connectedComponentIn_subset F x hw) hw0

/-- The tangle on a diagram whose regions lie off the imaginary axis, with preconnected left and
right halves: black on the right, starred intervals `σ i` in the closure of the left half. -/
def twoSided (D : PlanarDiagram) (hre : ∀ z ∈ D.complement, z.re ≠ 0)
    (hL : IsPreconnected (D.complement ∩ {z | z.re < 0}))
    (hR : IsPreconnected (D.complement ∩ {z | 0 < z.re}))
    (x₀ : ℂ) (hx₀ : x₀ ∈ D.complement) (hx₀' : x₀.re < 0)
    (σ : Fin (D.n + 1) → Set ℂ)
    (hσ : ∀ i, D.colour i ≠ 0 →
      (∃ z ∈ D.chart i '' sphere 0 1 \ ↑(D.marks i),
        σ i = connectedComponentIn (D.chart i '' sphere 0 1 \ ↑(D.marks i)) z) ∧
      σ i ⊆ closure (D.complement ∩ {z | z.re < 0})) :
    PlanarTangle :=
  have eL : {z : ℂ | z.re < 0} = {z | 0 < -z.re} := by ext; simp
  have hcL : ∀ x ∈ D.complement, x.re < 0 →
      connectedComponentIn D.complement x = D.complement ∩ {z | z.re < 0} := fun x hx h => by
    rw [eL] at hL ⊢
    exact connectedComponentIn_eq_pos Complex.continuous_re.neg
      (fun z hz => neg_ne_zero.2 (hre z hz))
      hL hx (neg_pos.2 h)
  have hcR : ∀ x ∈ D.complement, 0 < x.re →
      connectedComponentIn D.complement x = D.complement ∩ {z | 0 < z.re} := fun x hx h =>
    connectedComponentIn_eq_pos Complex.continuous_re hre hR hx h
  { diagram := D
    black := D.complement ∩ {z | 0 < z.re}
    black_sub := inter_subset_left
    black_union := fun x hx => (hcR x hx.1 hx.2).le
    alternate := by
      intro x hx y hy hne _
      rcases (hre x hx).lt_or_gt with hxl | hxr <;> rcases (hre y hy).lt_or_gt with hyl | hyr
      · exact absurd ((hcL x hx hxl).trans (hcL y hy hyl).symm) hne
      · exact ⟨fun h => absurd h.2 (not_lt.2 hxl.le), fun h => absurd ⟨hy, hyr⟩ h⟩
      · exact ⟨fun _ h => absurd h.2 (not_lt.2 hyl.le), fun _ => ⟨hx, hxr⟩⟩
      · exact absurd ((hcR x hx hxr).trans (hcR y hy hyr).symm) hne
    star := fun i => if D.colour i = 0 then ∅ else σ i
    star_zero := fun i h => if_pos h
    star_spec := fun i h => by
      rw [if_neg h]
      exact ⟨(hσ i h).1, x₀, ⟨hx₀, fun hb => lt_asymm hx₀' hb.2⟩, by
        rw [hcL x₀ hx₀ hx₀']; exact (hσ i h).2⟩ }

/-- The vertical segment `t ↦ (0, α + βt)`. -/
def vseg (α β : ℝ) (t : ℝ) : ℂ := ⟨0, α + β * t⟩

lemma vseg_eq (α β : ℝ) : vseg α β = fun t => ((α + β * t : ℝ) : ℂ) * Complex.I := by
  funext t; apply Complex.ext <;> simp [vseg]

lemma hasDerivAt_vseg (α β t : ℝ) : HasDerivAt (vseg α β) (β * Complex.I) t := by
  rw [vseg_eq]
  simpa using (((hasDerivAt_id t).const_mul β).const_add α).ofReal_comp.mul_const Complex.I

lemma contDiff_vseg (α β : ℝ) : ContDiff ℝ ∞ (vseg α β) := by
  rw [vseg_eq]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
    contDiff_const

lemma mem_vseg_image (α β t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {y : ℝ} (hy : α + β * t = y) :
    (⟨0, y⟩ : ℂ) ∈ vseg α β '' Icc 0 1 := ⟨t, ht, by rw [← hy]; rfl⟩

/-- `m` vertical arcs and no closed curves. -/
def vCurves {m : ℕ} (α β : Fin m → ℝ) (hβ : ∀ a, β a ≠ 0)
    (hdisj : Pairwise fun a b =>
      Disjoint (vseg (α a) (β a) '' Icc 0 1) (vseg (α b) (β b) '' Icc 0 1)) : CurveSystem where
  m := m
  l := 0
  curve := Sum.elim (fun a => vseg (α a) (β a)) fun c => c.elim0
  smooth := by rintro (a | c); exacts [contDiff_vseg _ _, c.elim0]
  regular := by
    rintro (a | c) t
    · rw [Sum.elim_inl, (hasDerivAt_vseg _ _ t).deriv]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hβ a)) Complex.I_ne_zero
    · exact c.elim0
  injOn_arc := fun a t _ t' _ h => mul_left_cancel₀ (hβ a)
    (by have h' : α a + β a * t = α a + β a * t' := congrArg Complex.im h; linarith)
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := by
    rintro (a | c) (b | d) h
    · exact hdisj fun e => h (congrArg Sum.inl e)
    all_goals first | exact c.elim0 | exact d.elim0

lemma vCurves_support_re {m : ℕ} {α β : Fin m → ℝ} {hβ hdisj} {z : ℂ}
    (hz : z ∈ (vCurves α β hβ hdisj).support) : z.re = 0 := by
  obtain ⟨s, hs⟩ := mem_iUnion.1 hz
  rcases s with a | c
  · obtain ⟨t, -, rfl⟩ := hs; rfl
  · exact c.elim0

lemma vCurves_endpoint {m : ℕ} {α β : Fin m → ℝ} {hβ hdisj} (a : Fin m) (b : Bool) :
    (vCurves α β hβ hdisj).endpoint (a, b) = ⟨0, α a + β a * bif b then 1 else 0⟩ := rfl

lemma deriv_vCurves {m : ℕ} {α β : Fin m → ℝ} {hβ hdisj} (a : Fin m) (t : ℝ) :
    deriv ((vCurves α β hβ hdisj).curve (.inl a)) t = β a * Complex.I :=
  (hasDerivAt_vseg _ _ t).deriv

lemma transversal_refl {y β : ℝ} (hy : y ≠ 0) (hβ : β ≠ 0) :
    (starRingEnd ℂ ((Homeomorph.refl ℂ).symm ⟨0, y⟩) *
      fderiv ℝ (Homeomorph.refl ℂ).symm ⟨0, y⟩ (β * Complex.I)).re ≠ 0 := by
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ).symm) ⟨0, y⟩ = ContinuousLinearMap.id ℝ ℂ := fderiv_id
  rw [h]
  simpa using mul_ne_zero hy hβ

/-- The vertical diameter from `-i` to `i`. -/
abbrev diamCurves : CurveSystem :=
  vCurves (fun _ : Fin 1 => -1) (fun _ => 2) (fun _ => two_ne_zero)
    fun a b h => absurd (Subsingleton.elim a b) h

/-- The disc-free `1`-tangle diagram: marks `±i`, joined by the vertical diameter. -/
def diamDiagram : PlanarDiagram where
  n := 0
  chart := fun _ => Homeomorph.refl ℂ
  chart_diffeo := fun _ => isOrientedDiffeo_refl
  chart_zero := rfl
  inside := fun i => i.elim0
  disjoint := fun i => i.elim0
  colour := fun _ => 1
  marks := fun _ => {⟨0, -1⟩, ⟨0, 1⟩}
  card_marks := fun _ => by
    rw [Finset.card_pair (by simp [Complex.ext_iff]; norm_num)]
  marks_sub := fun _ z hz => by
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hz
    refine ⟨z, ?_, rfl⟩
    rw [mem_sphere_iff_sq _ _ zero_le_one]
    rcases hz with rfl | rfl <;> norm_num
  curves := diamCurves
  interior := by
    rintro z ⟨hz, hne⟩
    obtain ⟨s, hs⟩ := mem_iUnion.1 hz
    rcases s with a | c
    · obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hs
      refine ⟨?_, by simp⟩
      rw [mem_ball_iff_sq _ _ zero_le_one]
      rcases ht0.eq_or_lt with rfl | ht0
      · exact absurd ⟨(a, false), rfl⟩ hne
      rcases ht1.eq_or_lt with rfl | ht1
      · exact absurd ⟨(a, true), rfl⟩ hne
      show (0 - 0) ^ 2 + (-1 + 2 * t - 0) ^ 2 < 1 ^ 2
      nlinarith
    · exact c.elim0
  transversal := by
    rintro ⟨a, b⟩ i -
    have hd : deriv (diamCurves.curve (.inl a)) (bif b then 1 else 0) = (2 : ℝ) * Complex.I :=
      (hasDerivAt_vseg _ _ _).deriv
    have he : diamCurves.endpoint (a, b) = ⟨0, -1 + 2 * bif b then 1 else 0⟩ := rfl
    dsimp only
    rw [hd, he]
    exact transversal_refl (by cases b <;> norm_num) two_ne_zero
  ends := by
    have e : ∀ a b, diamCurves.endpoint (a, b) = ⟨0, -1 + 2 * bif b then 1 else 0⟩ :=
      fun _ _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ -
      refine ⟨0, ?_⟩
      show diamCurves.endpoint (a, b) ∈ _
      rw [e]
      cases b <;> norm_num
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
      have h' := congrArg Complex.im h
      rw [e, e] at h'
      have ha : a = a' := Fin.ext (by
        have := a.isLt; have := a'.isLt; change _ < 1 at *; omega)
      subst ha
      cases b <;> cases b' <;> first | rfl | (norm_num at h')
    · rintro p ⟨i, hp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨(⟨0, one_pos⟩, false), trivial, by rw [e]; norm_num⟩
      · exact ⟨(⟨0, one_pos⟩, true), trivial, by rw [e]; norm_num⟩

lemma diamDiagram_complement :
    diamDiagram.complement = ball 0 1 ∩ {z | z.re ≠ 0} := by
  ext z
  simp only [PlanarDiagram.complement, Set.mem_sdiff, mem_union, mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨hb, hn⟩
    refine ⟨hb, fun h0 => hn (Or.inl ?_)⟩
    have hb' := (mem_ball_iff_sq _ _ zero_le_one).1 hb
    simp only [Complex.zero_re, Complex.zero_im, sub_zero, h0] at hb'
    have hz : z = ⟨0, z.im⟩ := Complex.ext h0 rfl
    rw [hz]
    exact mem_iUnion.2 ⟨.inl ⟨0, one_pos⟩, mem_vseg_image (-1) 2 ((z.im + 1) / 2)
      ⟨by nlinarith, by nlinarith⟩ (by ring)⟩
  · rintro ⟨hb, h0⟩
    refine ⟨hb, ?_⟩
    rintro (h | ⟨i, -⟩)
    · exact h0 (vCurves_support_re (hβ := fun _ => two_ne_zero)
        (hdisj := fun a b h => absurd (Subsingleton.elim a b) h) h)
    · exact i.elim0

/-- The left open semicircle is preconnected (the graph of `y ↦ -√(1 - y²)` on `(-1, 1)`). -/
lemma isPreconnected_leftArc : IsPreconnected (sphere (0 : ℂ) 1 ∩ {z | z.re < 0}) := by
  have h : sphere (0 : ℂ) 1 ∩ {z | z.re < 0} =
      (fun y : ℝ => (⟨-Real.sqrt (1 - y ^ 2), y⟩ : ℂ)) '' Ioo (-1) 1 := by
    ext z
    rw [mem_inter_iff, mem_sphere_iff_sq _ _ zero_le_one]
    simp only [Complex.zero_re, Complex.zero_im, sub_zero, one_pow, Set.mem_ofPred_eq,
      mem_image, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      have hr : 0 < z.re ^ 2 := by nlinarith
      have him := abs_lt.1 ((sq_lt_one_iff_abs_lt_one z.im).1 (by linarith))
      refine ⟨z.im, him, Complex.ext ?_ rfl⟩
      show -Real.sqrt (1 - z.im ^ 2) = z.re
      rw [show 1 - z.im ^ 2 = (-z.re) ^ 2 by linarith, Real.sqrt_sq (by linarith)]; ring
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      have hs : 0 < 1 - y ^ 2 := by nlinarith
      refine ⟨?_, ?_⟩
      · show (-Real.sqrt (1 - y ^ 2)) ^ 2 + y ^ 2 = 1
        rw [neg_sq, Real.sq_sqrt hs.le]; ring
      · show -Real.sqrt (1 - y ^ 2) < 0
        exact neg_neg_of_pos (Real.sqrt_pos.2 hs)
  have hc : Continuous fun y : ℝ => (⟨-Real.sqrt (1 - y ^ 2), y⟩ : ℂ) := by
    have e : (fun y : ℝ => (⟨-Real.sqrt (1 - y ^ 2), y⟩ : ℂ)) =
        fun y : ℝ => ((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      funext y; apply Complex.ext <;> simp
    rw [e]; fun_prop
  rw [h]
  exact isPreconnected_Ioo.image _ hc.continuousOn

lemma diam_arc_eq : Homeomorph.refl ℂ '' sphere 0 1 \ ↑({⟨0, -1⟩, ⟨0, 1⟩} : Finset ℂ) =
    sphere 0 1 ∩ {z | z.re ≠ 0} := by
  rw [show ⇑(Homeomorph.refl ℂ) = id from rfl, image_id]
  ext z
  rw [Set.mem_sdiff, mem_inter_iff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff]
  show _ ∧ _ ↔ _ ∧ z.re ≠ 0
  refine and_congr_right fun hz => ?_
  rw [mem_sphere_iff_sq _ _ zero_le_one] at hz
  simp only [Complex.zero_re, Complex.zero_im, sub_zero, one_pow] at hz
  constructor
  · intro h h0
    have h1 : (z.im - 1) * (z.im + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact h (Or.inr (Complex.ext h0 (by linarith : z.im = 1)))
    · exact h (Or.inl (Complex.ext h0 (by linarith : z.im = -1)))
  · intro h
    rintro (rfl | rfl) <;> simp at h

/-- The left semicircle is the component of `-1` in the circle minus `±i`. -/
lemma cc_leftArc : connectedComponentIn (sphere (0 : ℂ) 1 \ ↑({⟨0, -1⟩, ⟨0, 1⟩} : Finset ℂ)) (-1) =
    sphere 0 1 ∩ {z | z.re < 0} := by
  have e : sphere (0 : ℂ) 1 \ ↑({⟨0, -1⟩, ⟨0, 1⟩} : Finset ℂ) = sphere 0 1 ∩ {z | z.re ≠ 0} := by
    rw [← diam_arc_eq, show ⇑(Homeomorph.refl ℂ) = id from rfl, image_id]
  have hm : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 ∩ {z | z.re ≠ 0} := ⟨by simp, by simp⟩
  have eL : sphere (0 : ℂ) 1 ∩ {z | z.re < 0} =
      (sphere 0 1 ∩ {z | z.re ≠ 0}) ∩ {z | 0 < -z.re} := by
    ext z
    simp only [mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.ne⟩, by linarith⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, by linarith⟩
  rw [e, connectedComponentIn_eq_pos Complex.continuous_re.neg (fun z hz => neg_ne_zero.2 hz.2)
    (eL ▸ isPreconnected_leftArc) hm (by simp)]
  exact eL.symm

/-- The starred interval of the diameter tangle: the left semicircle is a component of the circle
minus `±i`. -/
lemma diam_star_cc : ∃ z ∈ diamDiagram.chart 0 '' sphere 0 1 \ ↑(diamDiagram.marks 0),
    sphere 0 1 ∩ {z | z.re < 0} =
      connectedComponentIn (diamDiagram.chart 0 '' sphere 0 1 \ ↑(diamDiagram.marks 0)) z := by
  have hm : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 \ ↑({⟨0, -1⟩, ⟨0, 1⟩} : Finset ℂ) :=
    ⟨by simp, by simp [Complex.ext_iff]⟩
  refine ⟨-1, ⟨⟨-1, hm.1, rfl⟩, hm.2⟩, ?_⟩
  show _ = connectedComponentIn (Homeomorph.refl ℂ '' sphere 0 1 \
    ↑({⟨0, -1⟩, ⟨0, 1⟩} : Finset ℂ)) (-1)
  rw [show ⇑(Homeomorph.refl ℂ) = id from rfl, image_id, cc_leftArc]

lemma diam_star_closure : sphere 0 1 ∩ {z | z.re < 0} ⊆
    closure (diamDiagram.complement ∩ {z | z.re < 0}) := by
  rintro z ⟨hz, hr⟩
  rw [mem_sphere_iff_sq _ _ zero_le_one] at hz
  simp only [Complex.zero_re, Complex.zero_im, sub_zero, one_pow] at hz
  refine mem_closure_of_ray z (-z) one_pos fun e ⟨he0, he1⟩ => ?_
  have h : z + (e : ℂ) * -z = ((1 - e : ℝ) : ℂ) * z := by push_cast; ring
  have hre : (((1 - e : ℝ) : ℂ) * z).re = (1 - e) * z.re := Complex.re_ofReal_mul _ _
  have him : (((1 - e : ℝ) : ℂ) * z).im = (1 - e) * z.im := Complex.im_ofReal_mul _ _
  have hneg : (1 - e) * z.re < 0 := mul_neg_of_pos_of_neg (by linarith) hr
  rw [h, diamDiagram_complement]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball_iff_sq _ _ zero_le_one]
    simp only [Complex.zero_re, Complex.zero_im, sub_zero, hre, him]
    have key : ((1 - e) * z.re) ^ 2 + ((1 - e) * z.im) ^ 2 = (1 - e) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hz, mul_one]
    nlinarith [key, mul_pos he0 (sub_pos.2 he1)]
  · show (((1 - e : ℝ) : ℂ) * z).re ≠ 0
    rw [hre]; exact hneg.ne
  · show (((1 - e : ℝ) : ℂ) * z).re < 0
    rw [hre]; exact hneg

/-- The disc-free `1`-tangle: the vertical diameter, black on the right. -/
def diamTangle : PlanarTangle :=
  twoSided diamDiagram
    (fun z hz => by rw [diamDiagram_complement] at hz; exact hz.2)
    (by
      rw [diamDiagram_complement, inter_assoc,
        show {z : ℂ | z.re ≠ 0} ∩ {z | z.re < 0} = {z | z.re < 0} by ext; simp; intro h; linarith]
      exact ((convex_ball 0 1).inter (convex_halfSpace_re_lt 0)).isPreconnected)
    (by
      rw [diamDiagram_complement, inter_assoc,
        show {z : ℂ | z.re ≠ 0} ∩ {z | 0 < z.re} = {z | 0 < z.re} by ext; simp; intro h; linarith]
      exact ((convex_ball 0 1).inter (convex_halfSpace_re_gt 0)).isPreconnected)
    (-1 / 2) (by rw [diamDiagram_complement]; norm_num) (by norm_num)
    (fun _ => sphere 0 1 ∩ {z | z.re < 0}) (fun _ _ => ⟨diam_star_cc, diam_star_closure⟩)

lemma diamTangle_n : diamTangle.diagram.n = 0 := rfl

lemma diamTangle_l : diamTangle.diagram.curves.l = 0 := rfl

lemma diamTangle_curves : diamTangle.diagram.curves = diamCurves := rfl

lemma deriv_of_eq_diamCurves (C : CurveSystem) (hC : C = diamCurves) (a : Fin C.m) (t : ℝ) :
    deriv (C.curve (.inl a)) t = (2 : ℝ) * Complex.I := by
  subst hC
  exact (hasDerivAt_vseg (-1) 2 t).deriv

/-- The horizontal segment `t ↦ -1 + 2t` from `-1` to `1`. -/
def hseg (t : ℝ) : ℂ := ((-1 + 2 * t : ℝ) : ℂ)

lemma hasDerivAt_hseg (t : ℝ) : HasDerivAt hseg (2 : ℂ) t := by
  have h : HasDerivAt (fun t : ℝ => -1 + 2 * t) (2 : ℝ) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (-1)
  unfold hseg
  convert h.ofReal_comp using 1
  norm_num

lemma contDiff_hseg : ContDiff ℝ ∞ hseg :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

/-- The horizontal diameter from `-1` to `1`, as a one-arc curve system. -/
def hCurves : CurveSystem where
  m := 1
  l := 0
  curve := Sum.elim (fun _ => hseg) fun c => c.elim0
  smooth := by rintro (a | c); exacts [contDiff_hseg, c.elim0]
  regular := by
    rintro (a | c) t
    · rw [Sum.elim_inl, (hasDerivAt_hseg t).deriv]; exact two_ne_zero
    · exact c.elim0
  injOn_arc := fun _ t _ t' _ h => by
    have h' : -1 + 2 * t = -1 + 2 * t' := Complex.ofReal_injective h
    linarith
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := by
    rintro (a | c) (b | d) h
    · exact absurd (congrArg Sum.inl (Subsingleton.elim a b)) h
    all_goals first | exact c.elim0 | exact d.elim0

lemma hCurves_support_im {z : ℂ} (hz : z ∈ hCurves.support) : z.im = 0 := by
  obtain ⟨s, hs⟩ := mem_iUnion.1 hz
  rcases s with a | c
  · obtain ⟨t, -, rfl⟩ := hs
    show (hseg t).im = 0
    simp [hseg]
  · exact c.elim0

/-- The horizontal diameter of the diameter tangle, a distinguished curve crossing its string
once, at the centre, transversally (Jones §2.11: the crossing becomes a `2`-box of the honest
tangle). See more: jones-planar-algebras-i, §2.11, unnumbered, prose, pdf p. 54.
Catalogue: qt-def-distinguished-curve-in-a-labelled-tangle. -/
def diamCross : diamTangle.DistinguishedCurves where
  curves := hCurves
  ends := by
    rintro ⟨a, b⟩
    have e : hCurves.endpoint (a, b) = ((-1 + 2 * bif b then 1 else 0 : ℝ) : ℂ) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · cases b <;> norm_num
    · rw [show diamTangle.diagram.marks 0 = {⟨0, -1⟩, ⟨0, 1⟩} from rfl]
      cases b <;> simp [Complex.ext_iff]
  interior := by
    rintro z ⟨hz, hne⟩
    obtain ⟨s, hs⟩ := mem_iUnion.1 hz
    rcases s with a | c
    · obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hs
      refine ⟨?_, ?_⟩
      swap
      · simp only [mem_iUnion, not_exists]
        exact fun i => (Fin.cast diamTangle_n i).elim0
      rw [mem_ball_iff_sq _ _ zero_le_one]
      rcases ht0.eq_or_lt with rfl | ht0
      · exact absurd ⟨(a, false), rfl⟩ hne
      rcases ht1.eq_or_lt with rfl | ht1
      · exact absurd ⟨(a, true), rfl⟩ hne
      show (-1 + 2 * t - 0) ^ 2 + (0 - 0) ^ 2 < 1 ^ 2
      nlinarith
    · exact c.elim0
  finite := by
    refine (Set.finite_singleton (0 : ℂ)).subset fun z ⟨h1, h2⟩ => ?_
    rw [diamTangle_curves] at h2
    have hre : z.re = 0 := vCurves_support_re h2
    exact Complex.ext hre (hCurves_support_im h1)
  transversal := by
    rintro (a | c) (a' | c') t t' - - -
    · have h1 : deriv (hCurves.curve (.inl a)) t = 2 := (hasDerivAt_hseg t).deriv
      have h2 := deriv_of_eq_diamCurves _ diamTangle_curves a' t'
      rw [h1, h2]
      norm_num
    all_goals first | exact c.elim0 | exact (Fin.cast diamTangle_l c').elim0

end QT.Witnesses.Skein.Planar.PrincipalGraph
