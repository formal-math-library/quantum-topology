/-
The five ribbons of the middle of the picture of the S-move as graphs over the height.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.MiddleLanes
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.RisingGraph
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabData
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Slabs

/-!
# The middle of the picture

Between the levels `1/4` and `1/2` the six curves are the five graphs of the places over the
logarithm of the distance: the straight ribbon is two curves meeting at the seam.  The graphs are
layered, and near both levels in the plane and ordered.

## Main definitions

* `BordismPresentation.ModularFunctor.middleGraph`: the five graphs.

## Main results

* `BordismPresentation.ModularFunctor.exists_middleData`: the data of the middle and the figures.
* `BordismPresentation.ModularFunctor.middleGraph_link_slabLeg`, `middleGraph_link_slabColeg`,
  `middleGraph_link_zero`: near the crossings the curves are the graphs.
-/

open CategoryTheory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C]

/-- The five ribbons of the middle as graphs over the height of the slab. -/
def middleGraph (i : Fin 5) (t : ℝ) : ℝ × ℝ :=
  (1 / 2 + slabShrink (middlePlace i (levelLog t)).1,
    1 / 2 + slabShrink (middlePlace i (levelLog t)).2)

section Lane

variable {i : Fin 5} {U : Set ℝ} {g ν : ℝ → ℝ × ℝ × ℝ}

theorem IsMiddleLane.graph (h : IsMiddleLane i U g ν) {s : ℝ} (hs : s ∈ U) :
    middleGraph i (g s).2.2 = ((g s).1, (g s).2.1) := by
  have e := h.place s hs
  exact Prod.ext (congrArg (fun q : ℝ × ℝ × ℝ => q.1) e).symm
    (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) e).symm

theorem IsMiddleLane.link (h : IsMiddleLane i U g ν) {c : ℝ} (hc : c ∈ U) :
    ∀ᶠ u in 𝓝 c, middleGraph i (g u).2.2 = ((g u).1, (g u).2.1) :=
  (h.isOpen.eventually_mem hc).mono fun _ hu => h.graph hu

/-- **A lane between the levels is a graph**, framed by `(1, w, 0)`, with `w = 0` off the band of
the crossings. -/
theorem IsMiddleLane.exists_graph (C : Type u) [Category.{v} C] (h : IsMiddleLane i U g ν)
    {c d : ℝ} (hc : c ∈ U) (hd : d ∈ U) (hTc : (g c).2.2 = 1 / 4) (hTd : (g d).2.2 = 1 / 2) :
    ∃ η > (0 : ℝ), ∃ w : ℝ → ℝ,
      (∀ t ∈ Ioo (1 / 4 - η) (1 / 2 + η), ContDiffAt ℝ ∞ (middleGraph i) t ∧
        ContDiffAt ℝ ∞ w t) ∧
      (∀ t ∈ Ioo (1 / 4 - η) (1 / 2 + η), levelLog t ≤ crossingHeight - 1 / 10 ∨
        crossingHeight + 1 / 10 ≤ levelLog t → w t = 0) ∧
      ∀ (σ : ℝ) (X : C), curveFigureOn (Icc c d) g ν σ X =
        curveFigureOn (Icc (1 / 4) (1 / 2))
          (fun t => ((middleGraph i t).1, (middleGraph i t).2, t)) (fun t => (1, w t, 0)) σ X := by
  set T : ℝ → ℝ := fun s => (g s).2.2
  have hgd : ∀ s ∈ U, DifferentiableAt ℝ g s := fun s hs =>
    (h.smooth s hs).1.differentiableAt (by simp)
  have hTc' : ContinuousOn T U := fun s hs =>
    (hgd s hs).continuousAt.snd.snd.continuousWithinAt
  have hm : StrictMonoOn T U := strictMonoOn_of_deriv_pos h.ordConnected.convex hTc' fun s hs => by
    have := h.rises s (interior_subset hs)
    rwa [(TangleB.hasDerivAt_coords (hgd s (interior_subset hs)).hasDerivAt).2.2.deriv]
  obtain ⟨e₁, he₁, hball₁⟩ := Metric.isOpen_iff.1 h.isOpen c hc
  obtain ⟨e₂, he₂, hball₂⟩ := Metric.isOpen_iff.1 h.isOpen d hd
  have ha' : c - e₁ / 2 ∈ U := hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith)
  have hb' : d + e₂ / 2 ∈ U := hball₂ (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  have hcd : c < d := (hm.lt_iff_lt hc hd).1 (by simp only [T, hTc, hTd]; norm_num)
  set a := c - e₁ / 2 with ha
  set b := d + e₂ / 2 with hb
  have hac : a < c := by rw [ha]; linarith
  have hdb : d < b := by rw [hb]; linarith
  have hsub : Icc a b ⊆ U := h.ordConnected.out ha' hb'
  obtain ⟨η', hη', p, w, hp, hw, hlink, hflat, hfig⟩ := exists_heightGraph (C := C)
    (by linarith : a < b) h.isOpen hsub (fun s hs => (h.smooth s hs).1.contDiffWithinAt)
    (fun s hs => (h.smooth s hs).2.contDiffWithinAt) (fun s hs => h.rises s (hsub hs))
    fun s hs => h.front s (hsub hs)
  set η := min (1 / 4 - T a) (T b - 1 / 2) with hη
  have hTa : T a < 1 / 4 := hTc ▸ hm ha' hc hac
  have hTb : 1 / 2 < T b := hTd ▸ hm hd hb' hdb
  have hsurj : ∀ t ∈ Ioo (1 / 4 - η) (1 / 2 + η), ∃ s ∈ Icc a b, T s = t := fun t ht =>
    intermediate_value_Icc (by linarith : a ≤ b) (hTc'.mono hsub)
      ⟨by linarith [ht.1, min_le_left (1 / 4 - T a) (T b - 1 / 2)],
        by linarith [ht.2, min_le_right (1 / 4 - T a) (T b - 1 / 2)]⟩
  have hpeq : EqOn p (middleGraph i) (Ioo (1 / 4 - η) (1 / 2 + η)) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := hsurj t ht
    rw [(hlink s hs).self_of_nhds, h.graph (hsub hs)]
  have hrange : Ioo (1 / 4 - η) (1 / 2 + η) ⊆ Ioo (T a - η') (T b + η') := fun t ht =>
    ⟨by linarith [ht.1, min_le_left (1 / 4 - T a) (T b - 1 / 2)],
      by linarith [ht.2, min_le_right (1 / 4 - T a) (T b - 1 / 2)]⟩
  refine ⟨η, lt_min (by linarith) (by linarith), w, fun t ht => ⟨?_, ?_⟩, fun t ht hband => ?_,
    fun σ X => ?_⟩
  · exact (hp.contDiffAt (isOpen_Ioo.mem_nhds (hrange ht))).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem ht).mono fun _ hr => (hpeq hr).symm)
  · exact hw.contDiffAt (isOpen_Ioo.mem_nhds (hrange ht))
  · obtain ⟨s, hs, rfl⟩ := hsurj t ht
    exact hflat s hs (h.upright s (hsub hs) hband)
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hI : Icc (1 / 4 : ℝ) (1 / 2) ⊆ Ioo (1 / 4 - η) (1 / 2 + η) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  have hG : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2),
      ((p t).1, (p t).2, t) = ((middleGraph i t).1, (middleGraph i t).2, t) ∧
        deriv (fun t => ((p t).1, (p t).2, t)) t =
          deriv (fun t => ((middleGraph i t).1, (middleGraph i t).2, t)) t := fun t ht =>
    ⟨by rw [hpeq (hI ht)], Filter.EventuallyEq.deriv_eq
      ((isOpen_Ioo.eventually_mem (hI ht)).mono fun r hr => by simp only [hpeq hr])⟩
  have hcd' : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hlev : ∀ s ∈ Icc a b, T s ∈ Icc (1 / 4 : ℝ) (1 / 2) ↔ s ∈ Icc c d := fun s hs => by
    rw [← hTc, ← hTd]
    exact and_congr (hm.le_iff_le hc (hsub hs)) (hm.le_iff_le (hsub hs) hd)
  have key := hfig σ X
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    have hz : (g s, (x * σ) • deriv g s, y • ν s + e • deriv g s, X) ∈
        (curveFigureOn (Icc a b) g ν σ X).1 := ⟨s, hcd' hs, x, hx, y, hy, e, rfl⟩
    rw [key] at hz
    obtain ⟨t, -, x', hx', y', hy', e', hze⟩ := hz
    have et : T s = t := congrArg (fun q => q.1.2.2) hze
    have ht : t ∈ Icc (1 / 4 : ℝ) (1 / 2) := et ▸ (hlev s (hcd' hs)).2 hs
    exact ⟨t, ht, x', hx', y', hy', e', by simp only [hze, (hG t ht).1, (hG t ht).2]⟩
  · rintro ⟨t, ht, x, hx, y, hy, e, rfl⟩
    have ht' : t ∈ Icc (T a) (T b) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hz : (((middleGraph i t).1, (middleGraph i t).2, t),
        (x * σ) • deriv (fun t => ((middleGraph i t).1, (middleGraph i t).2, t)) t,
        y • ((1, w t, 0) : ℝ × ℝ × ℝ) +
          e • deriv (fun t => ((middleGraph i t).1, (middleGraph i t).2, t)) t, X) ∈
        (curveFigureOn (Icc a b) g ν σ X).1 := by
      rw [key]
      exact ⟨t, ht', x, hx, y, hy, e, by simp only [(hG t ht).1, (hG t ht).2]⟩
    obtain ⟨s, hs, x', hx', y', hy', e', hze⟩ := hz
    have et : t = T s := congrArg (fun q => q.1.2.2) hze
    exact ⟨s, (hlev s hs).1 (et ▸ ht), x', hx', y', hy', e', hze⟩

end Lane

section Straight

/-- The straight ribbon keeps its place. -/
theorem middleGraph_zero (t : ℝ) : middleGraph 0 t = middleGraph 0 0 := by
  simp only [middleGraph, middlePlace_zero]

theorem contDiff_middleGraph_zero : ContDiff ℝ ∞ (middleGraph 0) := by
  rw [show middleGraph 0 = fun _ => middleGraph 0 0 from funext middleGraph_zero]
  exact contDiff_const

/-- A ribbon at the place of `V` is the vertical one over its heights. -/
theorem straight_figure {a b : ℝ} (hab : a ≤ b) {g ν : ℝ → ℝ × ℝ × ℝ} {L : ℝ → ℝ}
    (h : ∀ s ∈ Icc a b, (∀ᶠ r in 𝓝 s, g r = slabPlace (L r) (middlePlace 0 0)) ∧
      ∃ V, HasDerivAt g V s ∧ 0 < V.2.2 ∧
        ∃ k > (0 : ℝ), ∃ m : ℝ, ν s = k • (1, 0, 0) + m • (0, 0, 1)) (σ : ℝ) (X : C) :
    curveFigureOn (Icc a b) g ν σ X = curveFigureOn (Icc (g a).2.2 (g b).2.2)
      (fun t => ((middleGraph 0 t).1, (middleGraph 0 t).2, t)) (fun _ => (1, 0, 0)) σ X := by
  set G : ℝ → ℝ × ℝ × ℝ := fun t => ((middleGraph 0 t).1, (middleGraph 0 t).2, t)
  have hG : ∀ t, HasDerivAt G (0, 0, 1) t := fun t => by
    rw [show G = fun t => ((middleGraph 0 0).1, (middleGraph 0 0).2, t) from
      funext fun t => by simp only [G, middleGraph_zero t]]
    exact (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))
  refine curveFigureOn_eq_of_forwards (φ := fun s => (g s).2.2) hab (fun s hs => ?_)
    (fun t _ => (hG t).differentiableAt) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) σ X
  · obtain ⟨-, V, hV, -⟩ := h s hs
    exact hV.continuousAt.snd.snd.continuousWithinAt
  · obtain ⟨-, V, hV, hV3, -⟩ := h s hs
    obtain ⟨-, -, h3⟩ := TangleB.hasDerivAt_coords hV
    exact ⟨h3.differentiableAt, by rwa [h3.deriv]⟩
  · filter_upwards [(h s hs).1] with r hr
    simp only [Function.comp_apply, G, hr, middleGraph, slabPlace, middlePlace_zero]
  · obtain ⟨-, -, -, -, k, hk, m, hν⟩ := h s hs
    exact ⟨k, hk, m, by rw [hν, (hG _).deriv]⟩

/-- At the seam both halves of the straight ribbon are at one level. -/
theorem straight_seam_level :
    (slabLeg 0 2).2.2 = 5 / 8 * (crossingHeight + 1 / 4) ∧
      (slabColeg 0 (-1)).2.2 = 5 / 8 * (crossingHeight + 1 / 4) := by
  obtain ⟨e1, e2⟩ := sphereLog_hopf_zero_seam
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hm : crossingHeight ∈ Icc (-(7 / 100)) (1 : ℝ) := by
    rw [crossingHeight]
    exact ⟨by linarith, by linarith⟩
  constructor
  · rw [slabLeg, slabCoord_hopfLeg_zero_middle (by norm_num) (by rw [e1]; exact hm), e1]
    rfl
  · rw [slabColeg, slabCoord_hopfColeg_zero_middle (by norm_num) (by rw [e2]; exact hm), e2]
    rfl

/-- **The straight ribbon between the levels**: the two halves make one vertical ribbon. -/
theorem straight_figure_eq {c d : ℝ} (hc : c ∈ Icc (7 / 12 : ℝ) 2)
    (hTc : (slabLeg 0 c).2.2 = 1 / 4) (hd : d ∈ Ioc (-1 : ℝ) (1 / 3))
    (hTd : (slabColeg 0 d).2.2 = 1 / 2) (σ : ℝ) (X : C) :
    curveFigureOn (Icc c 2) (slabLeg 0) (slabLegFraming 0) σ X ⊔
        curveFigureOn (Ioc (-1) d) (slabColeg 0) (slabColegFraming 0) σ X =
      curveFigureOn (Icc (1 / 4) (1 / 2))
        (fun t => ((middleGraph 0 t).1, (middleGraph 0 t).2, t)) (fun _ => (1, 0, 0)) σ X := by
  obtain ⟨s1, s2⟩ := straight_seam_level
  have hlo := straight_figure hc.2 (slabLeg_zero_middle hc hTc).2 σ X
  have hhi := straight_figure hd.1.le (slabColeg_zero_middle hd hTd) σ X
  rw [hTc, s1] at hlo
  rw [hTd, s2] at hhi
  have hM : 5 / 8 * (crossingHeight + 1 / 4) ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
    rw [crossingHeight]
    exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
  rw [← Icc_union_Icc_eq_Icc hM.1 hM.2, curveFigureOn_union, ← hlo, ← hhi]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro (hz | ⟨s, hs, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨s, Ioc_subset_Icc_self hs, hz⟩
  · rintro (hz | ⟨s, hs, hz⟩)
    · exact Or.inl hz
    · rcases hs.1.lt_or_eq with hs1 | rfl
      · exact Or.inr ⟨s, ⟨hs1, hs.2⟩, hz⟩
      · left
        have hz' : z ∈ (curveFigureOn (Icc (-1) d) (slabColeg 0) (slabColegFraming 0) σ X).1 :=
          ⟨_, hs, hz⟩
        rw [hhi] at hz'
        obtain ⟨t, -, x, hx, y, hy, e, rfl⟩ := hz'
        rw [hlo]
        obtain ⟨x', -, y', -, e', hze⟩ := hz
        have et : t = (slabColeg 0 (-1)).2.2 := congrArg (fun q => q.1.2.2) hze
        exact ⟨t, ⟨by rw [et, s2]; exact hM.1, by rw [et, s2]⟩, x, hx, y, hy, e, rfl⟩

end Straight

section Bounds

/-- Off the south of the directions the slopes are less than `4`. -/
theorem abs_slopes_le {x y z : ℝ} (hy : y ≤ 0) (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    |frontSlope x y z| ≤ 4 ∧ |slabSlope y z| ≤ 4 := by
  have h2 : 141 / 100 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2' : √2 ≤ 142 / 100 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hz1 : |z| ≤ 1 := (sq_le_one_iff_abs_le_one z).1 (by nlinarith)
  have hx1 : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).1 (by nlinarith)
  obtain ⟨za, zb⟩ := abs_le.1 hz1
  obtain ⟨xa, xb⟩ := abs_le.1 hx1
  have hd : 41 / 100 ≤ √2 - y - z := by linarith
  have hzy : |z - y| ≤ 142 / 100 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z + y)])
    (by norm_num)
  rw [frontSlope, slabSlope, abs_div, abs_div, abs_of_pos (show 0 < √2 - y - z by linarith),
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), div_le_iff₀ (by linarith),
    div_le_iff₀ (by linarith)]
  exact ⟨by nlinarith [abs_nonneg x], by linarith⟩

theorem abs_middlePlace_le {h : ℝ} (hh : h ∈ Icc (7 / 50 : ℝ) (14 / 25)) (i : Fin 5) :
    |(middlePlace i h).1| ≤ 4 ∧ |(middlePlace i h).2| ≤ 4 := by
  obtain ⟨⟨-, -, ha⟩, -, -, hb⟩ := depth_spec hh
  have he := Real.exp_pos h
  have first : ∀ σ : ℝ, σ ^ 2 = 1 → |(firstPlace σ h).1| ≤ 4 ∧ |(firstPlace σ h).2| ≤ 4 :=
    fun σ hσ => by
    refine abs_slopes_le (neg_nonpos.2 (by positivity)) (le_of_eq ?_)
    linear_combination (σ * firstDepth h) ^ 2 *
      Real.sin_sq_add_cos_sq (Real.pi / 2 * crossingTurn h (-(Real.exp h / 2))) +
        firstDepth h ^ 2 * hσ + ha
  have second : ∀ σ : ℝ, σ ^ 2 = 1 → |(secondPlace σ h).1| ≤ 4 ∧ |(secondPlace σ h).2| ≤ 4 :=
    fun σ hσ => by
    refine abs_slopes_le (neg_nonpos.2 (by positivity)) (le_of_eq ?_)
    linear_combination (σ * secondDepth h) ^ 2 *
      Real.sin_sq_add_cos_sq (Real.pi / 2 * crossingTurn h (-(1 / Real.exp h))) +
        secondDepth h ^ 2 * hσ + hb
  fin_cases i
  · show |(0 : ℝ)| ≤ 4 ∧ |slabSlope 1 0| ≤ 4
    have h2 : 141 / 100 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    refine ⟨by norm_num, ?_⟩
    rw [slabSlope, abs_div, abs_of_pos (show 0 < √2 - 1 - 0 by linarith),
      div_le_iff₀ (by linarith)]
    norm_num
    linarith
  · exact first (-1) (by norm_num)
  · exact second (-1) (by norm_num)
  · exact second 1 (by norm_num)
  · exact first 1 (by norm_num)

theorem middleGraph_mem {t : ℝ} (ht : levelLog t ∈ Icc (7 / 50 : ℝ) (14 / 25)) (i : Fin 5) :
    middleGraph i t ∈ openSquare := by
  obtain ⟨h1, h2⟩ := abs_middlePlace_le ht i
  obtain ⟨a1, a2⟩ := abs_lt.1 (abs_slabShrink_lt h1)
  obtain ⟨b1, b2⟩ := abs_lt.1 (abs_slabShrink_lt h2)
  simp only [openSquare, middleGraph, mem_prod, mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem middleGraph_layered {t : ℝ} (ht : levelLog t ∈ Icc (7 / 50 : ℝ) (14 / 25)) {i j : Fin 5}
    (hij : i < j) (he : (middleGraph i t).2 = (middleGraph j t).2) :
    (middleGraph j t).1 < (middleGraph i t).1 :=
  add_lt_add_of_le_of_lt le_rfl (strictMono_slabShrink (middlePlace_layered ht hij
    (strictMono_slabShrink.injective (add_left_cancel he))))

theorem middleGraph_plane {t : ℝ} (i : Fin 5) (h : (middlePlace i (levelLog t)).1 = 0) :
    (middleGraph i t).1 = 1 / 2 := by
  simp [middleGraph, h, slabShrink]

end Bounds

section Data

/-- The straight ribbon near its two crossings. -/
theorem middleGraph_link_zero {c d : ℝ} (hc : c ∈ Icc (7 / 12 : ℝ) 2)
    (hTc : (slabLeg 0 c).2.2 = 1 / 4) (hd : d ∈ Ioc (-1 : ℝ) (1 / 3))
    (hTd : (slabColeg 0 d).2.2 = 1 / 2) :
    (∀ᶠ u in 𝓝 c, middleGraph 0 (slabLeg 0 u).2.2 = ((slabLeg 0 u).1, (slabLeg 0 u).2.1)) ∧
      ∀ᶠ u in 𝓝 d,
        middleGraph 0 (slabColeg 0 u).2.2 = ((slabColeg 0 u).1, (slabColeg 0 u).2.1) :=
  ⟨((slabLeg_zero_middle hc hTc).2 c (left_mem_Icc.2 hc.2)).1.mono fun u hu => by
      simp only [hu, middleGraph, slabPlace, middlePlace_zero],
    ((slabColeg_zero_middle hd hTd) d (right_mem_Icc.2 hd.1.le)).1.mono fun u hu => by
      simp only [hu, middleGraph, slabPlace, middlePlace_zero]⟩

/-- A leg to the hole `1` or `2` near a crossing of a middle level. -/
theorem middleGraph_link_slabLeg {k : ℕ} (hk : k = 1 ∨ k = 2) {t : ℝ}
    (ht : t ∈ Ico (7 / 12 : ℝ) 2) (h : (slabLeg k t).2.2 ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    ∀ᶠ u in 𝓝 t, middleGraph (if k = 1 then 1 else 4) (slabLeg k u).2.2 =
      ((slabLeg k u).1, (slabLeg k u).2.1) :=
  (isMiddleLane_slabLeg hk).link (slabLeg_crossing ht h)

/-- A coleg from the hole `1` or `2` near a crossing of a middle level. -/
theorem middleGraph_link_slabColeg {k : ℕ} (hk : k = 1 ∨ k = 2) {t : ℝ}
    (ht : t ∈ Ioc (-1 : ℝ) (1 / 3)) (h : (slabColeg k t).2.2 ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    ∀ᶠ u in 𝓝 t, middleGraph (if k = 1 then 2 else 3) (slabColeg k u).2.2 =
      ((slabColeg k u).1, (slabColeg k u).2.1) :=
  (isMiddleLane_slabColeg hk).link (slabColeg_crossing ht h)

/-- **The middle of the picture.** For the parameters `c`, `d` at which the ribbons `V`, `X`, `Y`,
`Y'`, `X'` cross the levels `1/4`, `1/2` there are framings `(1, w, 0)` of the five graphs with
the data of the middle and the figures of the curves between the crossings. -/
theorem exists_middleData (C : Type u) [Category.{v} C] {c d : Fin 5 → ℝ}
    (hc₀ : c 0 ∈ Icc (7 / 12 : ℝ) 2 ∧ (slabLeg 0 (c 0)).2.2 = 1 / 4)
    (hd₀ : d 0 ∈ Ioc (-1 : ℝ) (1 / 3) ∧ (slabColeg 0 (d 0)).2.2 = 1 / 2)
    (hc₁ : c 1 ∈ Ico (7 / 12 : ℝ) 2 ∧ (slabLeg 1 (c 1)).2.2 = 1 / 4)
    (hd₁ : d 1 ∈ Ico (7 / 12 : ℝ) 2 ∧ (slabLeg 1 (d 1)).2.2 = 1 / 2)
    (hc₂ : c 2 ∈ Ioc (-1 : ℝ) (1 / 3) ∧ (slabColeg 1 (c 2)).2.2 = 1 / 4)
    (hd₂ : d 2 ∈ Ioc (-1 : ℝ) (1 / 3) ∧ (slabColeg 1 (d 2)).2.2 = 1 / 2)
    (hc₃ : c 3 ∈ Ioc (-1 : ℝ) (1 / 3) ∧ (slabColeg 2 (c 3)).2.2 = 1 / 4)
    (hd₃ : d 3 ∈ Ioc (-1 : ℝ) (1 / 3) ∧ (slabColeg 2 (d 3)).2.2 = 1 / 2)
    (hc₄ : c 4 ∈ Ico (7 / 12 : ℝ) 2 ∧ (slabLeg 2 (c 4)).2.2 = 1 / 4)
    (hd₄ : d 4 ∈ Ico (7 / 12 : ℝ) 2 ∧ (slabLeg 2 (d 4)).2.2 = 1 / 2) :
    ∃ (η : ℝ) (w : Fin 5 → ℝ → ℝ), IsMiddleData η middleGraph w ∧
      ∀ (σ : ℝ) (X : C),
        let G := fun i : Fin 5 => curveFigureOn (Icc (1 / 4) (1 / 2))
          (fun t => ((middleGraph i t).1, (middleGraph i t).2, t)) (fun t => (1, w i t, 0)) σ X
        curveFigureOn (Icc (c 0) 2) (slabLeg 0) (slabLegFraming 0) σ X ⊔
            curveFigureOn (Ioc (-1) (d 0)) (slabColeg 0) (slabColegFraming 0) σ X = G 0 ∧
          curveFigureOn (Icc (c 1) (d 1)) (slabLeg 1) (slabLegFraming 1) σ X = G 1 ∧
          curveFigureOn (Icc (c 2) (d 2)) (slabColeg 1) (slabColegFraming 1) σ X = G 2 ∧
          curveFigureOn (Icc (c 3) (d 3)) (slabColeg 2) (slabColegFraming 2) σ X = G 3 ∧
          curveFigureOn (Icc (c 4) (d 4)) (slabLeg 2) (slabLegFraming 2) σ X = G 4 := by
  have hq : (1 / 4 : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 2) := by norm_num
  have hh : (1 / 2 : ℝ) ∈ Icc (1 / 4 : ℝ) (1 / 2) := by norm_num
  obtain ⟨η₁, hη₁, w₁, hs₁, hf₁, hF₁⟩ := (isMiddleLane_slabLeg (Or.inl rfl)).exists_graph C
    (slabLeg_crossing hc₁.1 (hc₁.2.symm ▸ hq)) (slabLeg_crossing hd₁.1 (hd₁.2.symm ▸ hh))
    hc₁.2 hd₁.2
  obtain ⟨η₂, hη₂, w₂, hs₂, hf₂, hF₂⟩ := (isMiddleLane_slabColeg (Or.inl rfl)).exists_graph C
    (slabColeg_crossing hc₂.1 (hc₂.2.symm ▸ hq)) (slabColeg_crossing hd₂.1 (hd₂.2.symm ▸ hh))
    hc₂.2 hd₂.2
  obtain ⟨η₃, hη₃, w₃, hs₃, hf₃, hF₃⟩ := (isMiddleLane_slabColeg (Or.inr rfl)).exists_graph C
    (slabColeg_crossing hc₃.1 (hc₃.2.symm ▸ hq)) (slabColeg_crossing hd₃.1 (hd₃.2.symm ▸ hh))
    hc₃.2 hd₃.2
  obtain ⟨η₄, hη₄, w₄, hs₄, hf₄, hF₄⟩ := (isMiddleLane_slabLeg (Or.inr rfl)).exists_graph C
    (slabLeg_crossing hc₄.1 (hc₄.2.symm ▸ hq)) (slabLeg_crossing hd₄.1 (hd₄.2.symm ▸ hh))
    hc₄.2 hd₄.2
  simp only [if_true, show ¬((2 : ℕ) = 1) by norm_num, if_false] at hs₁ hs₂ hs₃ hs₄ hF₁ hF₂ hF₃ hF₄
  set η := min (1 / 200) (min (min η₁ η₂) (min η₃ η₄))
  have k0 : η ≤ 1 / 200 := min_le_left _ _
  have kk : η ≤ min (min η₁ η₂) (min η₃ η₄) := min_le_right _ _
  have k1 := le_trans kk ((min_le_left _ _).trans (min_le_left _ _))
  have k2 := le_trans kk ((min_le_left _ _).trans (min_le_right _ _))
  have k3 := le_trans kk ((min_le_right _ _).trans (min_le_left _ _))
  have k4 := le_trans kk ((min_le_right _ _).trans (min_le_right _ _))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄))
  have sub : ∀ η', η ≤ η' → Ioo (1 / 4 - η) (1 / 2 + η) ⊆ Ioo (1 / 4 - η') (1 / 2 + η') :=
    fun η' h => Ioo_subset_Ioo (by linarith) (by linarith)
  set w : Fin 5 → ℝ → ℝ := ![fun _ => 0, w₁, w₂, w₃, w₄] with hw
  have hwin : ∀ t ∈ Ioo (1 / 4 - η) (1 / 4 + η) ∪ Ioo (1 / 2 - η) (1 / 2 + η),
      t ∈ Ioo (1 / 4 - η) (1 / 2 + η) ∧
      (levelLog t ≤ crossingHeight - 1 / 10 ∨ crossingHeight + 1 / 10 ≤ levelLog t) ∧
      (levelLog t ∈ Icc (7 / 50 : ℝ) (6 / 25) ∨ levelLog t ∈ Icc (23 / 50 : ℝ) (14 / 25)) := by
    rintro t (ht | ht)
    · refine ⟨⟨ht.1, by linarith [ht.2]⟩, Or.inl ?_, Or.inl ?_⟩
      · rw [levelLog, crossingHeight]
        linarith [ht.2, Real.log_two_gt_d9]
      · rw [levelLog, mem_Icc]
        constructor <;> linarith [ht.1, ht.2]
    · refine ⟨⟨by linarith [ht.1], ht.2⟩, Or.inr ?_, Or.inr ?_⟩
      · rw [levelLog, crossingHeight]
        linarith [ht.1, Real.log_two_lt_d9]
      · rw [levelLog, mem_Icc]
        constructor <;> linarith [ht.1, ht.2]
  have hI : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), levelLog t ∈ Icc (7 / 50 : ℝ) (14 / 25) := fun t ht => by
    rw [levelLog, mem_Icc]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨η, w, ⟨⟨hη, by linarith⟩, fun i => ?_, fun i t ht => middleGraph_mem (hI t ht) i,
    fun t ht i j hij => middleGraph_layered (hI t ht) hij, fun i t ht => ⟨?_, ?_⟩,
    fun t ht i j hij => ?_, fun t ht i j hij => ?_⟩, fun σ X =>
    ⟨straight_figure_eq hc₀.1 hc₀.2 hd₀.1 hd₀.2 σ X, hF₁ σ X, hF₂ σ X, hF₃ σ X, hF₄ σ X⟩⟩
  · fin_cases i
    · exact ⟨contDiff_middleGraph_zero.contDiffOn, contDiffOn_const⟩
    · exact ⟨fun t ht => (hs₁ t (sub _ k1 ht)).1.contDiffWithinAt,
        fun t ht => (hs₁ t (sub _ k1 ht)).2.contDiffWithinAt⟩
    · exact ⟨fun t ht => (hs₂ t (sub _ k2 ht)).1.contDiffWithinAt,
        fun t ht => (hs₂ t (sub _ k2 ht)).2.contDiffWithinAt⟩
    · exact ⟨fun t ht => (hs₃ t (sub _ k3 ht)).1.contDiffWithinAt,
        fun t ht => (hs₃ t (sub _ k3 ht)).2.contDiffWithinAt⟩
    · exact ⟨fun t ht => (hs₄ t (sub _ k4 ht)).1.contDiffWithinAt,
        fun t ht => (hs₄ t (sub _ k4 ht)).2.contDiffWithinAt⟩
  · rcases (hwin t ht).2.2 with h | h
    · exact middleGraph_plane i ((middlePlace_low h).1 i)
    · exact middleGraph_plane i ((middlePlace_high h).1 i)
  · obtain ⟨hm, hb, -⟩ := hwin t ht
    fin_cases i
    · rfl
    · exact hf₁ t (sub _ k1 hm) hb
    · exact hf₂ t (sub _ k2 hm) hb
    · exact hf₃ t (sub _ k3 hm) hb
    · exact hf₄ t (sub _ k4 hm) hb
  · exact add_lt_add_of_le_of_lt le_rfl (strictMono_slabShrink ((middlePlace_low
      (h := levelLog t) (by rw [levelLog, mem_Icc]; constructor <;>
        linarith [ht.1, ht.2])).2.1 hij))
  · exact add_lt_add_of_le_of_lt le_rfl (strictMono_slabShrink ((middlePlace_high
      (h := levelLog t) (by rw [levelLog, mem_Icc]; constructor <;>
        linarith [ht.1, ht.2])).2.1 hij))

end Data

end BordismPresentation.ModularFunctor

end
