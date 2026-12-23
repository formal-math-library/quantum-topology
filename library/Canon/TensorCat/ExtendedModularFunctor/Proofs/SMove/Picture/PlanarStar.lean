/-
The value of a coupon with legs on one base which rise in the plane of the centres.
-/
import Canon.Lemmas.RibbonGraph.PlanarDrawing
import Canon.Lemmas.LatticeConjectures.Skein.Loop.StraightCoupon

/-!
# Planar stars

A diagram between centred boundaries consists of one coupon in the plane of the centres whose
level lines are horizontal, and of ribbons from one of its bases to the face on that side, in the
same plane, rising everywhere and framed to the side of the viewer.  The ribbons keep their
order at every height, so they can be straightened, and the coupon with them: the value of the
diagram is the colour of the coupon.

## Main definitions

* `BordismPresentation.ModularFunctor.IsPlanarStar`: the conditions on such a diagram.

## Main results

* `BordismPresentation.ModularFunctor.arrow_presentedVal_of_planarStar`: the value is the colour
  of the coupon, as an arrow.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A continuous strictly increasing function on the unit interval has a continuous left
inverse between its values at the ends. -/
theorem exists_continuousOn_inverse {z : ℝ → ℝ} (hc : ContinuousOn z (Icc 0 1))
    (hm : StrictMonoOn z (Icc 0 1)) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc (z 0) (z 1)) ∧ MapsTo φ (Icc (z 0) (z 1)) (Icc 0 1) ∧
      (∀ T ∈ Icc (z 0) (z 1), z (φ T) = T) ∧ ∀ s ∈ Icc (0 : ℝ) 1, φ (z s) = s := by
  have himg : z '' Icc 0 1 = Icc (z 0) (z 1) :=
    hc.image_Icc_of_monotoneOn zero_le_one hm.monotoneOn
  have hsurj : SurjOn z (Icc 0 1) (Icc (z 0) (z 1)) := himg.ge
  refine ⟨Function.invFunOn z (Icc 0 1), continuousOn_iff_isClosed.2 fun t ht => ?_,
    hsurj.mapsTo_invFunOn, hsurj.rightInvOn_invFunOn, hm.injOn.leftInvOn_invFunOn⟩
  refine ⟨z '' (Icc 0 1 ∩ t), ((isCompact_Icc.inter_right ht).image_of_continuousOn
    (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext T
  refine ⟨fun ⟨h1, h2⟩ => ⟨⟨_, ⟨hsurj.mapsTo_invFunOn h2, h1⟩,
    hsurj.rightInvOn_invFunOn h2⟩, h2⟩, ?_⟩
  rintro ⟨⟨s, ⟨hs, hst⟩, rfl⟩, hT⟩
  exact ⟨by rwa [mem_preimage, hm.injOn.leftInvOn_invFunOn hs], hT⟩

variable (D : Diagram A B)

/-- The ribbon `r` of a star moved towards the vertical over its face. -/
def starStrand (top : Bool) (r : Fin D.graph.ribbons) (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  D.strand r z.2 + (0, z.1 * ((D.strand r (level top)).2.1 - (D.strand r z.2).2.1), 0)

/-- The coupon `c` of a star moved towards a rectangle with margins `ε`. -/
def starPlaque (c : Fin D.graph.coupons) (ε : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  D.plaque c z.2 + (0, z.1 * (ε + (1 - 2 * ε) * z.2.1 - (D.plaque c z.2).2.1), 0)

/-- The framing of a ribbon of a star moved towards the viewer. -/
def starFraming (r : Fin D.graph.ribbons) (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - z.1) • D.framing r z.2 + z.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ))

/-- The conditions on a star: one coupon in the plane of the centres with horizontal level lines
and all ribbons on its base `top`, in the same plane, rising, framed to the side of the
viewer. -/
structure IsPlanarStar (c : Fin D.graph.coupons) (top : Bool) : Prop where
  coupon_eq : ∀ c', c' = c
  leg : ∀ r, (r, !top) ∈ D.graph.legs c top
  ribbon : Nonempty (Fin D.graph.ribbons)
  strand_centred : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).1 = 1 / 2
  rises : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (D.strand r) s).2.2
  framed : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (D.framing r s).1
  plaque_centred : ∀ q ∈ unitSquare, (D.plaque c q).1 = 1 / 2
  plaque_level : ∀ q ∈ unitSquare, (D.plaque c q).2.2 = (D.plaque c (0, q.2)).2.2

variable {D} {c : Fin D.graph.coupons} {top : Bool}

/-- The projection to the height. -/
def heightProj : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The projection to the second coordinate. -/
def sideProj : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- A coordinate of a curve which grows at every point of the unit interval increases there. -/
theorem strictMonoOn_coordinate (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) {g : ℝ → ℝ × ℝ × ℝ}
    (hg : Differentiable ℝ g) (h : ∀ s ∈ Icc (0 : ℝ) 1, 0 < L (deriv g s)) :
    StrictMonoOn (fun s => L (g s)) (Icc 0 1) := by
  have hd : ∀ s, HasDerivAt (fun s => L (g s)) (L (deriv g s)) s := fun s =>
    L.hasFDerivAt.comp_hasDerivAt s (hg s).hasDerivAt
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hd s).deriv]
  exact h s (Ioo_subset_Icc_self hs)

/-- The velocity of a square along one of its level lines. -/
theorem hasDerivAt_squareLine {K : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ} (hK : DifferentiableAt ℝ K q) :
    HasDerivAt (fun y => K (y, q.2)) (fderiv ℝ K q (1, 0)) q.1 :=
  hK.hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))

/-- The velocity of a square along one of its vertical lines. -/
theorem hasDerivAt_squareRise {K : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ} (hK : DifferentiableAt ℝ K q) :
    HasDerivAt (fun t => K (q.1, t)) (fderiv ℝ K q (0, 1)) q.2 :=
  hK.hasFDerivAt.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))

/-- A square in the plane of the centres with horizontal level lines moves along them only
sideways. -/
theorem fderiv_planeSquare {K : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hK : DifferentiableAt ℝ K q) (hc : ∀ q ∈ unitSquare, (K q).1 = 1 / 2)
    (hl : ∀ q ∈ unitSquare, (K q).2.2 = (K (0, q.2)).2.2) :
    (fderiv ℝ K q (1, 0)).1 = 0 ∧ (fderiv ℝ K q (1, 0)).2.2 = 0 ∧
      (fderiv ℝ K q (0, 1)).1 = 0 := by
  have hX := hasDerivAt_squareLine hK
  have hT := hasDerivAt_squareRise hK
  refine ⟨?_, ?_, ?_⟩
  · rw [← hX.deriv]
    exact LatticeConjectures.Skein.apply_deriv_eq_zero_of_eqOn
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (b := 1 / 2) hX.differentiableAt hq.1
      fun y hy => hc _ ⟨hy, hq.2⟩
  · rw [← hX.deriv]
    exact LatticeConjectures.Skein.apply_deriv_eq_zero_of_eqOn heightProj
      (b := (K (0, q.2)).2.2) hX.differentiableAt hq.1 fun y hy => hl _ ⟨hy, hq.2⟩
  · rw [← hT.deriv]
    exact LatticeConjectures.Skein.apply_deriv_eq_zero_of_eqOn
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (b := 1 / 2) hT.differentiableAt hq.2
      fun t ht => hc _ ⟨hq.1, ht⟩

/-- The ribbons of a star rise strictly. -/
theorem IsPlanarStar.strictMonoOn_height (h : IsPlanarStar D c top) (r : Fin D.graph.ribbons) :
    StrictMonoOn (fun s => (D.strand r s).2.2) (Icc 0 1) :=
  strictMonoOn_coordinate heightProj ((D.strand_contDiff r).differentiable (by simp)) (h.rises r)

/-- The height of a coupon increases from its bottom base to its top base. -/
theorem strictMonoOn_plaque_height (D : Diagram A B) (c : Fin D.graph.coupons) :
    StrictMonoOn (fun t => (D.plaque c (0, t)).2.2) (Icc 0 1) := by
  have hd := (D.plaque_contDiff c).differentiable (by simp)
  refine strictMonoOn_coordinate heightProj (g := fun t => D.plaque c (0, t))
    (fun t => (hasDerivAt_squareRise (q := (0, t)) (hd _)).differentiableAt) fun t ht => ?_
  rw [(hasDerivAt_squareRise (q := (0, t)) (hd _)).deriv]
  exact D.plaque_upward c _ ⟨by simp, ht⟩

/-- The ribbons of a star start at the height of the base. -/
theorem IsPlanarStar.height_base (h : IsPlanarStar D c top) (r : Fin D.graph.ribbons) :
    (D.strand r (level (!top))).2.2 = (D.plaque c (0, level top)).2.2 := by
  obtain ⟨x, hx, hpt, -⟩ := Diagram.exists_isLegAt D (h.leg r)
  rw [hpt, h.plaque_level _ ⟨Ioo_subset_Icc_self hx, level_mem_Icc top⟩]

/-- The end of a ribbon away from the coupon is free. -/
theorem IsPlanarStar.isFree (h : IsPlanarStar D c top) (r : Fin D.graph.ribbons) :
    D.graph.IsFree (r, top) := by
  refine ⟨?_, fun c' t hmem => ?_⟩
  · by_contra hr
    exact D.graph.annular_not_leg r _ c _ (by simpa using hr) (h.leg r)
  · obtain rfl := h.coupon_eq c'
    obtain ⟨x, hx, hpt, -⟩ := Diagram.exists_isLegAt D hmem
    have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hpt
    rw [h.plaque_level (x, level t) ⟨Ioo_subset_Icc_self hx, level_mem_Icc t⟩] at e1
    have e2 := h.height_base r
    have hz := h.strictMonoOn_height r
    have hη := (strictMonoOn_plaque_height D c').monotoneOn
    cases top
    · have := hη (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (level_mem_Icc t) (level_mem_Icc t).1
      have := hz (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
        zero_lt_one
      simp only [level, Bool.not_false, if_true, Bool.false_eq_true, if_false] at *
      linarith
    · have := hη (level_mem_Icc t) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (level_mem_Icc t).2
      have := hz (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
        zero_lt_one
      simp only [level, Bool.not_true, if_true, Bool.false_eq_true, if_false] at *
      linarith

/-- A free end of a star is the far end of a ribbon. -/
theorem IsPlanarStar.eq_of_isFree (h : IsPlanarStar D c top) {b : Fin D.graph.ribbons × Bool}
    (hb : D.graph.IsFree b) : b.2 = top := by
  obtain ⟨r, e⟩ := b
  by_contra he
  obtain rfl : e = !top := by revert he; cases e <;> cases top <;> simp
  exact hb.2 c top (h.leg r)

/-- The free end of a ribbon lies on the face on the side of its base. -/
theorem IsPlanarStar.exists_end (h : IsPlanarStar D c top) (r : Fin D.graph.ribbons) :
    (D.strand r (level top)).2.2 = level top ∧
      (D.strand r (level top)).2.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨t, a, ha, -, -, hend⟩ := D.free_end _ (h.isFree r)
  have hp := hend.1
  have hcube := D.plaque_mem_openCube c (0, level top) ⟨by simp, level_mem_Icc top⟩
  have e2 := h.height_base r
  have hz := h.strictMonoOn_height r (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) zero_lt_one
  obtain rfl : t = top := by
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp
    obtain ⟨-, h0, h1⟩ := hcube
    cases top <;> cases t <;>
      simp only [level, Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true]
        at * <;> linarith
  rw [hp]
  exact ⟨rfl, ((Boundary.mem_openSquare _ a ha)).2⟩

/-- The coupon of a star runs to the right along its level lines. -/
theorem IsPlanarStar.fderiv_across (h : IsPlanarStar D c top) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (fderiv ℝ (D.plaque c) q (1, 0)).1 = 0 ∧ (fderiv ℝ (D.plaque c) q (1, 0)).2.2 = 0 ∧
      (fderiv ℝ (D.plaque c) q (0, 1)).1 = 0 ∧ 0 < (fderiv ℝ (D.plaque c) q (1, 0)).2.1 := by
  have key : ∀ q ∈ unitSquare, (fderiv ℝ (D.plaque c) q (1, 0)).1 = 0 ∧
      (fderiv ℝ (D.plaque c) q (1, 0)).2.2 = 0 ∧ (fderiv ℝ (D.plaque c) q (0, 1)).1 = 0 :=
    fun q hq => fderiv_planeSquare hq ((D.plaque_contDiff c).differentiable (by simp) q)
      h.plaque_centred h.plaque_level
  refine ⟨(key q hq).1, (key q hq).2.1, (key q hq).2.2, ?_⟩
  set g : ℝ × ℝ → ℝ := fun q => (fderiv ℝ (D.plaque c) q (1, 0)).2.1 with hg
  have hgc : Continuous g := by
    have := ((D.plaque_contDiff c).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := ((1 : ℝ), (0 : ℝ))))
    exact continuous_fst.comp (continuous_snd.comp this)
  have hg0 : ∀ q ∈ unitSquare, g q ≠ 0 := fun q hq e => by
    have h0 : fderiv ℝ (D.plaque c) q (1, 0) = fderiv ℝ (D.plaque c) q 0 := by
      rw [map_zero]
      exact Prod.ext (key q hq).1 (Prod.ext e (key q hq).2.1)
    exact one_ne_zero (congrArg Prod.fst (D.plaque_immersion c q hq h0))
  obtain ⟨r⟩ := h.ribbon
  obtain ⟨x, hx, -, -, hdet⟩ := Diagram.exists_isLegAt D (h.leg r)
  have hq₀ : (x, level top) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx, level_mem_Icc top⟩
  have hpos : 0 < g (x, level top) := by
    obtain ⟨k1, k2, k3⟩ := key _ hq₀
    have h2 := D.plaque_upward c _ hq₀
    have h3 := h.framed r _ (level_mem_Icc (!top))
    simp only [det3, k1, k2, k3] at hdet
    rcases lt_or_gt_of_ne (hg0 _ hq₀) with hneg | hpos
    · exfalso
      have : 0 < g (x, level top) * ((fderiv ℝ (D.plaque c) (x, level top) (0, 1)).2.2 *
          (D.framing r (level (!top))).1) := by
        simp only [hg]
        linarith
      linarith [mul_neg_of_neg_of_pos hneg (mul_pos h2 h3)]
    · exact hpos
  have hconn : _root_.IsPreconnected unitSquare :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected
  by_contra hle
  obtain ⟨q', hq', e⟩ := hconn.intermediate_value hq hq₀ hgc.continuousOn
    (show (0 : ℝ) ∈ Icc (g q) (g (x, level top)) from ⟨le_of_not_gt hle, hpos.le⟩)
  exact hg0 q' hq' e

/-- **The ribbons of a star keep their order**: at equal heights they are ordered as on the
face. -/
theorem IsPlanarStar.separated (h : IsPlanarStar D c top) {r r' : Fin D.graph.ribbons}
    (hne : r ≠ r') {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : (D.strand r s).2.2 = (D.strand r' s').2.2) :
    0 < ((D.strand r' (level top)).2.1 - (D.strand r (level top)).2.1) *
      ((D.strand r' s').2.1 - (D.strand r s).2.1) := by
  have hc : ∀ r, Continuous (D.strand r) := fun r => (D.strand_contDiff r).continuous
  choose φ hφc hφm hφr hφl using fun r => exists_continuousOn_inverse
    ((continuous_snd.comp (continuous_snd.comp (hc r))).continuousOn) (h.strictMonoOn_height r)
  simp only [Function.comp_def] at hφc hφm hφr hφl
  have hend : ∀ r, ∀ t, (D.strand r (level t)).2.2 =
      if t = top then level top else (D.plaque c (0, level top)).2.2 := fun r t => by
    split_ifs with ht
    · rw [ht]; exact (h.exists_end r).1
    · obtain rfl : t = !top := by revert ht; cases t <;> cases top <;> simp
      exact h.height_base r
  have hI : Icc (D.strand r 0).2.2 (D.strand r 1).2.2 =
      Icc (D.strand r' 0).2.2 (D.strand r' 1).2.2 := by
    have h0 := (hend r false).trans (hend r' false).symm
    have h1 := (hend r true).trans (hend r' true).symm
    simp only [level, if_true, Bool.false_eq_true, if_false] at h0 h1
    rw [h0, h1]
  set I := Icc (D.strand r 0).2.2 (D.strand r 1).2.2
  set d : ℝ → ℝ := fun T => (D.strand r' (φ r' T)).2.1 - (D.strand r (φ r T)).2.1 with hd
  have hdc : ContinuousOn d I := by
    refine ContinuousOn.sub ?_ ?_
    · exact ((continuous_fst.comp (continuous_snd.comp (hc r'))).continuousOn).comp
        (hI ▸ hφc r') (mapsTo_univ _ _)
    · exact ((continuous_fst.comp (continuous_snd.comp (hc r))).continuousOn).comp
        (hφc r) (mapsTo_univ _ _)
  have hd0 : ∀ T ∈ I, d T ≠ 0 := fun T hT h0 => by
    have hT' : T ∈ Icc (D.strand r' 0).2.2 (D.strand r' 1).2.2 := hI ▸ hT
    refine hne (D.strand_injective r r' _ _ (hφm r hT) (hφm r' hT') ?_).1
    refine Prod.ext ?_ (Prod.ext (sub_eq_zero.1 h0).symm ((hφr r T hT).trans (hφr r' T hT').symm))
    rw [h.strand_centred r _ (hφm r hT), h.strand_centred r' _ (hφm r' hT')]
  have hmem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2.2 ∈ Icc (D.strand r 0).2.2 (D.strand r 1).2.2 := fun r s hs =>
    ⟨(h.strictMonoOn_height r).monotoneOn (by simp) hs hs.1,
      (h.strictMonoOn_height r).monotoneOn hs (by simp) hs.2⟩
  have hT := hmem r s hs
  have hTop := hmem r (level top) (level_mem_Icc top)
  have hval : d (D.strand r (level top)).2.2 =
      (D.strand r' (level top)).2.1 - (D.strand r (level top)).2.1 := by
    simp only [hd]
    rw [hφl r _ (level_mem_Icc top),
      (h.exists_end r).1.trans (h.exists_end r').1.symm, hφl r' _ (level_mem_Icc top)]
  have hval' : d (D.strand r s).2.2 = (D.strand r' s').2.1 - (D.strand r s).2.1 := by
    simp only [hd]
    rw [hφl r s hs, e, hφl r' s' hs']
  rw [← hval, ← hval']
  by_contra hle
  obtain ⟨T, hTI, hT0⟩ := isPreconnected_Icc.intermediate_value hT hTop
    (continuousOn_const.mul hdc) (show (0 : ℝ) ∈ Icc (d (D.strand r (level top)).2.2 *
      d (D.strand r s).2.2) (d (D.strand r (level top)).2.2 * d (D.strand r (level top)).2.2) from
      ⟨le_of_not_gt hle, mul_self_nonneg _⟩)
  exact (mul_ne_zero (hd0 _ hTop) (hd0 T hTI)) hT0


/-- The velocity of a ribbon while the star is straightened. -/
theorem deriv_starStrand (D : Diagram A B) (top : Bool) (r : Fin D.graph.ribbons) (u s : ℝ) :
    deriv (fun s => starStrand D top r (u, s)) s = ((deriv (D.strand r) s).1,
      (1 - u) * (deriv (D.strand r) s).2.1, (deriv (D.strand r) s).2.2) := by
  have hd := ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt
  have hy : HasDerivAt (fun s => (D.strand r s).2.1) (deriv (D.strand r) s).2.1 s :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd
  refine (hd.add ((hasDerivAt_const s (0 : ℝ)).prodMk
    (((hy.const_sub (D.strand r (level top)).2.1).const_mul u).prodMk
      (hasDerivAt_const s (0 : ℝ))))).deriv.trans ?_
  refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
  simp
  ring

/-- The derivative of the coupon while the star is straightened. -/
theorem fderiv_starPlaque (D : Diagram A B) (c : Fin D.graph.coupons) (ε u : ℝ) (q w : ℝ × ℝ) :
    fderiv ℝ (fun q => starPlaque D c ε (u, q)) q w = ((fderiv ℝ (D.plaque c) q w).1,
      (1 - u) * (fderiv ℝ (D.plaque c) q w).2.1 + u * ((1 - 2 * ε) * w.1),
      (fderiv ℝ (D.plaque c) q w).2.2) := by
  set pY : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hd := ((D.plaque_contDiff c).differentiable (by simp) q).hasFDerivAt
  have hy : HasFDerivAt (fun q => (D.plaque c q).2.1) (pY.comp (fderiv ℝ (D.plaque c) q)) q :=
    pY.hasFDerivAt.comp q hd
  have hρ : HasFDerivAt (fun q : ℝ × ℝ => ε + (1 - 2 * ε) * q.1)
      ((1 - 2 * ε) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst.const_mul (1 - 2 * ε)).const_add ε
  have h := hd.add ((hasFDerivAt_const (0 : ℝ) q).prodMk
    (((hρ.sub hy).const_mul u).prodMk (hasFDerivAt_const (0 : ℝ) q)))
  refine (DFunLike.congr_fun h.fderiv w).trans ?_
  refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
  simp [pY]
  ring

/-- The ribbons are straightened smoothly. -/
theorem contDiff_starStrand (D : Diagram A B) (top : Bool) (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ (starStrand D top r) := by
  have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => D.strand r z.2 :=
    (D.strand_contDiff r).comp contDiff_snd
  exact h.add (contDiff_const.prodMk
    ((contDiff_fst.mul (contDiff_const.sub h.snd.fst)).prodMk contDiff_const))

/-- The framings are straightened smoothly. -/
theorem contDiff_starFraming (D : Diagram A B) (r : Fin D.graph.ribbons) :
    ContDiff ℝ ∞ (starFraming D r) :=
  ((contDiff_const.sub contDiff_fst).smul ((D.framing_contDiff r).comp contDiff_snd)).add
    (contDiff_fst.smul contDiff_const)

/-- The coupon is straightened smoothly. -/
theorem contDiff_starPlaque (D : Diagram A B) (c : Fin D.graph.coupons) (ε : ℝ) :
    ContDiff ℝ ∞ (starPlaque D c ε) := by
  have h : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => D.plaque c z.2 :=
    (D.plaque_contDiff c).comp contDiff_snd
  exact h.add (contDiff_const.prodMk ((contDiff_fst.mul
    ((contDiff_const.add (contDiff_const.mul contDiff_snd.fst)).sub h.snd.fst)).prodMk
      contDiff_const))

/-- A point between two points of an interval lies in it. -/
theorem add_mul_sub_mem_Ioo_unit {a b u : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : a + u * (b - a) ∈ Ioo (0 : ℝ) 1 := by
  have := (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem ha hb hu
  simpa using this

/-- The coupon of a star at any time is increasing along its level lines. -/
theorem IsPlanarStar.strictMonoOn_across (h : IsPlanarStar D c top) {ε u t : ℝ} (hε : ε < 1 / 2)
    (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun x => (starPlaque D c ε (u, x, t)).2.1) (Icc 0 1) := by
  have hC : ContDiff ℝ ∞ fun q : ℝ × ℝ => starPlaque D c ε (u, q) :=
    (contDiff_starPlaque D c ε).comp (contDiff_const.prodMk contDiff_id)
  have hd := fun x => hasDerivAt_squareLine (q := (x, t)) (hC.differentiable (by simp) _)
  refine strictMonoOn_coordinate sideProj (g := fun x => starPlaque D c ε (u, x, t))
    (fun x => (hd x).differentiableAt) fun x hx => ?_
  rw [(hd x).deriv, fderiv_starPlaque]
  show 0 < (1 - u) * (fderiv ℝ (D.plaque c) (x, t) (1, 0)).2.1 + u * ((1 - 2 * ε) * 1)
  have hg := (h.fderiv_across (q := (x, t)) ⟨hx, ht⟩).2.2.2
  rcases hu.2.lt_or_eq with hlt | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hg)
      (mul_nonneg hu.1 (by simp; linarith))
  · simp
    linarith

/-- A margin: the rectangle of margins `ε` reaches past every place on the face. -/
theorem IsPlanarStar.exists_margin (h : IsPlanarStar D c top) :
    ∃ ε > (0 : ℝ), ε < 1 / 2 ∧ ∀ r, ε < (D.strand r (level top)).2.1 ∧
      (D.strand r (level top)).2.1 < 1 - ε := by
  have := h.ribbon
  obtain ⟨r₀, hr₀⟩ := Finite.exists_min
    fun r => min (D.strand r (level top)).2.1 (1 - (D.strand r (level top)).2.1)
  set m := min (D.strand r₀ (level top)).2.1 (1 - (D.strand r₀ (level top)).2.1)
  have hm : 0 < m := lt_min (h.exists_end r₀).2.1 (by linarith [(h.exists_end r₀).2.2])
  have hm' : m ≤ 1 / 2 := by
    have := min_le_left (D.strand r₀ (level top)).2.1 (1 - (D.strand r₀ (level top)).2.1)
    have := min_le_right (D.strand r₀ (level top)).2.1 (1 - (D.strand r₀ (level top)).2.1)
    linarith
  refine ⟨m / 2, half_pos hm, by linarith, fun r => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.1 (hr₀ r)
  constructor <;> linarith

/-- The places of the legs on the base of the coupon at a time of the straightening. -/
theorem IsPlanarStar.exists_places (h : IsPlanarStar D c top) {ε u : ℝ}
    (hε : ∀ r, ε < (D.strand r (level top)).2.1 ∧ (D.strand r (level top)).2.1 < 1 - ε)
    (hε' : ε < 1 / 2) (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ x : Fin D.graph.ribbons → ℝ, (∀ r, x r ∈ Ioo (0 : ℝ) 1) ∧
      (∀ r, starStrand D top r (u, level (!top)) = starPlaque D c ε (u, x r, level top)) ∧
      (D.graph.legs c top).Pairwise fun b b' => x b.1 < x b'.1 := by
  have hL := level_mem_Icc top
  have hmono := h.strictMonoOn_across hε' hu hL
  have horig := h.strictMonoOn_across hε' (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) hL
  simp only [starPlaque, zero_mul, Prod.fst_add, Prod.snd_add, add_zero] at horig
  have hx : ∀ r, ∃ x ∈ Ioo (0 : ℝ) 1,
      (starPlaque D c ε (u, x, level top)).2.1 = (starStrand D top r (u, level (!top))).2.1 := by
    intro r
    obtain ⟨x, hx, hpt, -⟩ := Diagram.exists_isLegAt D (h.leg r)
    have ha := horig (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (Ioo_subset_Icc_self hx) hx.1
    have hb := horig (Ioo_subset_Icc_self hx) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) hx.2
    have hc : ContinuousOn (fun x => (starPlaque D c ε (u, x, level top)).2.1) (Icc 0 1) :=
      (continuous_fst.comp (continuous_snd.comp ((contDiff_starPlaque D c ε).continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))))).continuousOn
    refine intermediate_value_Ioo zero_le_one hc ⟨?_, ?_⟩
    all_goals
      simp only [starPlaque, starStrand, Prod.fst_add, Prod.snd_add, hpt]
      obtain ⟨h1, h2⟩ := hε r
      rcases hu.1.eq_or_lt with rfl | hpos
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 ha.le),
          mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hb.le), mul_pos hpos (sub_pos.2 h1),
          mul_pos hpos (sub_pos.2 h2)]
  choose x hx hxe using hx
  refine ⟨x, hx, fun r => Prod.ext ?_ (Prod.ext (hxe r).symm ?_), ?_⟩
  · simp [starPlaque, starStrand, h.strand_centred r _ (level_mem_Icc _),
      h.plaque_centred (x r, level top) ⟨Ioo_subset_Icc_self (hx r), hL⟩]
  · simp [starPlaque, starStrand, h.height_base r,
      h.plaque_level (x r, level top) ⟨Ioo_subset_Icc_self (hx r), hL⟩]
  · obtain ⟨xs, hsort, hIoo, hF⟩ := D.legs_attached c top
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
    have hlen := hF.length_eq
    have hget := (List.forall₂_iff_get.1 hF).2
    have hlt : xs[i]'(hlen ▸ hi) < xs[j]'(hlen ▸ hj) :=
      List.pairwise_iff_getElem.1 (List.sortedLT_iff_pairwise.1 hsort) _ _ _ _ hij
    set b := (D.graph.legs c top)[i]
    set b' := (D.graph.legs c top)[j]
    have he : ∀ k (hk : k < (D.graph.legs c top).length), ((D.graph.legs c top)[k]).2 = !top := by
      intro k hk
      set b := (D.graph.legs c top)[k] with hb
      have hmem : b ∈ D.graph.legs c top := List.getElem_mem hk
      by_contra hne
      have : b.2 = top := by revert hne; cases b.2 <;> cases top <;> simp
      exact (h.isFree b.1).2 c top ((Prod.ext rfl this.symm : (b.1, top) = b) ▸ hmem)
    have p := (hget i hi (hlen ▸ hi)).1
    have p' := (hget j hj (hlen ▸ hj)).1
    simp only [List.get_eq_getElem] at p p'
    rw [he i hi] at p
    rw [he j hj] at p'
    have hy := horig (Ioo_subset_Icc_self (hIoo _ (List.getElem_mem _)))
      (Ioo_subset_Icc_self (hIoo _ (List.getElem_mem _))) hlt
    simp only [← p, ← p'] at hy
    have hne : b.1 ≠ b'.1 := fun hbb => by
      rw [show D.strand b.1 (level (!top)) = D.strand b'.1 (level (!top)) by rw [hbb]] at hy
      exact lt_irrefl _ hy
    have hsep := h.separated hne (level_mem_Icc (!top)) (level_mem_Icc (!top))
      ((h.height_base b.1).trans (h.height_base b'.1).symm)
    have hp := (pos_iff_pos_of_mul_pos hsep).2 (sub_pos.2 hy)
    refine (hmono.lt_iff_lt (Ioo_subset_Icc_self (hx _)) (Ioo_subset_Icc_self (hx _))).1 ?_
    simp only [hxe, starStrand, Prod.fst_add, Prod.snd_add]
    rcases hu.1.eq_or_lt with rfl | hpos
    · linarith
    · nlinarith [mul_pos hpos hp, mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hy.le)]


/-- The velocity of a ribbon of a star stays in the plane of the centres. -/
theorem IsPlanarStar.deriv_fst (h : IsPlanarStar D c top) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (deriv (D.strand r) s).1 = 0 :=
  LatticeConjectures.Skein.apply_deriv_eq_zero_of_eqOn (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
    (b := 1 / 2) ((D.strand_contDiff r).differentiable (by simp) s) hs (h.strand_centred r)

/-- The framings of a star keep to the side of the viewer while they are straightened. -/
theorem IsPlanarStar.starFraming_pos (h : IsPlanarStar D c top) (r : Fin D.graph.ribbons)
    {u s : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (starFraming D r (u, s)).1 := by
  have := h.framed r s hs
  simp only [starFraming, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
  rcases hu.2.lt_or_eq with hlt | rfl
  · nlinarith [mul_pos (sub_pos.2 hlt) this, hu.1]
  · norm_num

/-- The height of a point of a star tells whether it is on the base. -/
theorem IsPlanarStar.eq_base_of_height_eq (h : IsPlanarStar D c top) {r : Fin D.graph.ribbons}
    {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (e : (D.strand r s).2.2 = (D.plaque c q).2.2) : s = level (!top) ∧ q.2 = level top := by
  rw [h.plaque_level q hq] at e
  have hb := h.height_base r
  have hz := h.strictMonoOn_height r
  have hη := strictMonoOn_plaque_height D c
  cases top
  · simp only [level, Bool.not_false, if_true, Bool.false_eq_true, if_false] at hb ⊢
    have h1 := hz.monotoneOn hs (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) hs.2
    have h2 := hη.monotoneOn (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) hq.2 hq.2.1
    exact ⟨hz.injOn hs (by simp) (show (D.strand r s).2.2 = (D.strand r 1).2.2 by linarith),
      hη.injOn hq.2 (by simp)
        (show (D.plaque c (0, q.2)).2.2 = (D.plaque c (0, 0)).2.2 by linarith)⟩
  · simp only [level, Bool.not_true, if_true, Bool.false_eq_true, if_false] at hb ⊢
    have h1 := hz.monotoneOn (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) hs hs.1
    have h2 := hη.monotoneOn hq.2 (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) hq.2.2
    exact ⟨hz.injOn hs (by simp) (show (D.strand r s).2.2 = (D.strand r 0).2.2 by linarith),
      hη.injOn hq.2 (by simp)
        (show (D.plaque c (0, q.2)).2.2 = (D.plaque c (0, 1)).2.2 by linarith)⟩

/-- The data of a star at a time of its straightening. -/
def starShape (D : Diagram A B) (top : Bool) (ε u : ℝ) : Shape C :=
  Shape.mk D.graph D.colouring (fun r s => starStrand D top r (u, s))
    (fun r s => starFraming D r (u, s)) (fun k q => starPlaque D k ε (u, q))

/-- **The straightening of a star is through ribbon diagrams.** -/
theorem IsPlanarStar.exists_diagram (h : IsPlanarStar D c top) (hA : A.IsCentred)
    (hB : B.IsCentred) {ε u : ℝ} (hε₀ : 0 < ε) (hε' : ε < 1 / 2)
    (hε : ∀ r, ε < (D.strand r (level top)).2.1 ∧ (D.strand r (level top)).2.1 < 1 - ε)
    (hu : u ∈ Icc (0 : ℝ) 1) : ∃ E : Diagram A B, E.shape = starShape D top ε u := by
  have hcent : ∀ t : Bool, (if t then B else A).IsCentred := fun t => by cases t <;> assumption
  have hρ : ∀ q ∈ unitSquare, ε + (1 - 2 * ε) * q.1 ∈ Ioo (0 : ℝ) 1 := fun q hq => by
    constructor <;> nlinarith [hq.1.1, hq.1.2]
  refine ⟨{
    graph := D.graph
    colouring := D.colouring
    strand := fun r s => starStrand D top r (u, s)
    framing := fun r s => starFraming D r (u, s)
    plaque := fun k q => starPlaque D k ε (u, q)
    boundary_covered := fun t a ha => ?_
    plaque_upward := fun k q hq => by
      show 0 < (fderiv ℝ (fun q => starPlaque D k ε (u, q)) q (0, 1)).2.2
      rw [fderiv_starPlaque]
      exact D.plaque_upward k q hq
    strand_contDiff := fun r =>
      (contDiff_starStrand D top r).comp (contDiff_const.prodMk contDiff_id)
    framing_contDiff := fun r =>
      (contDiff_starFraming D r).comp (contDiff_const.prodMk contDiff_id)
    plaque_contDiff := fun k =>
      (contDiff_starPlaque D k ε).comp (contDiff_const.prodMk contDiff_id)
    framing_independent := fun r s hs => ?_
    plaque_immersion := fun k q hq => ?_
    annular_periodic := fun r hr => by simp [(h.isFree r).1] at hr
    strand_injective := fun r r' s s' hs hs' e => ?_
    plaque_injective := fun k k' q q' hq hq' e => ?_
    strand_plaque := fun r k s q hs hq e => ?_
    legs_attached := fun k t => ?_
    strand_mem_openCube := fun r s hs hf => ?_
    plaque_mem_openCube := fun k q hq => ?_
    free_end := fun b hb => ?_ }, rfl⟩
  · obtain ⟨⟨r, e⟩, hb, he⟩ := D.boundary_covered t a ha
    obtain rfl : e = top := h.eq_of_isFree hb
    exact ⟨(r, e), hb, by simpa [starStrand, Prod.ext_iff] using he⟩
  · rw [LinearIndependent.pair_iff]
    intro x y hxy
    rw [deriv_starStrand] at hxy
    have h1 := congrArg Prod.fst hxy
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hxy
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero, h.deriv_fst r hs, mul_zero, zero_add] at h1 h3
    obtain rfl : y = 0 := (mul_eq_zero.1 h1).resolve_right (h.starFraming_pos r hu hs).ne'
    simp only [zero_mul, add_zero] at h3
    exact ⟨(mul_eq_zero.1 h3).resolve_right (h.rises r s hs).ne', rfl⟩
  · obtain rfl : k = c := h.coupon_eq k
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hup := D.plaque_upward k q hq
    obtain ⟨hx1, hx3, hy1, hg⟩ := h.fderiv_across hq
    obtain ⟨a, b⟩ := w
    have e : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [e, map_add, map_smul, map_smul, fderiv_starPlaque, fderiv_starPlaque] at hw
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hw
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hw
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero, hx3, mul_zero, zero_add, mul_one] at h2 h3
    obtain rfl : b = 0 := (mul_eq_zero.1 h3).resolve_right hup.ne'
    simp only [zero_mul, add_zero] at h2
    have hpos : 0 < (1 - u) * (fderiv ℝ (D.plaque k) q (1, 0)).2.1 + u * (1 - 2 * ε) := by
      rcases hu.2.lt_or_eq with hlt | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hg)
          (mul_nonneg hu.1 (by linarith))
      · linarith
    simp [(mul_eq_zero.1 h2).resolve_right hpos.ne']
  · have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    simp only [starStrand, Prod.snd_add, add_zero] at e3
    by_cases hrr : r = r'
    · subst hrr
      exact ⟨rfl, Or.inl ((h.strictMonoOn_height r).injOn hs hs' e3)⟩
    exfalso
    have hsep := h.separated hrr hs hs' e3
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    simp only [starStrand, Prod.snd_add, Prod.fst_add] at e2
    set P := (D.strand r' (level top)).2.1 - (D.strand r (level top)).2.1 with hP
    set Y := (D.strand r' s').2.1 - (D.strand r s).2.1 with hY
    have hz : (1 - u) * Y + u * P = 0 := by
      rw [hP, hY]
      linear_combination -e2
    have hzP : (1 - u) * (P * Y) + u * (P * P) = 0 := by linear_combination P * hz
    have hPP : 0 < P * P := mul_self_pos.2 fun h0 => by simp [h0] at hsep
    rcases hu.2.lt_or_eq with hlt | rfl
    · linarith [mul_pos (sub_pos.2 hlt) hsep, mul_nonneg hu.1 hPP.le]
    · linarith
  · obtain rfl : k' = k := (h.coupon_eq k').trans (h.coupon_eq k).symm
    obtain rfl : k' = c := h.coupon_eq k'
    refine ⟨rfl, ?_⟩
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    simp only [starPlaque, Prod.snd_add, add_zero] at e3
    rw [h.plaque_level q hq, h.plaque_level q' hq'] at e3
    have e3' : q.2 = q'.2 := (strictMonoOn_plaque_height D k').injOn hq.2 hq'.2 e3
    refine Prod.ext ((h.strictMonoOn_across hε' hu hq.2).injOn hq.1 hq'.1 ?_) e3'
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    show (starPlaque D k' ε (u, q.1, q.2)).2.1 = (starPlaque D k' ε (u, q'.1, q.2)).2.1
    rw [show ((q'.1, q.2) : ℝ × ℝ) = q' from Prod.ext rfl e3']
    exact e2
  · obtain rfl : k = c := h.coupon_eq k
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    simp only [starPlaque, starStrand, Prod.snd_add, add_zero] at e3
    exact ⟨!top, top, h.leg r, h.eq_base_of_height_eq hs hq e3⟩
  · obtain rfl : k = c := h.coupon_eq k
    by_cases ht : t = top
    swap
    · refine ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, ?_⟩
      have : D.graph.legs k t = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb => by
        by_cases he : b.2 = top
        · exact (h.isFree b.1).2 k t ((Prod.ext rfl he.symm : (b.1, top) = b) ▸ hb)
        · have hb' : (b.1, !top) = b :=
            Prod.ext rfl (by revert he; cases b.2 <;> cases top <;> simp)
          exact D.graph.legs_disjoint k top k t (by simpa using Ne.symm ht) (h.leg b.1) (hb' ▸ hb)
      rw [this]
      exact List.Forall₂.nil
    subst ht
    obtain ⟨x, hx, hpt, hord⟩ := h.exists_places hε hε' hu
    refine ⟨(D.graph.legs k t).map fun b => x b.1, ?_, ?_, List.forall₂_map_right_iff.2 ?_⟩
    · exact List.sortedLT_iff_pairwise.2 (List.pairwise_map.2 hord)
    · intro y hy
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
      exact hx b.1
    refine List.forall₂_same.2 fun b hb => ?_
    obtain ⟨r, e⟩ := b
    obtain rfl : e = !t := by
      by_contra he
      have : e = t := by revert he; cases e <;> cases t <;> simp
      exact (h.isFree r).2 k t (this ▸ hb)
    have hq : (x r, level t) ∈ unitSquare := ⟨Ioo_subset_Icc_self (hx r), level_mem_Icc t⟩
    obtain ⟨hx1, hx3, hy1, hg⟩ := h.fderiv_across hq
    have hup := D.plaque_upward k _ hq
    set g := (1 - u) * (fderiv ℝ (D.plaque k) (x r, level t) (1, 0)).2.1 + u * (1 - 2 * ε)
    have hgpos : 0 < g := by
      rcases hu.2.lt_or_eq with hlt | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hg)
          (mul_nonneg hu.1 (by linarith))
      · simp [g]; linarith
    refine ⟨hpt r, ?_, ?_⟩
    · rw [deriv_starStrand, fderiv_starPlaque, fderiv_starPlaque, h.deriv_fst r (level_mem_Icc _)]
      set d := deriv (D.strand r) (level (!t))
      set η' := (fderiv ℝ (D.plaque k) (x r, level t) (0, 1)).2.2
      refine ⟨(outward t * ((1 - u) * d.2.1) - d.2.2 / η' * outward t *
        ((1 - u) * (fderiv ℝ (D.plaque k) (x r, level t) (0, 1)).2.1)) / g, d.2.2 / η',
        div_pos (h.rises r _ (level_mem_Icc _)) hup, ?_⟩
      have hout : -outward (!t) = outward t := by cases t <;> simp [outward]
      rw [hout, hx1, hx3, hy1]
      refine Prod.ext (by simp) (Prod.ext ?_ ?_)
      · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
          mul_zero, mul_one, add_zero]
        rw [show (1 - u) * (fderiv ℝ (D.plaque k) (x r, level t) (1, 0)).2.1 +
          u * (1 - 2 * ε) = g from rfl]
        field_simp
        ring
      · simp
        field_simp
    · rw [fderiv_starPlaque, fderiv_starPlaque, hx1, hx3, hy1]
      simp only [det3, zero_mul, mul_zero, mul_one, zero_sub, add_zero]
      have := mul_pos (mul_pos hgpos hup) (h.starFraming_pos r hu (level_mem_Icc (!t)))
      simp only [g] at this
      nlinarith
  · obtain ⟨⟨hc1, hc2⟩, hc3⟩ := D.strand_mem_openCube r s hs hf
    have := add_mul_sub_mem_Ioo_unit hc2 (h.exists_end r).2 hu
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [starStrand] using hc1
    · simpa [starStrand] using this
    · simpa [starStrand] using hc3
  · obtain ⟨⟨hc1, hc2⟩, hc3⟩ := D.plaque_mem_openCube k q hq
    have := add_mul_sub_mem_Ioo_unit hc2 (hρ q hq) hu
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [starPlaque] using hc1
    · simpa [starPlaque] using this
    · simpa [starPlaque] using hc3
  · obtain ⟨r, e⟩ := b
    obtain rfl : e = top := h.eq_of_isFree hb
    obtain ⟨t, a, ha, hcol, hdir, hpt, hν, hev⟩ := D.free_end _ hb
    have hv : a.2.1 = (1, 0) := (hcent t a ha).2
    refine ⟨t, a, ha, hcol, hdir, by simpa [starStrand, Prod.ext_iff] using hpt, ?_, ?_⟩
    · simp [starFraming, hν, hv]
    · filter_upwards [hev] with s ⟨h1, h2, h3⟩
      have hp := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hpt
      simp only at hp
      refine ⟨by simp [starStrand, h1], by simp [starStrand, h2, hp], ?_⟩
      simp [starFraming, h3]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value of a planar star is the colour of its coupon.**  The diagram has one coupon in
the plane of the centres with horizontal level lines; every ribbon runs in this plane from the
base `top` of the coupon to the face on that side, rising everywhere and framed to the side of
the viewer. -/
theorem arrow_presentedVal_of_planarStar (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) (h : IsPlanarStar D c top) :
    Arrow.mk (D.presentedVal hθ hA hB) = Arrow.mk (D.colouring.coupon c) := by
  obtain ⟨ε, hε₀, hε', hε⟩ := h.exists_margin
  set k : ℝ → ℝ := smoothStep 0 1
  have hk : ∀ u, k u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hk0 : k 0 = 0 := smoothStep_of_le zero_lt_one le_rfl
  have hk1 : k 1 = 1 := smoothStep_of_ge zero_lt_one le_rfl
  have hkc : ContDiff ℝ ∞ k := contDiff_smoothStep 0 1
  let F : Diagram.Family A B univ :=
    { graph := D.graph
      colouring := D.colouring
      strand := fun r z => starStrand D top r (k z.1, z.2)
      framing := fun r z => starFraming D r (k z.1, z.2)
      plaque := fun q z => starPlaque D q ε (k z.1, z.2)
      strand_contDiffOn := fun r => ((contDiff_starStrand D top r).comp
        ((hkc.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      framing_contDiffOn := fun r => ((contDiff_starFraming D r).comp
        ((hkc.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      plaque_contDiffOn := fun q => ((contDiff_starPlaque D q ε).comp
        ((hkc.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      exists_diagram := fun u _ => h.exists_diagram hA hB hε₀ hε' hε (hk u) }
  have e0 : D = F.diagram 0 (mem_univ _) := F.eq_diagram _ (by
    simp [F, Diagram.Family.shapeAt, Diagram.shape, starStrand, starFraming, starPlaque, hk0,
      Prod.mk_zero_zero])
  have hval := Diagram.Family.presentedVal_eq hθ hA hB univ F isOpen_univ ordConnected_univ
    (fun r => (h.isFree r).1) 0 1 (mem_univ _) (mem_univ _)
  rw [(congrArg (fun E => Diagram.presentedVal hθ E hA hB) e0).trans hval]
  refine LatticeConjectures.Skein.arrow_presentedVal_of_straightCoupon hθ hA hB
    (F.diagram 1 (mem_univ _)) (c := c) h.coupon_eq (fun r => ?_)
    (y := fun r => (D.strand r (level top)).2.1) (h := fun r s => (D.strand r s).2.2)
    (ρ := fun x => ε + (1 - 2 * ε) * x) (η := fun t => (D.plaque c (0, t)).2.2)
    h.strictMonoOn_height ?_ ?_ ?_ ?_
  · have := h.leg r
    cases top
    · exact Or.inr this
    · exact Or.inl this
  · intro r s hs
    show starStrand D top r (k 1, s) = _
    simp [hk1, starStrand, h.strand_centred r s hs, Prod.ext_iff]
  · intro r s _
    show starFraming D r (k 1, s) = _
    simp [hk1, starFraming]
  · exact fun a _ b _ hab => by nlinarith
  · intro q hq
    show starPlaque D c ε (k 1, q) = _
    simp [hk1, starPlaque, h.plaque_centred q hq, h.plaque_level q hq, Prod.ext_iff]

end BordismPresentation.ModularFunctor
