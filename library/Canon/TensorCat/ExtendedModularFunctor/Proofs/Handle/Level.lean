/-
The space of a handle as a cobordism from the surface to its top.
-/
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Manifold.LevelBicollar.HalfCollar
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Motion
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.PushedLevel
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The space of a handle as a cobordism

The space of a handle is a compact region of the ambient manifold.  Its frontier is the bottom
`w = -1` of the slab, with the collar in which `w + 1` is the time multiplied by a weight, and
the top, the zero set of the defining function, with the collar given by the moving of the top.
So the space is a cobordism from the surface to the top.

## Main definitions

* `HandleSite.bottomWeight`, `HandleSite.bottom`: the collar of the bottom.
* `HandleSite.SpaceBordism`: a cobordism with the space of the handle.

## Main results

* `HandleSite.nonempty_spaceBordism`.
-/

open scoped Manifold ContDiff
open Set Function Filter Metric Topology BordismB

noncomputable section

namespace BordismPresentation.ModularFunctor.HandleSite

variable (K : HandleSite)

/-- The speed of the collar of the bottom: `1` at the centres of the feet and `1/2` away from
them. -/
def bottomWeight (x : K.surface.carrier) : ℝ :=
  1 / 2 - K.feet x

/-- The speed of the bottom is between `1/2` and `1`. -/
theorem bottomWeight_mem (x : K.surface.carrier) : K.bottomWeight x ∈ Icc (1 / 2 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ : -(1 / 2) ≤ K.feet x ∧ K.feet x ≤ 0 := cutoff_mem _
  constructor <;> simp only [bottomWeight] <;> linarith

/-- The collar of the bottom. -/
def bottom (p : ℝ × K.surface.carrier) : K.Ambient :=
  K.slabMap (K.bottomWeight p.2 * p.1 - 1, p.2)

/-- The points of the collar of the bottom are in the slab. -/
theorem bottom_mem_slabDomain {p : ℝ × K.surface.carrier} (hp : |p.1| < 1) :
    (K.bottomWeight p.2 * p.1 - 1, p.2) ∈ K.slabDomain := by
  obtain ⟨h1, h2⟩ := K.bottomWeight_mem p.2
  obtain ⟨h3, h4⟩ := abs_lt.1 hp
  show K.bottomWeight p.2 * p.1 - 1 ∈ Ioo (-2 : ℝ) 0
  constructor <;> nlinarith

private theorem contMDiff_bottomWeight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ K.bottomWeight :=
  contMDiff_const.sub K.contMDiff_feet

private theorem bottomWeight_ne_zero (x : K.surface.carrier) : K.bottomWeight x ≠ 0 :=
  (lt_of_lt_of_le (by norm_num) (K.bottomWeight_mem x).1).ne'

private def bottomShear :
    (ℝ × K.surface.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × K.surface.carrier) where
  toFun p := (K.bottomWeight p.2 * p.1 - 1, p.2)
  invFun p := ((p.1 + 1) / K.bottomWeight p.2, p.2)
  left_inv p := Prod.ext (by
    have := K.bottomWeight_ne_zero p.2
    show (K.bottomWeight p.2 * p.1 - 1 + 1) / K.bottomWeight p.2 = p.1
    field_simp
    ring) rfl
  right_inv p := Prod.ext (by
    have := K.bottomWeight_ne_zero p.2
    show K.bottomWeight p.2 * ((p.1 + 1) / K.bottomWeight p.2) - 1 = p.1
    field_simp
    ring) rfl
  contMDiff_toFun :=
    (((K.contMDiff_bottomWeight.comp contMDiff_snd).mul contMDiff_fst).sub contMDiff_const).prodMk
      contMDiff_snd
  contMDiff_invFun :=
    ((contMDiff_fst.add contMDiff_const).mul
      ((K.contMDiff_bottomWeight.comp contMDiff_snd).inv₀ fun p =>
        K.bottomWeight_ne_zero p.2)).prodMk contMDiff_snd

/-- The collar of the bottom is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_bottom {p : ℝ × K.surface.carrier} (hp : |p.1| < 1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ K.bottom p :=
  IsLocalDiffeomorphAt.comp (f := K.bottomShear) (g := K.slabMap) (𝓡∂ (2 + 1)) K.Ambient
    (K.bottomShear.isLocalDiffeomorph p) (K.slabMap_regular (K.bottom_mem_slabDomain hp)).1

/-- The collar of the bottom preserves orientation at time `0`. -/
theorem preservesAt_bottom (x : K.surface.carrier) :
    (Manifold.lineOrientation.prod K.surface.orientation).PreservesAt K.orientation K.bottom
      (0, x) := by
  have hmem := K.bottom_mem_slabDomain (p := ((0 : ℝ), x)) (by norm_num)
  refine Manifold.Orientation.PreservesAt.comp (g := K.slabMap) (f := K.bottomShear)
    (K.slabMap_regular hmem).2 ?_ ((K.slabMap_regular hmem).1.mdifferentiableAt (by simp))
    ((K.bottomShear.mdifferentiable (by simp)) _)
  set σ₀ := K.bottomWeight x with hσ
  have hd : HasDerivAt (fun s : ℝ => σ₀ * s - 1) σ₀ (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ₀).sub_const 1
  have h0 : (Manifold.lineOrientation.prod K.surface.orientation).PreservesAt
      (Manifold.lineOrientation.prod K.surface.orientation)
      (Prod.map (fun s : ℝ => σ₀ * s - 1) id) (0, x) :=
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd
      (lt_of_lt_of_le (by norm_num) (K.bottomWeight_mem x).1) _).prodMap
      (Manifold.Orientation.preservesAt_id _ x) hd.differentiableAt.mdifferentiableAt
      mdifferentiableAt_id
  obtain ⟨A, hA, hAo⟩ := h0
  refine ⟨A, fun v => (hA v).trans (DFunLike.congr_fun ?_ v), hAo⟩
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (Prod.map (fun s : ℝ => σ₀ * s - 1) (id : K.surface.carrier → K.surface.carrier)) (0, x) :=
    hd.differentiableAt.mdifferentiableAt.prodMap mdifferentiableAt_id
  rw [mfderiv_prod_eq_add h1, mfderiv_prod_eq_add
    ((K.bottomShear.mdifferentiable (by simp)) ((0 : ℝ), x))]
  congr 1
  refine Filter.EventuallyEq.mfderiv_eq (Eventually.of_forall fun z => ?_)
  show ((σ₀ * 0 - 1, z.2) : ℝ × K.surface.carrier) = (K.bottomWeight z.2 * 0 - 1, z.2)
  rw [mul_zero, mul_zero]

/-- A cobordism with the space of the handle. -/
structure SpaceBordism where
  /-- The top. -/
  top : ClosedOrientedManifold 2
  /-- The top in the ambient manifold. -/
  topMap : top.carrier → K.Ambient
  /-- The cobordism. -/
  bordism : BordismB K.surface top
  /-- The cobordism in the ambient manifold. -/
  incl : bordism.carrier → K.Ambient
  /-- The top is smooth. -/
  contMDiff_topMap : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ topMap
  /-- The top is injective. -/
  injective_topMap : Injective topMap
  /-- The top is the zero set of the defining function. -/
  range_topMap : range topMap = {z | K.level z = 0}
  /-- The inclusion is continuous. -/
  continuous_incl : Continuous incl
  /-- The inclusion is injective. -/
  injective_incl : Injective incl
  /-- Its image is the space of the handle. -/
  range_incl : range incl = K.space
  /-- Inside, it is a local diffeomorphism. -/
  regular_incl : ∀ b, K.level (incl b) < 0 → K.heightSq (incl b) < 1 →
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ incl b
  /-- The width of the collars. -/
  width : ℝ
  /-- It is positive. -/
  width_pos : 0 < width
  /-- The incoming collar is that of the bottom. -/
  incl_inCollar : ∀ p : EuclideanHalfSpace 1 × K.surface.carrier, p.1.1 0 < width →
    incl (bordism.inCollar p) = K.bottom (p.1.1 0, p.2)
  /-- The outgoing collar is the moving of the top. -/
  incl_outCollar : ∀ p : EuclideanHalfSpace 1 × top.carrier, p.1.1 0 < width →
    incl (bordism.outCollar p) = K.move (p.1.1 0, topMap p.2)
  /-- The moving reverses orientation near the top. -/
  preservesAt_move : ∀ y, (Manifold.lineOrientation.prod top.orientation).PreservesAt
    (-K.orientation) (fun q : ℝ × top.carrier => K.move (q.1, topMap q.2)) (0, y)

private theorem level_bottom {p : ℝ × K.surface.carrier} (hp : |p.1| < 1 / 4) :
    K.level (K.bottom p) < 0 ∧ (K.heightSq (K.bottom p) ≤ 1 ↔ 0 ≤ p.1) ∧
      9 / 16 ≤ K.heightSq (K.bottom p) := by
  have hm := K.bottom_mem_slabDomain (hp.trans (by norm_num))
  obtain ⟨h1, h2⟩ := K.bottomWeight_mem p.2
  obtain ⟨h3, h4⟩ := abs_lt.1 hp
  obtain ⟨h5, h6⟩ := cutoff_mem (K.footSq p.2)
  have h8 : K.bottomWeight p.2 * p.1 ≤ 1 / 4 := by nlinarith
  have h9 : 9 / 16 ≤ (K.bottomWeight p.2 * p.1 - 1) ^ 2 := by nlinarith
  rw [bottom, K.level_slabMap hm, K.heightSq_slabMap hm]
  refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩, h9⟩
  · by_contra hn
    have h7 : 0 < -(K.bottomWeight p.2 * p.1) := by nlinarith
    nlinarith
  · have h7 : K.bottomWeight p.2 * p.1 ≤ 1 / 4 := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ K.bottomWeight p.2 by linarith) h]

private theorem frontier_space_subset {L : ClosedOrientedManifold 2} {ι : L.carrier → K.Ambient}
    (hι : range ι = {z | K.level z = 0}) :
    frontier K.space ⊆ K.bottom '' {p | p.1 = 0} ∪
      (fun q : ℝ × L.carrier => K.move (q.1, ι q.2)) '' {p | p.1 = 0} := by
  intro z hz
  rcases frontier_inter_subset _ _ hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h0 : K.level z = 0 :=
      frontier_le_subset_eq K.contMDiff_level.continuous continuous_const h1
    obtain ⟨y, hy⟩ : z ∈ range ι := hι ▸ h0
    exact Or.inr ⟨(0, y), rfl, (K.move_zero _).trans hy⟩
  · have hh : K.heightSq z = 1 :=
      frontier_le_subset_eq K.contMDiff_heightSq.continuous continuous_const h2
    have key : ∀ u ∈ K.slabDomain, u.1 ^ 2 = 1 → K.slabMap u ∈ K.bottom '' {p | p.1 = 0} := by
      intro u hu h
      obtain ⟨h3, h4⟩ : -2 < u.1 ∧ u.1 < 0 := hu
      refine ⟨(0, u.2), rfl, ?_⟩
      rw [bottom, mul_zero, zero_sub]
      exact congrArg K.slabMap (Prod.ext (by nlinarith) rfl)
    rcases K.exists_eq z with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl (key u hu (by rwa [K.heightSq_slabMap hu] at hh))
    · rw [K.heightSq_tubeMap hu] at hh
      have hne : u.1 ≠ 0 := by rintro h; rw [h] at hh; norm_num at hh
      rw [K.tubeMap_eq_slabMap hu hne]
      refine Or.inl (key _ ?_ (by rw [sideMap_fst, neg_sq, sq_abs]; exact hh))
      show (K.sideMap u).1 ∈ Ioo (-2 : ℝ) 0
      rw [sideMap_fst]
      exact ⟨by linarith [hu.1], neg_neg_of_pos (abs_pos.2 hne)⟩

/-- **The space of a handle is a cobordism from the surface to the top.** -/
theorem nonempty_spaceBordism : Nonempty K.SpaceBordism := by
  have hsub : {z | K.level z = 0} ⊆ K.space := fun z hz => ⟨le_of_eq hz, by
    obtain ⟨w, m, -, -, hh, hl, -⟩ := K.exists_level_move z
    rw [hh]
    linarith [(cutoff_mem m).2, hl.symm.trans hz]⟩
  have hcpt : IsCompact {z | K.level z = 0} :=
    K.isCompact_space.of_isClosed_subset
      (isClosed_eq K.contMDiff_level.continuous continuous_const) hsub
  obtain ⟨L, ι, hιs, hιi, hιr, δ, hδ, hld, hinj, hori, hsgn⟩ :=
    exists_pushedLevel K.orientation K.contMDiff_level K.contMDiff_move K.move_zero hcpt
      fun z hz => K.exists_hasDerivAt_level_move hz
  -- the width of the collar of the bottom
  have hev : ∀ x, ∀ᶠ p in 𝓝 ((0 : ℝ), x),
      (Manifold.lineOrientation.prod K.surface.orientation).PreservesAt K.orientation
        K.bottom p := fun x =>
    (K.preservesAt_bottom x).eventually
      ((K.isLocalDiffeomorphAt_bottom (by norm_num)).contMDiffAt.of_le (by simp))
  obtain ⟨V, hVo, hV0, hV⟩ := mem_nhdsSet_iff_exists.1 (mem_nhdsSet_iff_forall.2
    (fun q (hq : q ∈ ({0} : Set ℝ) ×ˢ (univ : Set K.surface.carrier)) =>
      show {p | (Manifold.lineOrientation.prod K.surface.orientation).PreservesAt K.orientation
        K.bottom p} ∈ 𝓝 q by
        rw [show q = ((0 : ℝ), q.2) from Prod.ext hq.1 rfl]
        exact hev q.2))
  obtain ⟨u, v, huo, -, hu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hVo hV0
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 huo 0 (hu rfl)
  set η := min (1 / 4) (min δ δ₁) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min hδ hδ₁)
  have hl₁ : ∀ {t : ℝ}, |t| < η → |t| < 1 / 4 := fun h => h.trans_le (min_le_left _ _)
  have hl₂ : ∀ {t : ℝ}, |t| < η → |t| < δ := fun h =>
    h.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hl₃ : ∀ {t : ℝ}, |t| < η → |t| < δ₁ := fun h =>
    h.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hl₄ : ∀ {t : ℝ}, |t| < η → |t| < 1 := fun h => (hl₁ h).trans (by norm_num)
  have hbo : ∀ p : ℝ × K.surface.carrier, |p.1| < η →
      (Manifold.lineOrientation.prod K.surface.orientation).PreservesAt K.orientation
        K.bottom p := fun p hp =>
    hV (huv ⟨hball (by simpa using hl₃ hp), hv (mem_univ _)⟩)
  have habs : ∀ q : EuclideanHalfSpace 1, q.1 0 < η → |q.1 0| < η := fun q h => by
    rw [abs_of_nonneg q.2]
    exact h
  let β₂ : ℝ × L.carrier → K.Ambient := fun q => K.move (q.1, ι q.2)
  have hlev : ∀ y, K.level (ι y) = 0 := fun y => by
    have : ι y ∈ {z | K.level z = 0} := hιr ▸ mem_range_self y
    exact this
  obtain ⟨B, j, hj, hji, hjr, hjint, hjim, ε, hε, hin, hout⟩ :=
    BordismB.exists_of_bicollars K.orientation K.surface L K.bottom β₂ K.space hη0
      K.isCompact_space (fun z _ => BoundarylessManifold.isInteriorPoint)
      (fun p hp => K.isLocalDiffeomorphAt_bottom (hl₄ hp)) (fun p hp => hld p (hl₂ hp))
      (fun p hp q hq h => by
        have := K.injOn_slabMap (K.bottom_mem_slabDomain (hl₄ hp))
          (K.bottom_mem_slabDomain (hl₄ hq)) h
        exact K.bottomShear.injective this)
      (hinj.mono fun p hp => hl₂ hp)
      (disjoint_left.2 fun z ⟨p, hp, hpz⟩ ⟨q, _, hqz⟩ => by
        have h1 := (K.level_bottom (hl₁ hp)).2.2
        have h2 := K.heightSq_move_lt (hlev q.2) q.1
        rw [hpz] at h1
        rw [show K.move (q.1, ι q.2) = z from hqz] at h2
        linarith)
      (fun p hp => Manifold.Orientation.PreservesAt.halfCollar
        (hbo _ (habs p.1 hp))
        ((K.isLocalDiffeomorphAt_bottom (hl₄ (habs p.1 hp))).mdifferentiableAt (by simp)))
      (fun p hp => Manifold.Orientation.PreservesAt.halfCollar
        (hori _ (hl₂ (habs p.1 hp)))
        ((hld _ (hl₂ (habs p.1 hp))).mdifferentiableAt (by simp)))
      (fun p hp => ⟨fun h => (K.level_bottom (hl₁ hp)).2.1.1 h.2,
        fun h => ⟨(K.level_bottom (hl₁ hp)).1.le, (K.level_bottom (hl₁ hp)).2.1.2 h⟩⟩)
      (fun p hp => ⟨fun h => (hsgn p (hl₂ hp)).1 h.1, fun h => ⟨(hsgn p (hl₂ hp)).2 h,
        (K.heightSq_move_lt (hlev p.2) p.1).le.trans (by norm_num)⟩⟩)
      (K.frontier_space_subset hιr)
  refine ⟨⟨L, ι, B, j, hιs, hιi, hιr, hj.continuous, hji, hjr, fun b hl hh => ?_, ε, hε, hin, hout,
    fun y => hori (0, y) (by simpa using hδ)⟩⟩
  refine (hjint b ?_).1
  have hopen : IsOpen {z | K.level z < 0 ∧ K.heightSq z < 1} :=
    (isOpen_lt K.contMDiff_level.continuous continuous_const).inter
      (isOpen_lt K.contMDiff_heightSq.continuous continuous_const)
  have hz : j b ∈ interior K.space :=
    interior_maximal (t := {z | K.level z < 0 ∧ K.heightSq z < 1})
      (fun z hz => show K.level z ≤ 0 ∧ K.heightSq z ≤ 1 from ⟨le_of_lt hz.1, le_of_lt hz.2⟩)
      hopen ⟨hl, hh⟩
  obtain ⟨b', hb', he⟩ : j b ∈ j '' (𝓡∂ (2 + 1)).interior B.carrier := by rwa [hjim]
  exact hji he ▸ hb'

end BordismPresentation.ModularFunctor.HandleSite

end
