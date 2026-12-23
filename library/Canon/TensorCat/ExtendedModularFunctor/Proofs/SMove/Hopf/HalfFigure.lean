/-
The figure of a ball followed by a handle in the chart of the slab.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeGlued
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Lines
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Turned
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.CompositeMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Swap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.HalfMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Picture
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.CapBall

/-!
# The graph of a ball followed by a handle

In the chart of the slab the drawing in the ball continues along the three tracks over the holes
into the handle: the first up to the outgoing end, the two others up to the feet of the arc, which
carries the column of the handle.

## Main results

* `BordismPresentation.ModularFunctor.image_trackFigure`: tracks go to rods.
* `BordismPresentation.ModularFunctor.figure_fst_notMem_openCube`: the ends of a drawing are
  tracks at one height.
* `BordismPresentation.ModularFunctor.isLocalDiffeomorphAt_halfChart_trackPlace`,
  `preservesAt_halfChart_trackPlace`: the chart is regular along the tracks.
* `BordismPresentation.ModularFunctor.figure_ball_handle`: the graph of a ball and a handle.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Manifold
open CGP.UnitBall (flipHeight contDiff_flipHeight flipHeight_flipHeight)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The coordinates about a hole are coordinates of space. -/
def trackDiffeo (k : Fin 3) : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun := trackPlace k
  invFun x := ((((wordPlacement 3).slope k / 2)⁻¹ * (x.2.1 - (wordPlacement 3).pos k - 1 / 2) : ℝ) +
    ((1 / 2 - x.1 : ℝ) : ℂ) * Complex.I, x.2.2)
  left_inv p := by
    have := ((wordPlacement 3).slope_mem k k.2).1
    refine Prod.ext (Complex.ext ?_ ?_) rfl
    · simp [trackPlace]
      field_simp
      ring
    · simp [trackPlace]
  right_inv x := by
    have := ((wordPlacement 3).slope_mem k k.2).1
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [trackPlace]
    · simp [trackPlace]
      field_simp
      ring
  contMDiff_toFun :=
    ((contDiff_const.sub (Complex.imCLM.contDiff.comp contDiff_fst)).prodMk
      (((contDiff_const.add (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst))).add
        contDiff_const).prodMk contDiff_snd)).contMDiff
  contMDiff_invFun := by
    refine ((ContDiff.add (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_snd.fst.sub contDiff_const).sub contDiff_const))) ?_).prodMk
        contDiff_snd.snd).contMDiff
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul contDiff_const

@[simp]
theorem trackDiffeo_apply (k : Fin 3) (p : ℂ × ℝ) : trackDiffeo k p = trackPlace k p :=
  rfl

theorem mfderiv_trackPlace (k : Fin 3) (t : ℝ) (a : ℂ) (b : ℝ) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (trackPlace k) (0, t) (a, b) =
      ((-a.im, (wordPlacement 3).slope k / 2 * a.re, b) : ℝ × ℝ × ℝ) := by
  have h : HasFDerivAt (trackPlace (k : ℕ)) _ ((0 : ℂ), t) :=
    ((Complex.imCLM.hasFDerivAt.comp ((0 : ℂ), t) hasFDerivAt_fst).const_sub (1 / 2 : ℝ)).prodMk
      (((((Complex.reCLM.hasFDerivAt.comp ((0 : ℂ), t) hasFDerivAt_fst).const_mul
        ((wordPlacement 3).slope k / 2)).const_add ((wordPlacement 3).pos k)).add_const
          (1 / 2 : ℝ)).prodMk hasFDerivAt_snd)
  rw [mfderiv_eq_fderiv]
  show fderiv ℝ (trackPlace (k : ℕ)) ((0 : ℂ), t) ((a, b) : ℂ × ℝ) = _
  rw [h.fderiv]
  simp

theorem trackPlace_zero (k : ℕ) (t : ℝ) :
    trackPlace k (0, t) = (1 / 2, (wordPlacement 3).pos k + 1 / 2, t) := by
  simp [trackPlace]

section Tracks

variable {C : Type u} {Z : Type} [TopologicalSpace Z]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z]

theorem pushPoint_trackPlace {χ : ℝ × ℝ × ℝ → Z} (k : Fin 3) {t : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (trackPlace k (0, t)))
    (c d e : ℝ) (V : C) :
    pushPoint χ ((1 / 2, (wordPlacement 3).pos k + 1 / 2, t), (0, 0, c), (d, 0, e), V) =
      ⟨χ (trackPlace k (0, t)),
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (χ ∘ trackPlace k) (0, t) ((0 : ℂ), c),
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (χ ∘ trackPlace k) (0, t) (d • (-Complex.I : ℂ), e),
        V⟩ := by
  rw [mfderiv_comp _ h ((trackDiffeo k).mdifferentiable (by simp) _)]
  rw [← trackPlace_zero]
  refine figurePoint_ext rfl ?_ ?_ _
  · show mfderiv _ _ χ _ ((0, 0, c) : ℝ × ℝ × ℝ) =
      mfderiv _ _ χ _ (mfderiv _ _ (trackPlace k) (0, t) ((0 : ℂ), c))
    rw [mfderiv_trackPlace]
    simp
  · show mfderiv _ _ χ _ ((d, 0, e) : ℝ × ℝ × ℝ) =
      mfderiv _ _ χ _ (mfderiv _ _ (trackPlace k) (0, t) (d • (-Complex.I : ℂ), e))
    rw [mfderiv_trackPlace]
    simp

/-- **Tracks go to rods.** -/
theorem image_trackFigure {χ : ℝ × ℝ × ℝ → Z} (k : Fin 3) {I : Set ℝ} {V : C}
    [Category.{v} C]
    (h : ∀ t ∈ I, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ (trackPlace k (0, t))) :
    Figure.image (𝓡∂ (2 + 1)) χ (trackFigure k I V, ∅) = (rod (χ ∘ trackPlace k) I V, ∅) := by
  refine Prod.ext ?_ (by simp [Figure.image])
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, c, hc, d, hd, e, rfl⟩, rfl⟩
    exact ⟨t, ht, c, hc, d, hd, e, pushPoint_trackPlace k (h t ht) c d e V⟩
  · rintro ⟨t, ht, c, hc, d, hd, e, rfl⟩
    exact ⟨_, ⟨t, ht, c, hc, d, hd, e, rfl⟩, pushPoint_trackPlace k (h t ht) c d e V⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The ends of a drawing on a row are tracks at the height of the face.** -/
theorem figure_fst_notMem_openCube (top : Bool) {A B : Boundary C} (D : Diagram A B)
    {l : Fin 3 → C}
    (hpts : (if top then B else A).pts = range fun k : Fin 3 =>
      ((((1 / 2 : ℝ), (wordPlacement 3).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l k, true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hother : (if top then A else B).pts = ∅) :
    {z ∈ D.figure.1 | z.1 ∉ openCube} = ⋃ k : Fin 3, trackFigure k {level top} (l k) := by
  obtain ⟨δ, hδ, -, h1, h2, -⟩ := D.exists_collar_abs
  ext z
  simp only [mem_ofPred_eq, mem_iUnion, trackFigure, mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨hz, hc⟩
    obtain ⟨-, hlev, -⟩ := (D.mem_openCube_or_vertical_of_mem_figure hz).resolve_left hc
    obtain ⟨top', hh⟩ : ∃ top', z.1.2.2 = level top' := by
      rcases hlev with h | h
      exacts [⟨false, h⟩, ⟨true, h⟩]
    obtain ⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩ :=
      h1 top' z hz (by rw [hh, sub_self, abs_zero]; exact hδ.le)
    obtain rfl : top' = top := by
      by_contra hne
      rw [show (if top' then B else A) = (if top then A else B) by
        cases top <;> cases top' <;> simp_all] at ha
      exact (hother ▸ ha).elim
    rw [hpts] at ha
    obtain ⟨k, rfl⟩ := ha
    simp only at hh
    subst hh
    exact ⟨k, x, hx, y, hy, w, by simp [outward]⟩
  · rintro ⟨k, c, hc, d, hd, e, rfl⟩
    refine ⟨h2 top _
      ⟨_, hpts ▸ mem_range_self k, level top, by cases top <;> simp [level], c, hc, d, hd, e, ?_⟩
      (by simp [hδ.le]), fun h => ?_⟩
    · simp [outward]
    · cases top
      · exact lt_irrefl _ h.2.1
      · exact lt_irrefl _ h.2.2

end Tracks

section Ball

variable {M : CGP.UnitBall.Model}

/-- Over the disc of radius `2` of a face the cube runs along the rays of the ball. -/
theorem faceChart_eq_σ {p : ℝ × ℝ × ℝ} (hp : ‖faceCoord (p.1, p.2.1)‖ ≤ 2) :
    faceChart M p = M.σ (p.2.2 • spacePoint (spherePoint (faceCoord (p.1, p.2.1)))) := by
  rw [faceChart, ballChart, ballCone_eq, ← facePoint_eq_spherePoint hp]
  rfl

/-- Over the disc of radius `2` of a face the cube runs back along the rays of the ball. -/
theorem capChart_eq_σ {p : ℝ × ℝ × ℝ} (hp : ‖faceCoord (p.1, p.2.1)‖ ≤ 2) :
    capChart M p = M.σ ((1 - p.2.2) • spacePoint (spherePoint (faceCoord (p.1, p.2.1)))) := by
  rw [capChart, ballChart, ballCone_eq, ← facePoint_eq_spherePoint hp]
  rfl

theorem isLocalDiffeomorphAt_capChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (capChart M) p := by
  let e : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := flipHeight
      invFun := flipHeight
      left_inv := flipHeight_flipHeight
      right_inv := flipHeight_flipHeight
      contMDiff_toFun := contDiff_flipHeight.contMDiff
      contMDiff_invFun := contDiff_flipHeight.contMDiff }
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) M.W.carrier (e.isLocalDiffeomorph p)
      (isLocalDiffeomorphAt_faceChart (p := flipHeight p)
        ⟨by linarith [hp.2, show (flipHeight p).2.2 = 1 - p.2.2 from rfl],
          by linarith [hp.1, show (flipHeight p).2.2 = 1 - p.2.2 from rfl]⟩))
    (Eventually.of_forall fun x => ?_)
  show faceChart M (flipHeight x) = capChart M x
  simp [faceChart, capChart, ballChart, ballCone, coneTime, turnSpace, flipHeight, planeScale]

/-- A point on a ray short of the sphere is not in the end of the ball. -/
theorem σ_smul_notMem_outSeam {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (y : (ClosedOrientedManifold.sphere 2).carrier) :
    M.σ (s • spacePoint y) ∉ M.W.outCollar '' {p | p.1.1 0 = 0} := by
  intro h
  obtain ⟨x, hx⟩ := (mem_image_collar_zero_iff _ _).1 h
  have hx' : M.σ (s • spacePoint y) = M.σ ((1 : ℝ) • spacePoint x) :=
    hx.trans (σ_spacePoint x).symm
  rcases (σ_smul_spacePoint_eq_iff (Ico_subset_Icc_self hs) ⟨zero_le_one, le_rfl⟩).1 hx' with
    ⟨e, -⟩ | ⟨-, e⟩
  · exact hs.2.ne e
  · exact one_ne_zero e

/-- The rays run along the collar near the sphere. -/
theorem outCollar_eq_σ {u : ℝ} (hu : u ∈ Ico (0 : ℝ) (1 / 8))
    (y : (ClosedOrientedManifold.sphere 2).carrier) :
    M.W.outCollar (halfLineMk u, y) = M.σ ((1 - u) • spacePoint y) := by
  have hc : (halfLineMk u).1 0 = u := by simp [halfLineMk, hu.1]
  rw [← M.σ_ι (M.W.outCollar _), M.ι_outCollar _ (by rw [hc]; exact hu.2), hc]
  rfl

theorem norm_faceCoord_trackPlace_lt (k : Fin 3) {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) :
    ‖faceCoord ((trackPlace k p).1, (trackPlace k p).2.1)‖ < 2 := by
  rw [faceCoord_trackPlace, Placement.discMap_apply]
  have h1 := (wordPlacement 3).pos_mem k k.2
  have h2 := (wordPlacement 3).slope_mem k k.2
  have h3 := abs_le.1 (Complex.abs_re_le_norm p.1)
  have h4 := Complex.abs_im_le_norm p.1
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have h5 : |(wordPlacement 3).pos k + (wordPlacement 3).slope k / 2 * p.1.re| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  simp only
  linarith

/-- The glued circles are the last two, so the first one stays. -/
theorem keep_eq_order_zero {S T : ParametrizedSurface} {P : StandardSphere S 3}
    (G : Gluing S (P.order 2) (P.order 1) T) (j : T.index) : G.keep j = P.order 0 := by
  have h := G.range_keep ▸ mem_range_self j
  obtain ⟨k, hk⟩ := P.order.surjective (G.keep j)
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, ← hk, P.order.injective.eq_iff,
    not_or] at h
  rw [← hk]
  fin_cases k <;> simp_all

theorem range_keep_eq_order_zero {S T : ParametrizedSurface} {P : StandardSphere S 3}
    (G : Gluing S (P.order 2) (P.order 1) T) : range G.keep = {P.order 0} := by
  refine Subset.antisymm (range_subset_iff.2 (keep_eq_order_zero G)) (singleton_subset_iff.2 ?_)
  rw [G.range_keep]
  simp

end Ball

section HandleSpace

variable {M : CGP.UnitBall.Model} {S T : ParametrizedSurface} {P : StandardSphere S 3}
  {G : Gluing S (P.order 2) (P.order 1) T} {Y : SmoothModel T}
  {B : BordismB (wordModel P).surface Y.surface}
  {Z : BordismB (ClosedOrientedManifold.empty 2) Y.surface} {jb : M.W.carrier → Z.carrier}
  {jh : B.carrier → Z.carrier} {q : (wordModel P).surface.carrier × ℝ → B.carrier}
  (hq : IsHandleMap G (wordModel P) Y B q (1 / 4)) (hg : BordismB.IsGluing M.W B Z jb jh)

/-- In the ball the chart is the cube of the ball. -/
theorem eventually_halfChart_eq_faceChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab)
    (hn : ‖faceCoord (p.1, p.2.1)‖ < 2) :
    halfChart M jb jh q =ᶠ[𝓝 p] jb ∘ faceChart M := by
  filter_upwards [isOpen_coneSlab.mem_nhds hp,
    (isOpen_lt (contDiff_faceCoord.continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)).norm continuous_const).mem_nhds hn] with x hx hx'
  show halfMap M jb jh q _ = jb (faceChart M x)
  rw [halfMap_of_nonpos _ (by linarith [hx.2]), faceChart_eq_σ hx'.le, add_sub_cancel]

theorem faceChart_notMem_outSeam {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab)
    (hn : ‖faceCoord (p.1, p.2.1)‖ < 2) :
    faceChart M p ∉ M.W.outCollar '' {p | p.1.1 0 = 0} := by
  rw [faceChart_eq_σ hn.le]
  exact σ_smul_notMem_outSeam ⟨hp.1.le, hp.2⟩ _

include hg in
/-- In the ball the chart is regular. -/
theorem isLocalDiffeomorphAt_halfChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab)
    (hn : ‖faceCoord (p.1, p.2.1)‖ < 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (halfChart M jb jh q) p :=
  isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (isLocalDiffeomorphAt_faceChart hp)
      (hg.isLocalDiffeomorphAt_left _ (faceChart_notMem_outSeam hp hn)))
    (eventually_halfChart_eq_faceChart hp hn).symm

include hg in
/-- In the ball the chart preserves orientation. -/
theorem preservesAt_halfChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab)
    (hn : ‖faceCoord (p.1, p.2.1)‖ < 2) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt Z.orientation
      (halfChart M jb jh q) p := by
  refine ((hg.preservesAt_left _ (faceChart_notMem_outSeam hp hn)).comp
    (preservesAt_faceChart M hp)
    ((hg.isLocalDiffeomorphAt_left _ (faceChart_notMem_outSeam hp hn)).mdifferentiableAt
      (by simp))
    ((isLocalDiffeomorphAt_faceChart hp).mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (eventually_halfChart_eq_faceChart hp hn).symm

include hq hg in
/-- Above the seam the lines over the holes are those of the handle. -/
theorem halfChart_trackPlace_of_one_le (k : Fin 3) {w : ℂ} (hw : ‖w‖ ≤ 1) {t : ℝ}
    (ht : 1 ≤ t) : halfChart M jb jh q (trackPlace k (w, t)) =
      jh (q ((wordModel P).disc (P.order k) w, t - 1)) := by
  exact (halfChart_trackPlace P k jb jh q hw t).trans
    (halfMap_of_nonneg hq hg _ (by linarith))

include hq hg in
/-- About the seam the lines over the holes are the two-sided collar. -/
theorem eventually_bicollar_eq_halfChart (k : Fin 3) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4)) :
    ∀ᶠ w in 𝓝 (z, (0 : ℝ)),
      bicollar M.W B jb jh (w.2, (wordModel P).disc (P.order k) w.1) =
        halfChart M jb jh q (trackPlace k (w.1, w.2 + 1)) := by
  obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
  filter_upwards [(isOpen_ball.prod (isOpen_Ioo (a := -(1 / 8 : ℝ)) (b := δ))).mem_nhds
    (show (z, (0 : ℝ)) ∈ _ from ⟨hz, by norm_num, hδ⟩)] with w hw
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hn : ‖w.1‖ ≤ 1 := (mem_ball_zero_iff.1 hw1).le.trans (by norm_num)
  rw [halfChart_trackPlace P k jb jh q hn, add_sub_cancel_right]
  rcases le_total w.2 0 with h | h
  · refine (IsGluing.bicollar_of_nonpos h _).trans
      (Eq.trans ?_ (halfMap_of_nonpos _ h).symm)
    exact congrArg jb ((outCollar_eq_σ ⟨by linarith, by linarith⟩ _).trans
      (by rw [sub_neg_eq_add]))
  · refine (hg.bicollar_of_nonneg h _).trans
      (Eq.trans ?_ (halfMap_of_nonneg hq hg _ h).symm)
    exact congrArg jh (hin _ _ hw1 _ ⟨h, hw3⟩).symm

include hq hg in
/-- The lines over the holes are regular through the seam. -/
theorem isLocalDiffeomorphAt_halfLine (k : Fin 3) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (halfChart M jb jh q ∘ trackPlace k) p := by
  obtain ⟨z, t⟩ := p
  obtain ⟨hz, ht0, ht2⟩ := hp
  have hz1 : ‖z‖ < 1 := (mem_ball_zero_iff.1 hz).trans (by norm_num)
  rcases lt_trichotomy t 1 with h | rfl | h
  · exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
      ((trackDiffeo k).isLocalDiffeomorph (z, t))
      (isLocalDiffeomorphAt_halfChart hg (p := trackPlace k (z, t)) ⟨ht0, h⟩
        (norm_faceCoord_trackPlace_lt k (p := (z, t)) hz1))
  · have h0 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun p : ℂ × ℝ => (p.2 - 1, (wordModel P).disc (P.order k) p.1)) (z, 1) := by
      have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
          (fun p : ℂ × ℝ => (p.2 - 1, p.1)) (z, 1) :=
        ({ toFun := fun p => (p.2 - 1, p.1)
           invFun := fun p => (p.2, p.1 + 1)
           left_inv := fun p => Prod.ext rfl (sub_add_cancel p.2 1)
           right_inv := fun p => Prod.ext (add_sub_cancel_right p.1 1) rfl
           contMDiff_toFun := ((contDiff_snd.sub contDiff_const).contMDiff).prodMk
             contDiff_fst.contMDiff
           contMDiff_invFun := contMDiff_snd.prodMk_space
             ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst) } :
          (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)⟯ (ℝ × ℂ)).isLocalDiffeomorph _
      exact IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × (wordModel P).surface.carrier)
        (g := Prod.map id ((wordModel P).disc (P.order k))) h1
        (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
          ((wordModel P).smooth (P.order k) z (ball_subset_ball (by norm_num) hz)))
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier h0 (g := bicollar M.W B jb jh)
        (by rw [sub_self]; exact hg.isLocalDiffeomorphAt_bicollar _)) ?_
    have hc : Tendsto (fun p : ℂ × ℝ => (p.1, p.2 - 1)) (𝓝 (z, 1)) (𝓝 (z, 0)) :=
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).tendsto' _ _ (by simp)
    filter_upwards [hc.eventually (eventually_bicollar_eq_halfChart hq hg k hz)] with w hw
    simp only [sub_add_cancel] at hw
    exact hw
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
        ((liftDiffeo (-1)).isLocalDiffeomorph (z, t))
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
          (hq.regular_disc (P.order k) (p := (z, t + -1)) ⟨hz, by linarith, by linarith⟩)
          (hg.isLocalDiffeomorphAt_right _ fun h' => ?_))) ?_
    · obtain ⟨x, hx⟩ := (mem_image_collar_zero_iff _ _).1 h'
      rcases (hq.eq_iff (_, t + -1) ⟨trivial, by linarith, by linarith⟩ (x, 0)
        ⟨trivial, le_rfl, zero_le_one⟩).1 (hx.trans (hq.bottom x).symm) with e | ⟨-, e, -⟩
      · exact absurd (congrArg Prod.snd e) (by simp only; linarith)
      · exact zero_ne_one e
    · filter_upwards [(isOpen_ball.prod (isOpen_Ioi (a := (1 : ℝ)))).mem_nhds
        (show (z, t) ∈ ball (0 : ℂ) 1 ×ˢ Ioi 1 from ⟨mem_ball_zero_iff.2 hz1, h⟩)] with w hw
      exact (halfChart_trackPlace_of_one_le hq hg k (mem_ball_zero_iff.1 hw.1).le hw.2.le).symm

include hq hg in
/-- The chart is regular along the tracks. -/
theorem isLocalDiffeomorphAt_halfChart_trackPlace (k : Fin 3) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (halfChart M jb jh q)
      (trackPlace k p) := by
  have h := isLocalDiffeomorphAt_halfLine hq hg k hp
  rw [show p = (trackDiffeo k).symm (trackPlace k p) from
    ((trackDiffeo k).symm_apply_apply p).symm] at h
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
      ((trackDiffeo k).symm.isLocalDiffeomorph (trackPlace k p)) h)
    (Eventually.of_forall fun x => ?_)
  exact congrArg (halfChart M jb jh q) ((trackDiffeo k).apply_symm_apply x)

include hq hg in
/-- The chart preserves orientation along the tracks. -/
theorem preservesAt_halfChart_trackPlace (k : Fin 3) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt Z.orientation
      (halfChart M jb jh q) (trackPlace k p) := by
  have h0 : ((0 : ℂ), (1 / 2 : ℝ)) ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2 :=
    ⟨mem_ball_self (by norm_num), by norm_num, by norm_num⟩
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) (U := trackPlace k '' (ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2)) ?_ ?_
    (mem_image_of_mem _ h0) ?_ (mem_image_of_mem _ hp)
  · exact (((convex_ball (0 : ℂ) (1 / 4)).prod (convex_Ioo (0 : ℝ) 2)).isPreconnected).image _
      (trackDiffeo k).continuous.continuousOn
  · rintro _ ⟨x, hx, rfl⟩
    exact isLocalDiffeomorphAt_halfChart_trackPlace hq hg k hx
  · exact preservesAt_halfChart hg (p := trackPlace k ((0 : ℂ), (1 / 2 : ℝ)))
      ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
      (norm_faceCoord_trackPlace_lt k (by simp))

include hq hg in
/-- The line over the first hole leaves along the outgoing collar of the handle. -/
theorem exists_outCollar_eq_halfChart : ∃ δ > (0 : ℝ), ∀ j, ∀ w ∈ ball (0 : ℂ) (1 / 4),
    ∀ u ∈ Ico 0 δ, jh (B.outCollar (halfLineMk u, Y.disc j w)) =
      halfChart M jb jh q (trackPlace (0 : Fin 3) (w, 2 - u)) := by
  obtain ⟨δ, hδ, hout⟩ := hq.eq_outCollar
  refine ⟨min δ 1, lt_min hδ one_pos, fun j w hw u hu => ?_⟩
  rw [halfChart_trackPlace_of_one_le hq hg 0
      ((mem_ball_zero_iff.1 hw).le.trans (by norm_num))
      (by linarith [hu.2, min_le_right δ 1]),
    show 2 - u - 1 = 1 - u by ring]
  rw [← keep_eq_order_zero G j]
  exact congrArg jh (hout j w hw u ⟨hu.1, hu.2.trans_le (min_le_left δ 1)⟩).symm

include hq hg in
/-- The coordinates about the arc are regular in the glued space. -/
theorem isLocalDiffeomorphAt_arcMap_right {p : ℂ × ℝ} (hp : p ∈ arcNhd) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (arcMap (wordModel P) (P.order 2) (P.order 1) (jh ∘ q)) p := by
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
      (hq.regular_arc p ⟨hp.1, Ioo_subset_Ioo (by norm_num) (by norm_num) hp.2⟩)
      (hg.isLocalDiffeomorphAt_right _ fun h' => ?_))
    (Eventually.of_forall fun x => apply_ite jh _ _ _)
  obtain ⟨x, hx⟩ := (mem_image_collar_zero_iff _ _).1 h'
  have key : ∀ (y : (wordModel P).surface.carrier) (t : ℝ), t ∈ Ioc (0 : ℝ) 1 →
      q (y, t) ≠ B.inEnd x := fun y t ht e => by
    rcases (hq.eq_iff (y, t) ⟨trivial, Ioc_subset_Icc_self ht⟩ (x, 0)
      ⟨trivial, le_rfl, zero_le_one⟩).1 (e.trans (hq.bottom x).symm) with e' | ⟨-, e', -⟩
    · exact ht.1.ne' (congrArg Prod.snd e')
    · exact zero_ne_one e'
  unfold arcMap at hx
  split_ifs at hx with hle
  · exact key _ p.2 ⟨by linarith [hp.2.1], hle⟩ hx
  · exact key _ (2 - p.2) ⟨by linarith [hp.2.2], by linarith [not_le.1 hle]⟩ hx

end HandleSpace

section HandleFigure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : CGP.UnitBall.Model} {S T : ParametrizedSurface} {P : StandardSphere S 3}
  {G : Gluing S (P.order 2) (P.order 1) T} {Y : SmoothModel T} {lS : S.index → C}
  {l : T.index → C} {B : Boundary C}

/-- **The graph of a ball followed by a handle**: in the chart of the slab it is the drawing, the
tracks above it and the column of the arc. -/
theorem figure_ball_handle (Da : Diagram (Boundary.empty : Boundary C) B)
    (hB : B.pts = range fun k : Fin 3 =>
      ((((1 / 2 : ℝ), (wordPlacement 3).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lS (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    {W : DecoratedCobordism ((wordModel P).decorate lS) (Y.decorate l)}
    {q : (wordModel P).surface.carrier × ℝ → W.toBordismB.carrier}
    (hq : IsHandleMap G (wordModel P) Y W.toBordismB q (1 / 4))
    {V X X' : C} {E : RibbonDiagramB C (.of (X', true)) (.of (X, false))}
    (hfig : W.graph.figure =
      handleFigure (wordModel P) (P.order 2) (P.order 1) q (range G.keep) lS (1 / 4) E)
    (hV : lS (P.order 0) = V) (hX : lS (P.order 1) = X) (hX' : lS (P.order 2) = X')
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) (Y.decorate l)}
    {jb : ((drawnBall M Da).relabelOut
      ((wordPlacement 3).placeIso P B lS hB)).toBordismB.carrier → Z.toBordismB.carrier}
    {jh : W.toBordismB.carrier → Z.toBordismB.carrier}
    (hg : BordismB.IsGluing
      ((drawnBall M Da).relabelOut ((wordPlacement 3).placeIso P B lS hB)).toBordismB
      W.toBordismB Z.toBordismB jb jh)
    (hsupp : Z.graph.support =
      jb '' ((drawnBall M Da).relabelOut ((wordPlacement 3).placeIso P B lS hB)).graph.support ∪
        jh '' W.graph.support)
    (hfst : {z ∈ Z.graph.figure.1 | z.1 ∉ range (jb ∘
        ((drawnBall M Da).relabelOut ((wordPlacement 3).placeIso P B lS hB)).toBordismB.outEnd)} =
      (((drawnBall M Da).relabelOut
          ((wordPlacement 3).placeIso P B lS hB)).graph.figure.map jb).1 ∪
        (W.graph.figure.map jh).1)
    (hsnd : Z.graph.figure.2 =
      (((drawnBall M Da).relabelOut
          ((wordPlacement 3).placeIso P B lS hB)).graph.figure.map jb).2 ∪
        (W.graph.figure.map jh).2) :
    Z.graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (halfChart M jb jh q)
        (Da.figure ⊔ (trackFigure 0 (Ioo 1 2) V ∪ trackFigure 1 (Ioc 1 (5 / 4)) X ∪
          trackFigure 2 (Ioc 1 (5 / 4)) X', ∅)) ⊔
      Figure.image (𝓡∂ (2 + 1)) (arcChart (wordModel P) (P.order 2) (P.order 1) (jh ∘ q) (1 / 4))
        (columnFigure E) := by
  subst hV hX hX'
  have hg' : BordismB.IsGluing M.W W.toBordismB Z.toBordismB jb jh := hg
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4) := mem_ball_self (by norm_num)
  have hjb : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jb w := fun w =>
    (hg'.contMDiff_left w).mdifferentiableAt (by simp)
  have hjh : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jh w := fun w =>
    (hg'.contMDiff_right w).mdifferentiableAt (by simp)
  set L : Fin 3 → ℂ × ℝ → Z.toBordismB.carrier := fun k => halfChart M jb jh q ∘ trackPlace k
  have hdL : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 2,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (L k) (0, t) := fun k t ht =>
    (isLocalDiffeomorphAt_halfLine hq hg' k (p := ((0 : ℂ), t)) ⟨h0, ht⟩).mdifferentiableAt
      (by simp)
  have hdχ : ∀ k : Fin 3, ∀ t ∈ Ioo (0 : ℝ) 2, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (halfChart M jb jh q) (trackPlace k (0, t)) := fun k t ht =>
    (isLocalDiffeomorphAt_halfChart_trackPlace hq hg' k (p := ((0 : ℂ), t))
      ⟨h0, ht⟩).mdifferentiableAt (by simp)
  have hd : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord (wordModel P) i q) (0, t) :=
    fun i t ht => (hq.regular_disc i (p := ((0 : ℂ), t)) ⟨h0, ht⟩).mdifferentiableAt (by simp)
  -- the ball
  have hball : BordismFigure.map jb
      ((drawnBall M Da).relabelOut ((wordPlacement 3).placeIso P B lS hB)).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (halfChart M jb jh q)
        ({z ∈ Da.figure.1 | z.1 ∈ openCube}, Da.figure.2) := by
    rw [show ((drawnBall M Da).relabelOut ((wordPlacement 3).placeIso P B lS hB)).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (faceChart M) ({z ∈ Da.figure.1 | z.1 ∈ openCube}, Da.figure.2)
      from figure_drawnGraph M Da]
    refine (map_figureImage (faceChart M) jb
      (({z ∈ Da.figure.1 | z.1 ∈ openCube}, Da.figure.2) : Figure C)
      (fun z (hz : z ∈ Da.figure.1 ∧ z.1 ∈ openCube) =>
        (isLocalDiffeomorphAt_faceChart (p := z.1) ⟨hz.2.2.1, hz.2.2.2⟩).mdifferentiableAt
          (by simp))
      fun z _ => hjb _).trans
        (figureImage_congr (fun z hz => ?_) fun w hw t => ?_)
    · exact (eventually_halfChart_eq_faceChart (p := z.1) ⟨hz.2.2.1, hz.2.2.2⟩
        (norm_faceCoord_lt hz.2.1)).symm
    · have hm : w.1 t ∈ openCube := Da.range_subset_openCube_of_mem_figure hw ⟨t, rfl⟩
      exact (eventually_halfChart_eq_faceChart (p := w.1 t) ⟨hm.2.1, hm.2.2⟩
        (norm_faceCoord_lt hm.1)).self_of_nhds.symm
  -- the ribbons of the handle
  have hA : ∀ (k : Fin 3) (H : Set ℝ), H ⊆ Ioo 0 1 → ∀ c : C,
      (fun z => (⟨jh z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jh z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jh z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord (wordModel P) (P.order k) q) H c =
      rod (L k) ((fun t => t + 1) '' H) c := fun k H hH c => by
    refine image_rod (fun t _ => hjh _) (fun t ht => hd _ t (hH ht))
      (fun t ht => hdL k _ ⟨by linarith [(hH ht).1], by linarith [(hH ht).2]⟩)
      (fun t _ => ⟨1, one_pos, (hasDerivAt_id t).add_const 1⟩) fun t ht => ?_
    filter_upwards [(isOpen_ball.prod (isOpen_Ioi (a := (0 : ℝ)))).mem_nhds
      (show ((0 : ℂ), t) ∈ ball (0 : ℂ) 1 ×ˢ Ioi 0 from ⟨by simp, (hH ht).1⟩)] with w hw
    show jh (q _) = halfChart M jb jh q (trackPlace k (w.1, w.2 + 1))
    rw [halfChart_trackPlace_of_one_le hq hg' k (mem_ball_zero_iff.1 hw.1).le
      (by linarith [show (0 : ℝ) < w.2 from hw.2]), add_sub_cancel_right]
  -- the seam
  have hseamd : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (fun p => bicollar M.W W.toBordismB jb jh (p.2, (wordModel P).disc i p.1)) (0, 0) :=
    fun i => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun p : ℂ × ℝ => (p.2, (wordModel P).disc i p.1)) ((0 : ℂ), (0 : ℝ)) :=
      differentiableAt_snd.mdifferentiableAt.prodMk
        (MDifferentiableAt.comp (g := (wordModel P).disc i) (f := Prod.fst) ((0 : ℂ), (0 : ℝ))
          (((wordModel P).isLocalDiffeomorphAt_disc i
            (mem_ball_self (by norm_num) : (0 : ℂ) ∈ _)).mdifferentiableAt (by simp))
          differentiableAt_fst.mdifferentiableAt)
    exact ((hg'.contMDiff_bicollar _).mdifferentiableAt (by simp)).comp ((0 : ℂ), (0 : ℝ)) h1
  have hseam : ribbonsOver (bicollar M.W W.toBordismB jb jh)
      ((wordModel P).decorate lS).marks {0} = ⋃ k, rod (L k) {1} (lS (P.order k)) := by
    refine (ribbonsOver_marks (wordModel P) _ lS 0 hseamd).trans
      ((P.order.surjective.iUnion_comp _).symm.trans (iUnion_congr fun k => ?_))
    refine (rod_comp (Γ' := L k) (φ := fun t => t + 1)
      (fun t ht => (show t = 0 from ht) ▸ hseamd _)
      (fun t ht => by
        obtain rfl : t = 0 := ht
        exact hdL k _ ⟨by norm_num, by norm_num⟩)
      (fun t _ => ⟨1, one_pos, (hasDerivAt_id t).add_const 1⟩) (fun t ht => ?_)).trans
      (congrArg (fun I => rod (L k) I (lS (P.order k)))
        (show (fun t : ℝ => t + 1) '' {0} = ({1} : Set ℝ) by rw [image_singleton, zero_add]))
    obtain rfl : t = 0 := ht
    exact eventually_bicollar_eq_halfChart hq hg' k h0
  -- the column
  have hsub : arcNhd ⊆ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2 :=
    prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))
  have hcol : BordismFigure.map jh (Figure.image (𝓡∂ (2 + 1))
        (arcChart (wordModel P) (P.order 2) (P.order 1) q (1 / 4)) (columnFigure E)) =
      Figure.image (𝓡∂ (2 + 1)) (arcChart (wordModel P) (P.order 2) (P.order 1) (jh ∘ q) (1 / 4))
        (columnFigure E) :=
    map_arcColumn (wordModel P) E
      (fun p hp => (hq.regular_arc p (hsub hp)).mdifferentiableAt (by simp))
      (fun p _ => hjh _) fun p _ => apply_ite jh _ _ _
  have hlow : Ioc (0 : ℝ) (1 / 4) ⊆ Ioo 0 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hfeet : ({(wordModel P).mark (P.order 2) (lS (P.order 2)),
      (wordModel P).mark (P.order 1) (lS (P.order 1))} : Set _) =
      (fun i => (wordModel P).mark i (lS i)) '' {P.order 2, P.order 1} := by rw [image_pair]
  have hW : (W.graph.figure.map jh).1 = rod (L 0) (Ioo 1 2) (lS (P.order 0)) ∪
      (rod (L 2) (Ioc 1 (5 / 4)) (lS (P.order 2)) ∪ rod (L 1) (Ioc 1 (5 / 4)) (lS (P.order 1))) ∪
      (Figure.image (𝓡∂ (2 + 1)) (arcChart (wordModel P) (P.order 2) (P.order 1) (jh ∘ q) (1 / 4))
        (columnFigure E)).1 := by
    rw [hfig, handleFigure, hfeet, range_keep_eq_order_zero, ← hcol]
    refine Eq.trans (image_union _ _ _) (congrArg (· ∪ _) ?_)
    refine Eq.trans (image_union _ _ _) (congrArg₂ (· ∪ ·) ?_ ?_)
    · rw [verticalPart_marks _ q _ lS _ fun i _ t ht => hd i t ht, biUnion_singleton,
        hA 0 _ Subset.rfl, image_add_const_Ioo]
      norm_num
    · rw [verticalPart_marks _ q _ lS _ fun i _ t ht => hd i t (hlow ht), biUnion_insert,
        biUnion_singleton, image_union, hA 2 _ hlow, hA 1 _ hlow, image_add_const_Ioc]
      norm_num
  -- assembly
  rw [DecoratedCobordism.figure_eq_of_isGluing hg hsupp hfst hsnd, hball]
  have htop := figure_fst_notMem_openCube true Da (l := fun k => lS (P.order k)) hB rfl
  have himage : ∀ (k : Fin 3) (I : Set ℝ), I ⊆ Ioo 0 2 → ∀ c : C,
      pushPoint (halfChart M jb jh q) '' trackFigure k I c = rod (L k) I c := fun k I hI c =>
    congrArg Prod.fst (image_trackFigure k fun t ht => hdχ k t (hI ht))
  have hone : ({level true} : Set ℝ) ⊆ Ioo 0 2 := by
    simp [level]
  have hIoc : Ioc (1 : ℝ) (5 / 4) ⊆ Ioo 0 2 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIoo : Ioo (1 : ℝ) 2 ⊆ Ioo 0 2 := Ioo_subset_Ioo zero_le_one le_rfl
  refine Prod.ext ?_ ?_
  · show pushPoint (halfChart M jb jh q) '' {z ∈ Da.figure.1 | z.1 ∈ openCube} ∪
        ((W.graph.figure.map jh).1 ∪ ribbonsOver _ _ {0}) =
      pushPoint (halfChart M jb jh q) '' (Da.figure.1 ∪
        (trackFigure 0 (Ioo 1 2) _ ∪ trackFigure 1 (Ioc 1 (5 / 4)) _ ∪
          trackFigure 2 (Ioc 1 (5 / 4)) _)) ∪ _
    have hsplit : Da.figure.1 = {z ∈ Da.figure.1 | z.1 ∈ openCube} ∪
        ⋃ k : Fin 3, trackFigure k {level true} (lS (P.order k)) := by
      rw [← htop]
      ext z
      simp only [mem_union, mem_ofPred_eq]
      tauto
    conv_rhs => rw [hsplit]
    rw [hW, image_union, image_union, image_union, image_union, image_iUnion]
    have hs' := hseam
    rw [show ribbonsOver (bicollar _ W.toBordismB jb jh) _ {(0 : ℝ)} = _ from hs',
      iUnion_congr fun k => himage k _ hone _,
      show pushPoint (halfChart M jb jh q) '' trackFigure 0 (Ioo 1 2) _ = _ from
        himage 0 _ hIoo _,
      show pushPoint (halfChart M jb jh q) '' trackFigure 1 (Ioc 1 (5 / 4)) _ = _ from
        himage 1 _ hIoc _,
      show pushPoint (halfChart M jb jh q) '' trackFigure 2 (Ioc 1 (5 / 4)) _ = _ from
        himage 2 _ hIoc _]
    simp only [level, if_true]
    ac_rfl
  · show _ ∪ ((W.graph.figure.map jh).2 ∪ ∅) = _ ∪ _
    rw [hfig, handleFigure, ← hcol, union_empty]
    show _ ∪ _ '' ((∅ ∪ ∅) ∪ _) = _
    simp only [empty_union]
    exact congrArg₂ (· ∪ ·) (congrArg (fun F => (Figure.image (𝓡∂ (2 + 1))
      (halfChart M jb jh q) (Da.figure.1, F)).2) (union_empty _).symm) rfl

end HandleFigure

end BordismPresentation.ModularFunctor

end
