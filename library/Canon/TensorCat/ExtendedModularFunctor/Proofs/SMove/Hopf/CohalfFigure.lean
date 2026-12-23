/-
The figure of a reversed handle followed by a ball read backwards in the chart of the slab.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.HalfFigure

/-!
# The graph of a reversed handle followed by a ball read backwards

The chart of the slab read upside down carries the drawing in the ball read backwards; below it
the three tracks run through the reversed handle, the first from the incoming end, the two others
from the feet of the arc, which carries the column of the reversed handle.

## Main results

* `BordismPresentation.ModularFunctor.isLocalDiffeomorphAt_cohalfChart_trackPlace`: the chart
  is regular along the tracks.
* `BordismPresentation.ModularFunctor.figure_cohandle_cap`: the graph.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Manifold
open CGP.UnitBall (flipHeight)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

section CohandleSpace

variable {M : CGP.UnitBall.Model} {S T : ParametrizedSurface} {P : StandardSphere S 3}
  {G : Gluing S (P.order 2) (P.order 1) T} {Y : SmoothModel T}
  {B : BordismB Y.surface (wordModel P).surface}
  {Z : BordismB Y.surface (ClosedOrientedManifold.empty 2)} {j₁ : B.carrier → Z.carrier}
  {j₂ : M.W.carrier → Z.carrier} {q : (wordModel P).surface.carrier × ℝ → B.carrier}
  (hq : IsHandleMap G (wordModel P) Y (BordismB.reverse B) q (1 / 4))
  (hg : BordismB.IsGluing B M.W.reverse Z j₁ j₂)

/-- The upside down chart over the coordinates of a hole. -/
theorem cohalfChart_trackPlace (k : Fin 3) {w : ℂ} (hw : ‖w‖ ≤ 1) (h : ℝ) :
    (halfChart M j₂ j₁ q ∘ flipHeight) (trackPlace k (w, h)) =
      halfMap M j₂ j₁ q ((wordModel P).disc (P.order k) w, -h) :=
  (halfChart_trackPlace P k j₂ j₁ q hw (1 - h)).trans (by rw [sub_sub_cancel_left])

include hq hg in
/-- Below the seam the map of the cylinder is that of the reversed handle. -/
theorem halfMap_reverse_of_nonneg (y : (ClosedOrientedManifold.sphere 2).carrier) {t : ℝ}
    (ht : 0 ≤ t) : halfMap M j₂ j₁ q (y, t) = j₁ (q (y, t)) := by
  rcases ht.eq_or_lt with rfl | h
  · refine (if_pos le_rfl).trans ?_
    show j₂ (M.σ ((1 + (0 : ℝ)) • spacePoint y)) = _
    rw [add_zero, σ_spacePoint]
    exact ((hg.eq_iff _ _).2 ⟨y, hq.bottom y, rfl⟩).symm
  · exact if_neg (not_le.2 h)

/-- In the ball the chart is the cube of the ball read backwards. -/
theorem eventually_cohalfChart_eq_capChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab)
    (hn : ‖faceCoord (p.1, p.2.1)‖ < 2) :
    halfChart M j₂ j₁ q ∘ flipHeight =ᶠ[𝓝 p] j₂ ∘ capChart M := by
  filter_upwards [isOpen_coneSlab.mem_nhds hp,
    (isOpen_lt (contDiff_faceCoord.continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)).norm continuous_const).mem_nhds hn] with x hx hx'
  show halfMap M j₂ j₁ q (_, 1 - x.2.2 - 1) = j₂ (capChart M x)
  refine (if_pos (show 1 - x.2.2 - 1 ≤ 0 by linarith [hx.1])).trans (congrArg j₂ ?_)
  rw [capChart_eq_σ hx'.le, add_sub_cancel]
  rfl

theorem capChart_notMem_inSeam {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab)
    (hn : ‖faceCoord (p.1, p.2.1)‖ < 2) :
    capChart M p ∉ M.W.outCollar '' {p | p.1.1 0 = 0} := by
  rw [capChart_eq_σ hn.le]
  exact σ_smul_notMem_outSeam ⟨by linarith [hp.2], by linarith [hp.1]⟩ _

include hg in
/-- In the ball the chart is regular. -/
theorem isLocalDiffeomorphAt_cohalfChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab)
    (hn : ‖faceCoord (p.1, p.2.1)‖ < 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (halfChart M j₂ j₁ q ∘ flipHeight) p :=
  isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (isLocalDiffeomorphAt_capChart hp)
      (hg.isLocalDiffeomorphAt_right _ (capChart_notMem_inSeam hp hn)))
    (eventually_cohalfChart_eq_capChart hp hn).symm

include hq hg in
/-- Below the seam the lines over the holes are those of the reversed handle. -/
theorem cohalfChart_trackPlace_of_le_zero (k : Fin 3) {w : ℂ} (hw : ‖w‖ ≤ 1) {h : ℝ}
    (hh : h ≤ 0) : (halfChart M j₂ j₁ q ∘ flipHeight) (trackPlace k (w, h)) =
      j₁ (q ((wordModel P).disc (P.order k) w, -h)) :=
  (cohalfChart_trackPlace k hw h).trans
    (halfMap_reverse_of_nonneg hq hg _ (neg_nonneg.2 hh))

include hq hg in
/-- About the seam the lines over the holes are the two-sided collar. -/
theorem eventually_bicollar_eq_cohalfChart (k : Fin 3) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1 / 4)) :
    ∀ᶠ w in 𝓝 (z, (0 : ℝ)),
      bicollar B M.W.reverse j₁ j₂ (w.2, (wordModel P).disc (P.order k) w.1) =
        (halfChart M j₂ j₁ q ∘ flipHeight) (trackPlace k w) := by
  obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
  filter_upwards [(isOpen_ball.prod (isOpen_Ioo (a := -δ) (b := (1 / 8 : ℝ)))).mem_nhds
    (show (z, (0 : ℝ)) ∈ _ from ⟨hz, by linarith, by norm_num⟩)] with w hw
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hn : ‖w.1‖ ≤ 1 := (mem_ball_zero_iff.1 hw1).le.trans (by norm_num)
  refine Eq.trans ?_ (cohalfChart_trackPlace k hn w.2).symm
  rcases le_total w.2 0 with h | h
  · refine (IsGluing.bicollar_of_nonpos h _).trans
      (Eq.trans ?_ (halfMap_reverse_of_nonneg hq hg _ (neg_nonneg.2 h)).symm)
    exact congrArg j₁ (hin _ _ hw1 _ ⟨by linarith, by linarith⟩).symm
  · refine (hg.bicollar_of_nonneg h _).trans
      (Eq.trans ?_ (if_pos (neg_nonpos.2 h)).symm)
    exact congrArg j₂ ((outCollar_eq_σ ⟨h, hw3⟩ _).trans (by rw [← sub_eq_add_neg]))

include hq hg in
/-- The lines over the holes are regular through the seam. -/
theorem isLocalDiffeomorphAt_cohalfLine (k : Fin 3) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-1 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      ((halfChart M j₂ j₁ q ∘ flipHeight) ∘ trackPlace k) p := by
  obtain ⟨z, t⟩ := p
  obtain ⟨hz, ht0, ht2⟩ := hp
  have hz1 : ‖z‖ < 1 := (mem_ball_zero_iff.1 hz).trans (by norm_num)
  rcases lt_trichotomy t 0 with h | rfl | h
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
        ((liftDiffeo 1).isLocalDiffeomorph (z, t))
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
          (hq.regular_discCoord_down (P.order k) (p := (z, t + 1))
            ⟨hz, by linarith, by linarith⟩)
          (hg.isLocalDiffeomorphAt_left _ fun h' => ?_))) ?_
    · obtain ⟨x, hx⟩ := (mem_image_collar_zero_iff _ _).1 h'
      rcases (hq.eq_iff (_, 1 - (t + 1)) ⟨trivial, by linarith, by linarith⟩ (x, 0)
        ⟨trivial, le_rfl, zero_le_one⟩).1 (hx.trans (hq.bottom x).symm) with e | ⟨-, e, -⟩
      · exact absurd (congrArg Prod.snd e) (by simp only; linarith)
      · exact zero_ne_one e
    · filter_upwards [(isOpen_ball.prod (isOpen_Iio (a := (0 : ℝ)))).mem_nhds
        (show (z, t) ∈ ball (0 : ℂ) 1 ×ˢ Iio 0 from ⟨mem_ball_zero_iff.2 hz1, h⟩)] with w hw
      refine Eq.trans ?_
        (cohalfChart_trackPlace_of_le_zero hq hg k (mem_ball_zero_iff.1 hw.1).le
          (le_of_lt hw.2)).symm
      show j₁ (q (_, 1 - (w.2 + 1))) = _
      rw [show 1 - (w.2 + 1) = -w.2 by ring]
      rfl
  · have h0 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun p : ℂ × ℝ => (p.2, (wordModel P).disc (P.order k) p.1)) (z, 0) := by
      have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
          (fun p : ℂ × ℝ => (p.2, p.1)) (z, 0) :=
        ({ toFun := fun p => (p.2, p.1)
           invFun := fun p => (p.2, p.1)
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           contMDiff_toFun := contDiff_snd.contMDiff.prodMk contDiff_fst.contMDiff
           contMDiff_invFun := contMDiff_snd.prodMk_space contMDiff_fst } :
          (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)⟯ (ℝ × ℂ)).isLocalDiffeomorph _
      exact IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × (wordModel P).surface.carrier)
        (g := Prod.map id ((wordModel P).disc (P.order k))) h1
        (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
          ((wordModel P).smooth (P.order k) z (ball_subset_ball (by norm_num) hz)))
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier h0 (g := bicollar B M.W.reverse j₁ j₂)
        (hg.isLocalDiffeomorphAt_bicollar _))
      (eventually_bicollar_eq_cohalfChart hq hg k hz)
  · exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
      ((trackDiffeo k).isLocalDiffeomorph (z, t))
      (isLocalDiffeomorphAt_cohalfChart hg (p := trackPlace k (z, t)) ⟨h, ht2⟩
        (norm_faceCoord_trackPlace_lt k (p := (z, t)) hz1))

include hq hg in
/-- The chart is regular along the tracks. -/
theorem isLocalDiffeomorphAt_cohalfChart_trackPlace (k : Fin 3) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-1 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (halfChart M j₂ j₁ q ∘ flipHeight)
      (trackPlace k p) := by
  have h := isLocalDiffeomorphAt_cohalfLine hq hg k hp
  rw [show p = (trackDiffeo k).symm (trackPlace k p) from
    ((trackDiffeo k).symm_apply_apply p).symm] at h
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
      ((trackDiffeo k).symm.isLocalDiffeomorph (trackPlace k p)) h)
    (Eventually.of_forall fun x => ?_)
  exact congrArg (halfChart M j₂ j₁ q ∘ flipHeight) ((trackDiffeo k).apply_symm_apply x)

end CohandleSpace

section CohandleFigure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : CGP.UnitBall.Model} {S T : ParametrizedSurface} {P : StandardSphere S 3}
  {G : Gluing S (P.order 2) (P.order 1) T} {Y : SmoothModel T} {lS : S.index → C}
  {l : T.index → C} {B : Boundary C}

/-- **The graph of a reversed handle followed by a ball read backwards**: in the chart of the slab
upside down it is the drawing, the tracks below it and the column of the arc. -/
theorem figure_cohandle_cap (Db : Diagram B (Boundary.empty : Boundary C))
    (hB : B.pts = range fun k : Fin 3 =>
      ((((1 / 2 : ℝ), (wordPlacement 3).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lS (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    {W : DecoratedCobordism (Y.decorate l) ((wordModel P).decorate lS)}
    {q : (wordModel P).surface.carrier × ℝ → W.toBordismB.carrier}
    (hq : IsHandleMap G (wordModel P) Y (BordismB.reverse W.toBordismB) q (1 / 4))
    {V U U' : C} {E : RibbonDiagramB C (.of (U, false)) (.of (U', true))}
    (hfig : W.graph.figure =
      cohandleFigure (wordModel P) (P.order 2) (P.order 1) q (range G.keep) lS (1 / 4) E)
    (hV : lS (P.order 0) = V) (hU : lS (P.order 1) = U) (hU' : lS (P.order 2) = U')
    {Z : DecoratedCobordism (Y.decorate l) (DecoratedSurface.empty : DecoratedSurface C)}
    {j₁ : W.toBordismB.carrier → Z.toBordismB.carrier}
    {j₂ : ((drawnCap M Db).relabelIn
      ((wordPlacement 3).placeIso P B lS hB).symm).toBordismB.carrier → Z.toBordismB.carrier}
    (hg : BordismB.IsGluing W.toBordismB
      ((drawnCap M Db).relabelIn ((wordPlacement 3).placeIso P B lS hB).symm).toBordismB
      Z.toBordismB j₁ j₂)
    (hsupp : Z.graph.support = j₁ '' W.graph.support ∪
      j₂ '' ((drawnCap M Db).relabelIn
        ((wordPlacement 3).placeIso P B lS hB).symm).graph.support)
    (hfst : {z ∈ Z.graph.figure.1 | z.1 ∉ range (j₁ ∘ W.toBordismB.outEnd)} =
      (W.graph.figure.map j₁).1 ∪ (((drawnCap M Db).relabelIn
        ((wordPlacement 3).placeIso P B lS hB).symm).graph.figure.map j₂).1)
    (hsnd : Z.graph.figure.2 = (W.graph.figure.map j₁).2 ∪ (((drawnCap M Db).relabelIn
        ((wordPlacement 3).placeIso P B lS hB).symm).graph.figure.map j₂).2) :
    Z.graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (halfChart M j₂ j₁ q ∘ flipHeight)
        (Db.figure ⊔ (trackFigure 0 (Ioo (-1) 0) V ∪ trackFigure 1 (Ico (-(1 / 4)) 0) U ∪
          trackFigure 2 (Ico (-(1 / 4)) 0) U', ∅)) ⊔
      Figure.image (𝓡∂ (2 + 1))
        (arcChart (wordModel P) (P.order 2) (P.order 1) (j₁ ∘ q) (1 / 4) ∘ flipHeight)
        (columnFigure E) := by
  subst hV hU hU'
  have hg' : BordismB.IsGluing W.toBordismB M.W.reverse Z.toBordismB j₁ j₂ := hg
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4) := mem_ball_self (by norm_num)
  have hj₁ : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ w := fun w =>
    (hg'.contMDiff_left w).mdifferentiableAt (by simp)
  have hj₂ : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ w := fun w =>
    (hg'.contMDiff_right w).mdifferentiableAt (by simp)
  set χ : ℝ × ℝ × ℝ → Z.toBordismB.carrier := halfChart M j₂ j₁ q ∘ flipHeight with hχ
  set L : Fin 3 → ℂ × ℝ → Z.toBordismB.carrier := fun k => χ ∘ trackPlace k
  have hdL : ∀ k, ∀ t ∈ Ioo (-1 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (L k) (0, t) := fun k t ht =>
    (isLocalDiffeomorphAt_cohalfLine hq hg' k (p := ((0 : ℂ), t)) ⟨h0, ht⟩).mdifferentiableAt
      (by simp)
  have hdχ : ∀ k : Fin 3, ∀ t ∈ Ioo (-1 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      χ (trackPlace k (0, t)) := fun k t ht =>
    (isLocalDiffeomorphAt_cohalfChart_trackPlace hq hg' k (p := ((0 : ℂ), t))
      ⟨h0, ht⟩).mdifferentiableAt (by simp)
  have hd : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (discCoord (wordModel P) i fun x => q (x.1, 1 - x.2)) (0, t) := fun i t ht =>
    (hq.regular_discCoord_down i (p := ((0 : ℂ), t)) ⟨h0, ht⟩).mdifferentiableAt (by simp)
  -- the ball
  have hball : BordismFigure.map j₂
      ((drawnCap M Db).relabelIn ((wordPlacement 3).placeIso P B lS hB).symm).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) χ ({z ∈ Db.figure.1 | z.1 ∈ openCube}, Db.figure.2) := by
    rw [show ((drawnCap M Db).relabelIn
        ((wordPlacement 3).placeIso P B lS hB).symm).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (capChart M) ({z ∈ Db.figure.1 | z.1 ∈ openCube}, Db.figure.2)
      from figure_capDrawnGraph M Db]
    refine (map_figureImage (capChart M) j₂
      (({z ∈ Db.figure.1 | z.1 ∈ openCube}, Db.figure.2) : Figure C)
      (fun z (hz : z ∈ Db.figure.1 ∧ z.1 ∈ openCube) =>
        (isLocalDiffeomorphAt_capChart (p := z.1) ⟨hz.2.2.1, hz.2.2.2⟩).mdifferentiableAt
          (by simp))
      fun z _ => hj₂ _).trans (figureImage_congr (fun z hz => ?_) fun w hw t => ?_)
    · exact (eventually_cohalfChart_eq_capChart (p := z.1) ⟨hz.2.2.1, hz.2.2.2⟩
        (norm_faceCoord_lt hz.2.1)).symm
    · have hm : w.1 t ∈ openCube := Db.range_subset_openCube_of_mem_figure hw ⟨t, rfl⟩
      exact (eventually_cohalfChart_eq_capChart (p := w.1 t) ⟨hm.2.1, hm.2.2⟩
        (norm_faceCoord_lt hm.1)).self_of_nhds.symm
  -- the ribbons of the reversed handle
  have hA : ∀ (k : Fin 3) (H : Set ℝ), H ⊆ Ioo 0 1 → ∀ c : C,
      (fun z => (⟨j₁ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord (wordModel P) (P.order k) fun x => q (x.1, 1 - x.2)) H c =
      rod (L k) ((fun t => t + -1) '' H) c := fun k H hH c => by
    refine image_rod (fun t _ => hj₁ _) (fun t ht => hd _ t (hH ht))
      (fun t ht => hdL k _ ⟨by linarith [(hH ht).1], by linarith [(hH ht).2]⟩)
      (fun t _ => ⟨1, one_pos, (hasDerivAt_id t).add_const (-1)⟩) fun t ht => ?_
    filter_upwards [(isOpen_ball.prod (isOpen_Iio (a := (1 : ℝ)))).mem_nhds
      (show ((0 : ℂ), t) ∈ ball (0 : ℂ) 1 ×ˢ Iio 1 from ⟨by simp, (hH ht).2⟩)] with w hw
    show j₁ (q (_, 1 - w.2)) = χ (trackPlace k (w.1, w.2 + -1))
    rw [hχ, cohalfChart_trackPlace_of_le_zero hq hg' k (mem_ball_zero_iff.1 hw.1).le
      (by linarith [show w.2 < (1 : ℝ) from hw.2]), show -(w.2 + -1) = 1 - w.2 by ring]
  -- the seam
  have hseamd : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (fun p => bicollar W.toBordismB M.W.reverse j₁ j₂ (p.2, (wordModel P).disc i p.1)) (0, 0) :=
    fun i => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun p : ℂ × ℝ => (p.2, (wordModel P).disc i p.1)) ((0 : ℂ), (0 : ℝ)) :=
      differentiableAt_snd.mdifferentiableAt.prodMk
        (MDifferentiableAt.comp (g := (wordModel P).disc i) (f := Prod.fst) ((0 : ℂ), (0 : ℝ))
          (((wordModel P).isLocalDiffeomorphAt_disc i
            (mem_ball_self (by norm_num) : (0 : ℂ) ∈ _)).mdifferentiableAt (by simp))
          differentiableAt_fst.mdifferentiableAt)
    exact ((hg'.contMDiff_bicollar _).mdifferentiableAt (by simp)).comp ((0 : ℂ), (0 : ℝ)) h1
  have hseam : ribbonsOver (bicollar W.toBordismB M.W.reverse j₁ j₂)
      ((wordModel P).decorate lS).marks {0} = ⋃ k, rod (L k) {0} (lS (P.order k)) := by
    refine (ribbonsOver_marks (wordModel P) _ lS 0 hseamd).trans
      ((P.order.surjective.iUnion_comp _).symm.trans (iUnion_congr fun k => ?_))
    refine (rod_comp (Γ' := L k) (φ := id)
      (fun t ht => (show t = 0 from ht) ▸ hseamd _)
      (fun t ht => by
        obtain rfl : t = 0 := ht
        exact hdL k _ ⟨by norm_num, by norm_num⟩)
      (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩) (fun t ht => ?_)).trans (by rw [image_id])
    obtain rfl : t = 0 := ht
    exact eventually_bicollar_eq_cohalfChart hq hg' k h0
  -- the column
  have hsub : arcNhd ⊆ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2 :=
    prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))
  have hcol : BordismFigure.map j₁ (Figure.image (𝓡∂ (2 + 1))
        (arcChart (wordModel P) (P.order 2) (P.order 1) q (1 / 4) ∘ flipHeight) (columnFigure E)) =
      Figure.image (𝓡∂ (2 + 1))
        (arcChart (wordModel P) (P.order 2) (P.order 1) (j₁ ∘ q) (1 / 4) ∘ flipHeight)
        (columnFigure E) :=
    map_arcCocolumn (wordModel P) E
      (fun p hp => (hq.regular_arc p (hsub hp)).mdifferentiableAt (by simp))
      (fun p _ => hj₁ _) fun p _ => apply_ite j₁ _ _ _
  have hhigh : Ico (3 / 4 : ℝ) 1 ⊆ Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hfeet : ({(wordModel P).mark (P.order 2) (lS (P.order 2)),
      (wordModel P).mark (P.order 1) (lS (P.order 1))} : Set _) =
      (fun i => (wordModel P).mark i (lS i)) '' {P.order 2, P.order 1} := by rw [image_pair]
  have hW : (W.graph.figure.map j₁).1 = rod (L 0) (Ioo (-1) 0) (lS (P.order 0)) ∪
      (rod (L 2) (Ico (-(1 / 4)) 0) (lS (P.order 2)) ∪
        rod (L 1) (Ico (-(1 / 4)) 0) (lS (P.order 1))) ∪
      (Figure.image (𝓡∂ (2 + 1))
        (arcChart (wordModel P) (P.order 2) (P.order 1) (j₁ ∘ q) (1 / 4) ∘ flipHeight)
        (columnFigure E)).1 := by
    rw [hfig, cohandleFigure, hfeet, range_keep_eq_order_zero, ← hcol]
    refine Eq.trans (image_union _ _ _) (congrArg (· ∪ _) ?_)
    refine Eq.trans (image_union _ _ _) (congrArg₂ (· ∪ ·) ?_ ?_)
    · rw [verticalPart_marks _ (fun x => q (x.1, 1 - x.2)) _ lS _ fun i _ t ht => hd i t ht,
        biUnion_singleton, hA 0 _ Subset.rfl, image_add_const_Ioo]
      norm_num
    · rw [verticalPart_marks _ (fun x => q (x.1, 1 - x.2)) _ lS _
          fun i _ t ht => hd i t (hhigh ht), biUnion_insert,
        biUnion_singleton, image_union, hA 2 _ hhigh, hA 1 _ hhigh, image_add_const_Ico]
      norm_num
  -- assembly
  rw [DecoratedCobordism.figure_eq_of_isGluing hg hsupp hfst hsnd, hball]
  have hbot := figure_fst_notMem_openCube false Db (l := fun k => lS (P.order k)) hB rfl
  have himage : ∀ (k : Fin 3) (I : Set ℝ), I ⊆ Ioo (-1) 1 → ∀ c : C,
      pushPoint χ '' trackFigure k I c = rod (L k) I c := fun k I hI c =>
    congrArg Prod.fst (image_trackFigure k fun t ht => hdχ k t (hI ht))
  have hzero : ({level false} : Set ℝ) ⊆ Ioo (-1) 1 := by simp [level]
  have hIco : Ico (-(1 / 4) : ℝ) 0 ⊆ Ioo (-1) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIoo : Ioo (-1 : ℝ) 0 ⊆ Ioo (-1) 1 := Ioo_subset_Ioo le_rfl zero_le_one
  refine Prod.ext ?_ ?_
  · show (W.graph.figure.map j₁).1 ∪ (pushPoint χ '' {z ∈ Db.figure.1 | z.1 ∈ openCube} ∪
        ribbonsOver _ _ {0}) =
      pushPoint χ '' (Db.figure.1 ∪ (trackFigure 0 (Ioo (-1) 0) _ ∪
        trackFigure 1 (Ico (-(1 / 4)) 0) _ ∪ trackFigure 2 (Ico (-(1 / 4)) 0) _)) ∪ _
    have hsplit : Db.figure.1 = {z ∈ Db.figure.1 | z.1 ∈ openCube} ∪
        ⋃ k : Fin 3, trackFigure k {level false} (lS (P.order k)) := by
      rw [← hbot]
      ext z
      simp only [mem_union, mem_ofPred_eq]
      tauto
    conv_rhs => rw [hsplit]
    rw [hW, image_union, image_union, image_union, image_union, image_iUnion,
      show ribbonsOver (bicollar W.toBordismB _ j₁ j₂) _ {(0 : ℝ)} = _ from hseam,
      iUnion_congr fun k => himage k _ hzero _,
      show pushPoint χ '' trackFigure 0 (Ioo (-1) 0) _ = _ from himage 0 _ hIoo _,
      show pushPoint χ '' trackFigure 1 (Ico (-(1 / 4)) 0) _ = _ from himage 1 _ hIco _,
      show pushPoint χ '' trackFigure 2 (Ico (-(1 / 4)) 0) _ = _ from himage 2 _ hIco _]
    simp only [level, Bool.false_eq_true, if_false]
    ac_rfl
  · show (W.graph.figure.map j₁).2 ∪ (_ ∪ ∅) = _ ∪ _
    rw [hfig, cohandleFigure, ← hcol, union_empty]
    show _ '' ((∅ ∪ ∅) ∪ _) ∪ _ = _
    simp only [empty_union]
    exact (union_comm _ _).trans (congrArg₂ (· ∪ ·) (congrArg (fun F => (Figure.image
      (𝓡∂ (2 + 1)) χ (Db.figure.1, F)).2) (union_empty _).symm) rfl)

end CohandleFigure

end BordismPresentation.ModularFunctor

end
