import Canon.Other.Proofs.Lemmas.Skein.Stated.Relators
import Canon.Other.Proofs.Lemmas.Skein.StatedTurn.AddLoop
import Canon.Other.Proofs.Lemmas.Skein.StatedTurn.Column
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Triple

/-!
# One full turn of the framing in a stated skein algebra

Where a stated tangle runs straight through a column over a positive chart with vertical framing,
one full turn of the framing there multiplies the class in the stated skein algebra by `-A³`,
`A = u²`.
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open LineKink

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- A positive chart read in positive affine coordinates is positive. -/
lemma IsPositivePlaneChart.comp_affine {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : IsPositivePlaneChart o ψ) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hdet : 0 < LinearMap.det L.toLinearMap) (w : EuclideanSpace ℝ (Fin 2)) :
    IsPositivePlaneChart o fun v => ψ (w + L v) := by
  have hs : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => w + L v :=
    contDiff_const.add L.contDiff
  have hinj : Function.Injective fun v : EuclideanSpace ℝ (Fin 2) => w + L v := fun a b e =>
    (LinearMap.equivOfDetNeZero _ hdet.ne').injective (add_left_cancel e)
  refine StatedClosed.isPositivePlaneChart_of_isOrientationPreserving
    (hψ.2.1.comp hs.contMDiff) (hψ.1.injective.comp hinj) fun v => ?_
  refine PreservesOrientationAt.comp (o' := standardOrientation 2)
    (StatedClosed.IsPositivePlaneChart.isOrientationPreserving hψ _) ?_
    (hψ.2.1.mdifferentiableAt (by simp)) (hs.contMDiff.mdifferentiableAt (by simp))
  have hd : differential (𝓡 2) (𝓡 2) (fun v : EuclideanSpace ℝ (Fin 2) => w + L v) v = L := by
    show mfderiv (𝓡 2) (𝓡 2) (fun v : EuclideanSpace ℝ (Fin 2) => w + L v) v = _
    rw [mfderiv_eq_fderiv]
    exact (L.hasFDerivAt.const_add w).fderiv
  unfold PreservesOrientationAt
  rw [hd]
  exact (preservesOrientation_self_iff_det_pos _ _).2 hdet

/-- The linear part of the passage to the coordinates of the window, in the plane. -/
def toWindowPlane : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[(v 0 - v 1) / 32, (v 0 + v 1) / 32]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

/-- The passage to the coordinates of the window keeps the orientation of the plane. -/
lemma det_toWindowPlane_pos : 0 < LinearMap.det toWindowPlane.toLinearMap := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, toWindowPlane]
  norm_num

variable {χ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ}

/-- The chart of a window in the coordinates of the crossing. -/
def turnCrossingChart (χ : EuclideanSpace ℝ (Fin 2) → F) (v : EuclideanSpace ℝ (Fin 2)) : F :=
  χ (!₂[-3 / 32, 0] + toWindowPlane v)

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The chart of the crossing over a point is that of the window over its place there. -/
lemma turnCrossingChart_planePoint (p : Space) :
    turnCrossingChart χ (planePoint p) = χ (planePoint (toWindow p)) := by
  rw [Closure.exists_pt p, toWindow_pt, turnCrossingChart]
  congr 1
  ext i
  fin_cases i <;> simp [planePoint, toWindowPlane, boxPt]
  ring

/-- The framed points of a column over the crossing's coordinates. -/
def columnPieces (χ : EuclideanSpace ℝ (Fin 2) → F) (c r : ℝ) (P : Set Space) :
    Set (FramedPoint F) :=
  pieces thickeningModel (windowMap χ (fun _ => c) r) P

/-- The axis with vertical framing. -/
def axisCurve (σ : ℝ) : Space × Space := (axis σ, vertical)

section

variable (hχ : IsPlaneChartMap χ) (hr : r ≠ 0)
include hχ

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A model in the column over the crossing's chart, seen in the window. -/
lemma columnPiece_turnCrossingChart (S : Set Space) :
    columnPiece (turnCrossingChart χ ∘ planePoint) c r S =
      (fun p => columnFramed χ c r (toWindow p, vertical)) '' S := by
  rw [columnPiece_eq]
  refine image_congr fun p _ => ?_
  rw [columnFramed_vertical hχ, columnPoint, columnPoint, turnCrossingChart_planePoint,
    show toWindow p 2 = p 2 by rw [Closure.exists_pt p, toWindow_pt]; simp]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The pieces of a set are those off the cube and the model inside. -/
lemma columnPieces_eq {P Q S : Set Space} (hin : P ∩ modelBox = S ∩ modelBox)
    (hout : P \ modelBox = Q \ modelBox) :
    columnPieces χ c r P = columnPieces χ c r (Q \ modelBox) ∪
      columnPiece (turnCrossingChart χ ∘ planePoint) c r (S ∩ modelBox) := by
  rw [columnPiece_turnCrossingChart hχ, ← hin, ← hout, columnPieces, columnPieces, pieces, pieces]
  refine (congrArg _ (Set.ext fun p => ?_)).trans (image_union _ _ _)
  constructor
  · rintro ⟨hp, hw⟩
    by_cases hb : p ∈ modelBox
    exacts [.inr ⟨hp, hb⟩, .inl ⟨⟨hp, hb⟩, hw⟩]
  · rintro (⟨⟨hp, -⟩, hw⟩ | ⟨hp, hb⟩)
    exacts [⟨hp, hw⟩, ⟨hp, toWindow_mem hb⟩]

variable {K : Set (FramedPoint F)}

omit [IsManifold (𝓡∂ 2) ∞ F] in
include hr in
/-- The crossing's column misses the outside and the pieces off the cube. -/
lemma isColumn_turnCrossingChart (h0 : 0 < r) (hb : 0 ≤ c - r) (ht : c + r ≤ 1) (P : Set Space)
    (hK : ∀ p ∈ K, p.proj ∉ windowMap χ (fun _ => c) r '' modelBox) :
    IsColumn (turnCrossingChart χ ∘ planePoint) modelBox c r
      (K ∪ columnPieces χ c r (P \ modelBox)) := by
  have hcol : ∀ p, column (turnCrossingChart χ ∘ planePoint) c r p =
      windowMap χ (fun _ => c) r (toWindow p) := fun p =>
    Prod.ext (turnCrossingChart_planePoint p)
      (show c + r * p 2 = c + r * toWindow p 2 by rw [Closure.exists_pt p, toWindow_pt]; simp)
  refine ⟨h0, hb, ht, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
  rw [hcol] at e
  rcases hq with hq | ⟨p', ⟨⟨-, hp'⟩, -⟩, rfl⟩
  · exact hK q hq ⟨_, toWindow_mem hp, e⟩
  · exact hp' (isPositiveEmbedding_toWindow.1.injective (windowMap_injective hχ hr e) ▸ hp)

end

variable {T : StatedTangle F} {β : ℝ × ℝ → Space × Space}

variable [T2Space F]

/-- The framed points of a replacement given in the coordinates of the crossing. -/
lemma IsColumnTrack.support_moved_pieces {B : Set Space} {a : ℝ → Space × Space}
    (W : IsColumnTrack χ c r B a T.toTangle) (hβ : IsLocalFamily β)
    (hB : ∀ s σ, |σ| < 1 → (β (s, σ)).1 ∈ B) {s k : ℝ} (hk : k ≠ 0) {g : ℝ → Space}
    (hg : ∀ σ, β (s, σ) = (toWindow (g (k * σ)), vertical)) :
    (W.moved hβ hB s).support =
      {p ∈ T.support | p.proj ∉ windowMap χ (fun _ => c) r '' B} ∪
        columnPieces χ c r (range g) := by
  rw [W.support_moved hβ hB, mem_range_iff_pieces k hk hg rfl]
  congr 1
  ext q
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hbox⟩, rfl⟩; exact ⟨p, ⟨hp, hbox⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hbox⟩, rfl⟩; exact ⟨_, ⟨⟨p, hp, rfl⟩, hbox⟩, rfl⟩

omit [T2Space F] in
/-- A tangle consists of its points off the part of the column and of the curve there. -/
lemma IsColumnTrack.support_eq {B : Set Space} {a : ℝ → Space × Space}
    (W : IsColumnTrack χ c r B a T.toTangle) : T.support =
      {p ∈ T.support | p.proj ∉ windowMap χ (fun _ => c) r '' B} ∪
        columnFramed χ c r '' (a '' Ioo (-1) 1) := by
  ext p
  constructor
  · intro hp
    by_cases h : p.proj ∈ windowMap χ (fun _ => c) r '' B
    · obtain ⟨σ, hσ, rfl⟩ := W.only p hp h
      exact .inr (mem_image_of_mem _ (mem_image_of_mem _ (abs_lt.1 hσ)))
    · exact .inl ⟨hp, h⟩
  · rintro (⟨hp, -⟩ | ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩)
    exacts [hp, W.mem σ (abs_lt.2 hσ)]

namespace IsColumnTrack

variable (W : IsColumnTrack χ c r modelBox axisCurve T.toTangle)
include W

/-- The tangle with a stage of a local family in place of the axis. -/
def replaced (hβ : IsLocalFamily β) (s : ℝ) : StatedTangle F :=
  W.moved hβ (fun s σ => (hβ.mem_box_iff s σ).2) s

/-- The turned segment is isotopic to a kink. -/
lemma isIsotopic_kink :
    (W.replaced isLocalFamily_kinkRaise 0).IsIsotopic (W.replaced isLocalFamily_turned 0) := by
  refine (W.isIsotopic_moved isLocalFamily_kinkRaise _).trans _ _ _ ?_
  refine (W.moved_congr _ _ isLocalFamily_kinkTurn
    (fun s σ => (isLocalFamily_kinkTurn.mem_box_iff s σ).2) (s' := 0) fun σ => ?_).trans _ _ _ ?_
  · simp [kinkRaise, kinkTurn, smoothTransition.zero, smoothTransition.one]
  refine (W.isIsotopic_moved isLocalFamily_kinkTurn _).trans _ _ _ ?_
  refine (W.moved_congr _ _ isLocalFamily_kinkStraighten
    (fun s σ => (isLocalFamily_kinkStraighten.mem_box_iff s σ).2) (s' := 0)
    fun σ => ?_).trans _ _ _ ?_
  · have e : straightenVel 0 σ = slantVel σ := by
      ext i; fin_cases i <;> simp [straightenVel, smoothTransition.zero]
    simp [kinkTurn, kinkStraighten, smoothTransition.zero, smoothTransition.one, e, vertical_eq]
  refine (W.isIsotopic_moved isLocalFamily_kinkStraighten _).trans _ _ _ ?_
  refine (W.moved_congr _ _ isLocalFamily_kinkFlatten
    (fun s σ => (isLocalFamily_kinkFlatten.mem_box_iff s σ).2) (s' := 0) fun σ => ?_).trans _ _ _ ?_
  · simp [kinkStraighten, kinkFlatten, straightenVel, smoothTransition.zero, smoothTransition.one]
  refine (W.isIsotopic_moved isLocalFamily_kinkFlatten _).trans _ _ _ ?_
  refine (W.moved_congr _ _ isLocalFamily_turnFrame
    (fun s σ => (isLocalFamily_turnFrame.mem_box_iff s σ).2) (s' := 0) fun σ => ?_).trans _ _ _ ?_
  · simp [kinkFlatten, turnFrame, carried, smoothTransition.zero, smoothTransition.one]
  refine (W.isIsotopic_moved isLocalFamily_turnFrame _).trans _ _ _ ?_
  refine W.moved_congr _ _ isLocalFamily_turned
      (fun s σ => (isLocalFamily_turned.mem_box_iff s σ).2) fun σ => ?_
  simp [turnFrame, turned, retwist, smoothTransition.zero, smoothTransition.one, boxPt_axis]

/-- The smoothing into one line is isotopic to the tangle. -/
lemma isIsotopic_smoothing :
    (W.replaced isLocalFamily_smoothStraighten 0).IsIsotopic T := by
  refine (W.isIsotopic_moved isLocalFamily_smoothStraighten _).trans _ _ _ ?_
  refine (W.moved_congr _ _ isLocalFamily_smoothFlatten
    (fun s σ => (isLocalFamily_smoothFlatten.mem_box_iff s σ).2) (s' := 0)
    fun σ => ?_).trans _ _ _ ?_
  · simp [smoothStraighten, smoothFlatten, smoothTransition.zero, smoothTransition.one]
  refine (W.isIsotopic_moved isLocalFamily_smoothFlatten _).trans _ _ _ ?_
  exact W.moved_isIsotopic_self _ _ fun σ _ => by
    simp [smoothFlatten, axisCurve, smoothTransition.one, boxPt_axis]

/-- The smoothing into a line and an oval is isotopic to the tangle with a trivial loop. -/
lemma exists_isStatedTrivialLoop (hψ : IsPositivePlaneChart o χ) {αA : StatedTangle F}
    (hA : αA.support = {p ∈ T.support | p.proj ∉ windowMap χ (fun _ => c) r '' modelBox} ∪
      columnPieces χ c r (range ridgePt ∪ range ovalPt))
    (hE : αA.statedEnds = T.statedEnds) :
    ∃ γ, αA.IsIsotopic γ ∧ IsStatedTrivialLoop o T γ := by
  set φ := windowMap χ (fun _ => c) r with hφ
  set B : Set Space := {p | p ∈ modelBox ∧ -(3 / 32) < p 0}
  have hr := W.pos.ne'
  have hinj : Function.Injective φ := windowMap_injective W.chart hr
  set a : ℝ → Space × Space := fun σ => ridgeFlatten (0, σ)
  have ha : ∀ σ, a σ = (toWindow (ridgePt (32 * σ)), vertical) := fun σ => by
    simp [a, ridgeFlatten, ridgePt, toWindow_pt, smoothTransition.zero]
  have hbox : IsOpen B := by
    have hm : IsOpen modelBox := by
      simp only [modelBox, ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs continuous_const
    exact hm.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
  have hmem : ∀ s σ, |σ| < 1 → (ridgeFlatten (s, σ)).1 ∈ B := fun s σ h =>
    ⟨(isLocalFamily_ridgeFlatten.mem_box_iff s σ).2 h, ridgeFlatten_pos s σ⟩
  have WA : IsColumnTrack χ c r B a αA.toTangle :=
    { chart := W.chart
      pos := W.pos
      bottom := W.bottom
      top := W.top
      isOpen := hbox
      subset := fun p hp => hp.1
      smooth := isLocalFamily_ridgeFlatten.smooth.comp (contDiff_const.prodMk contDiff_id)
      coord := fun σ => by simp [a, ridgeFlatten]
      standard := fun σ h => isLocalFamily_ridgeFlatten.standard 0 σ h
      mem_box := hmem 0
      mem := fun σ hσ => by
        rw [hA, ha]
        refine .inr ⟨ridgePt (32 * σ), ⟨.inl ⟨_, rfl⟩, ?_⟩, rfl⟩
        have := (hmem 0 σ hσ).1
        rwa [show ridgeFlatten (0, σ) = a σ from rfl, ha] at this
      only := fun p hp hpB => by
        obtain ⟨q, hq, e⟩ := hpB
        rw [hA] at hp
        rcases hp with ⟨-, hp⟩ | ⟨p', ⟨hp', hw⟩, rfl⟩
        · exact absurd ⟨q, hq.1, e⟩ hp
        obtain rfl : q = toWindow p' := hinj e
        rcases hp' with ⟨w, rfl⟩ | ⟨θ, rfl⟩
        · have e' : a (w / 32) = (toWindow (ridgePt w), vertical) := by
            rw [ha, mul_div_cancel₀ w (by norm_num : (32 : ℝ) ≠ 0)]
          refine ⟨w / 32, (isLocalFamily_ridgeFlatten.mem_box_iff 0 _).1 ?_, ?_⟩
          · show (a (w / 32)).1 ∈ modelBox
            rw [e']; exact hw
          · rw [e']; rfl
        · exfalso
          have h2 := hq.2
          rw [ovalPt, toWindow_pt, boxPt_zero] at h2
          linarith [ovalU_neg θ] }
  -- the line becomes the axis
  set ℓ : ℝ × ℝ → FramedPoint F := fun p =>
    columnFramed χ c r (boxPt (roundU p.1 (2 * π * p.2)) (4 * sin (2 * π * p.2)) 0, vertical)
  have hsm : ContMDiff (𝓡 3) thickeningModel ∞ φ := contMDiff_windowMap W.chart contDiff_const
  obtain ⟨α₀, α₁, h₀, h₀', h₁, h₁', hiso⟩ := T.exists_isIsotopic_addLoop (ℓ := ℓ)
    ((hsm.contMDiff_tangentMap (by simp)).comp (isSmoothFamily_ovalBand.1 0))
    (fun s => (isSmoothFamily_ovalBand.2 s).map hsm hinj
      (mfderiv_windowMap_injective W.chart contDiff_const hr))
    (fun s t => by
      have := W.pos
      have := W.bottom
      have := W.top
      constructor <;> simp [ℓ, FramedPoint.height, windowMap] <;> linarith)
    (fun s t => W.chart.isInteriorPoint _) fun s t => by
    rintro ⟨p, hp, e⟩
    obtain ⟨σ, hσ, rfl⟩ := W.only p hp ⟨_, roundPt_mem_modelBox _ _, e.symm⟩
    have e' := congrArg (fun q : Space => q 0)
      (hinj (e : φ (axisCurve σ).1 = φ (boxPt (roundU s (2 * π * t)) (4 * sin (2 * π * t)) 0)))
    simp [axisCurve, axis] at e'
    linarith [(roundU_mem s (2 * π * t)).2]
  have hrange : ∀ s, range (fun t => ℓ (s, t)) =
      (fun p => columnFramed χ c r (toWindow p, vertical))
      '' range fun θ => Closure.pt (roundU s θ) (4 * sin θ) 0 := fun s => by
    rw [← range_comp]
    ext q
    simp only [mem_range, Function.comp_apply, toWindow_pt, ℓ]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨2 * π * t, rfl⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨θ / (2 * π), by rw [mul_div_cancel₀ θ two_pi_pos.ne']⟩
  refine ⟨α₁, ?_, ?_⟩
  · refine ((WA.moved_isIsotopic_self isLocalFamily_ridgeFlatten hmem
      fun σ _ => rfl).symm).trans _ _ _ ((WA.isIsotopic_moved isLocalFamily_ridgeFlatten hmem).trans
      _ _ _ (.trans _ α₀ _ ?_ hiso))
    refine StatedTangle.isIsotopic_of_statedEnds_eq ?_
      (((WA.statedEnds_moved isLocalFamily_ridgeFlatten hmem 1).trans hE).trans h₀'.symm)
    rw [WA.support_moved isLocalFamily_ridgeFlatten hmem, h₀, hrange]
    ext q
    have hax : ∀ σ, ridgeFlatten (1, σ) = axisCurve σ := fun σ => by
      simp [ridgeFlatten, axisCurve, smoothTransition.one, boxPt_axis]
    constructor
    · rintro (⟨hq, hqB⟩ | ⟨_, ⟨⟨σ, rfl⟩, hσ⟩, rfl⟩)
      · rw [hA] at hq
        rcases hq with ⟨hq, -⟩ | ⟨p, ⟨hp, hw⟩, rfl⟩
        · exact .inl hq
        rcases hp with ⟨w, rfl⟩ | ⟨θ, rfl⟩
        · refine absurd ⟨toWindow (ridgePt w), ⟨hw, ?_⟩, rfl⟩ hqB
          have := ridgeFlatten_pos 0 (w / 32)
          rwa [show ridgeFlatten (0, w / 32) = a (w / 32) from rfl, ha,
            mul_div_cancel₀ w (by norm_num : (32 : ℝ) ≠ 0)] at this
        · exact .inr ⟨ovalPt θ, ⟨θ, by simp [ovalPt, roundU, smoothTransition.zero]⟩, rfl⟩
      · simp only at hσ ⊢
        rw [hax] at hσ ⊢
        exact .inl (W.mem σ (axis_mem_modelBox.1 hσ))
    · rintro (hq | ⟨_, ⟨θ, rfl⟩, rfl⟩)
      · by_cases hqb : q.proj ∈ φ '' modelBox
        · obtain ⟨σ, hσ, rfl⟩ := W.only q hq hqb
          exact .inr ⟨_, ⟨⟨σ, hax σ⟩, axis_mem_modelBox.2 hσ⟩, rfl⟩
        · exact .inl ⟨hA ▸ .inl ⟨hq, hqb⟩, fun ⟨p, hp, e⟩ => hqb ⟨p, hp.1, e⟩⟩
      · refine .inl ⟨hA ▸ .inr ⟨ovalPt θ, ⟨.inr ⟨θ, rfl⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [ovalPt, toWindow_pt]
          have := roundPt_mem_modelBox 0 θ
          rwa [roundU, smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero] at this
        · simp [ovalPt, roundU, smoothTransition.zero]
          rfl
        · rintro ⟨p, hp, e⟩
          have h2 := hp.2
          rw [show p = toWindow (Closure.pt (roundU 0 θ) (4 * sin θ) 0) from hinj e, toWindow_pt,
            boxPt_zero] at h2
          linarith [(roundU_mem 0 θ).2]
  -- the round oval is a trivial loop
  set R : EuclideanSpace ℝ (Fin 2) → F := fun v =>
    χ (!₂[-11 / 32, 0] + ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) v)
  have hR : IsPositivePlaneChart o R := by
    refine hψ.comp_affine _ ?_ _
    rw [show ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap =
      (1 / 4 : ℝ) • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  have hwin : ∀ p : Space, toWindow (Closure.window (-8) p) =
      boxPt (-8 + 8 * p 0) (8 * p 1) (p 2) := fun p => by
    rw [Closure.window_eq, toWindow_pt]
  have hRp : ∀ p : Space, R (planePoint p) =
      χ (planePoint (toWindow (Closure.window (-8) p))) := fun p => by
    rw [hwin]
    simp only [R]
    congr 1
    ext i
    fin_cases i <;> simp [planePoint, boxPt] <;> ring
  have hcol : ∀ p : Space, column (R ∘ planePoint) c r p = φ (toWindow (Closure.window (-8) p)) :=
    fun p => Prod.ext (hRp p) (by simp [column, φ, windowMap, hwin])
  refine ⟨R, c, r, hR, ⟨W.pos, W.bottom, W.top, Set.disjoint_left.2 ?_⟩, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
    rw [hcol, hwin] at e
    have hm : boxPt (-8 + 8 * p 0) (8 * p 1) (p 2) ∈ modelBox := fun i => by
      fin_cases i
      · have := abs_lt.1 (hp 0)
        simp [abs_div, abs_lt, div_lt_one]
        constructor <;> linarith
      · simp [abs_div, abs_mul, div_lt_one]
        linarith [hp 1]
      · simpa using hp 2
    obtain ⟨σ, hσ, rfl⟩ := W.only q hq ⟨_, hm, e⟩
    have e' := congrArg (fun x : Space => x 0)
      (hinj (e : φ (boxPt (-8 + 8 * p 0) (8 * p 1) (p 2)) = φ (axisCurve σ).1))
    simp [axisCurve, axis] at e'
    linarith [(abs_lt.1 (hp 0)).2]
  · rw [h₁, hrange, range_roundU_one, image_image, columnPiece_eq]
    refine congrArg _ (image_congr fun p _ => ?_)
    rw [columnFramed_vertical W.chart, columnPoint, columnPoint, hRp]
    simp [hwin]
  · simp [h₁', columnEnds]

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- **One full turn**: a turned segment in a column over a positive chart is `-A³` times the
straight one, `A = u²`. -/
theorem mk_turned (hψ : IsPositivePlaneChart o χ) :
    StatedSkeinAlgebra.mk o u (W.replaced isLocalFamily_turned 0) =
      ((-((u ^ 2) ^ 3) : Rˣ) : R) • StatedSkeinAlgebra.mk o u T := by
  set φ := windowMap χ (fun _ => c) r
  set out : Set (FramedPoint F) := {p ∈ T.support | p.proj ∉ φ '' modelBox}
  set K := out ∪ columnPieces χ c r (range kinkPt \ modelBox)
  have hX : IsPositivePlaneChart o (turnCrossingChart χ) :=
    hψ.comp_affine toWindowPlane det_toWindowPlane_pos _
  have hK : IsColumn (turnCrossingChart χ ∘ planePoint) modelBox c r K :=
    isColumn_turnCrossingChart W.chart W.pos.ne' W.pos W.bottom W.top _ fun p hp => hp.2
  have agrees : ∀ {P S : Set Space}, P ∩ modelBox = S ∩ modelBox →
      P \ modelBox = range kinkPt \ modelBox →
      out ∪ columnPieces χ c r P =
        K ∪ columnPiece (turnCrossingChart χ ∘ planePoint) c r (S ∩ modelBox) := fun hin hout => by
    rw [columnPieces_eq W.chart hin hout, union_assoc]
  have hkink : AgreesInColumn (turnCrossingChart χ ∘ planePoint) modelBox c r K T.statedEnds
      crossingModel ∅ (W.replaced isLocalFamily_kinkRaise 0) := by
    refine ⟨?_, ?_⟩
    · rw [← agrees range_kinkPt_inter rfl]
      exact W.support_moved_pieces _ _ (show (-32 : ℝ) ≠ 0 by norm_num) fun σ => by
        simp [kinkRaise, kinkPt, toWindow_pt, smoothTransition.zero]
    · simp only [columnEnds, image_empty, union_empty]
      exact W.statedEnds_moved _ _ _
  obtain ⟨αA, αB, hA, hB, hT⟩ := exists_smoothings hX hK hkink
  have hE : ∀ {α : StatedTangle F} {S : Set Space},
      AgreesInColumn (turnCrossingChart χ ∘ planePoint)
      modelBox c r K T.statedEnds S ∅ α → α.statedEnds = T.statedEnds := fun h => by
    rw [h.2]; simp [columnEnds]
  have hB' : αB.IsIsotopic T := by
    refine (StatedTangle.isIsotopic_of_statedEnds_eq ?_
      ((hE hB).trans (W.statedEnds_moved _ _ _).symm)).trans _ _ _ W.isIsotopic_smoothing
    rw [hB.1, ← agrees range_smoothPt_inter range_smoothPt_diff]
    exact (W.support_moved_pieces _ _ (show (32 : ℝ) ≠ 0 by norm_num) fun σ => by
      simp [smoothStraighten, smoothPt, toWindow_pt, smoothTransition.zero]).symm
  obtain ⟨γ, hγ, hloop⟩ := W.exists_isStatedTrivialLoop hψ
    (by rw [hA.1, ← agrees union_ridgePt_ovalPt_inter union_ridgePt_ovalPt_diff]) (hE hA)
  rw [← StatedSkeinAlgebra.mk_congr W.isIsotopic_kink, StatedSkeinAlgebra.mk_kauffman hT,
    StatedSkeinAlgebra.mk_congr hγ, StatedSkeinAlgebra.mk_congr hB',
    StatedSkeinAlgebra.mk_trivialLoop hloop, smul_smul, ← add_smul]
  congr 1
  have h1 : ((u ^ 2 : Rˣ) : R) * (↑(u ^ 2)⁻¹ : R) = 1 := (u ^ 2).mul_inv
  rw [Units.val_neg, Units.val_pow_eq_pow_val (u ^ 2) 3]
  linear_combination -(↑(u ^ 2)⁻¹ : R) * h1

end IsColumnTrack

end Canon.Skein

end
