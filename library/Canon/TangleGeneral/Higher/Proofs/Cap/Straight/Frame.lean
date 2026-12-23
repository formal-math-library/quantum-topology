import Canon.Lemmas.Tangle.Higher.AffineFamily
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Smooth
import Canon.TangleGeneral.Smoothing.Proofs.SmoothMargins

/-!
# Smooth frames of the planes at the starts of turns

Let the planes at the starts of a natural family of cap turns be smooth in the parameter.  A smooth
map near the frame at the start of a turn, projected onto this plane, is a smooth frame of it, and
the frames along the turn, changed by a path of bases which fades to the identity, give a path of
frames which starts there and has exactly the planes of the turn.  The allowed maps form an open
convex set, so such choices are made by a weak equivalence.

## Main definitions

* `TangleGeneral.Higher.CapTurn.planeProj`: the projection onto the plane at the start.
* `TangleGeneral.Higher.CapTurn.IsNearFrame`: the maps near the frame at the start.
* `TangleGeneral.Higher.CapFrames.adjusted`: the changed frames along a turn.
* `TangleGeneral.Higher.frameMargins`: the condition on the chosen maps.
* `TangleGeneral.Higher.chosenFrames`: the paths of frames of the choices.

## Main results

* `TangleGeneral.Higher.CapFrames.plane_adjusted`: the planes are those of the turn.
-/

open CategoryTheory Opposite Function HigherBord HigherTangle HigherCat
open scoped unitInterval ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The orthogonal projection onto the plane at the start of a turn, in box coordinates. -/
def CapTurn.planeProj (γ : CapTurn k n) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (boxCoords _).comp ((γ.complements 0).comp (euclidVectorL _))

/-- It moves continuously. -/
theorem CapTurn.continuous_planeProj : Continuous (CapTurn.planeProj (k := k) (n := n)) :=
  continuous_const.clm_comp ((CapTurn.continuous_complements.comp
    (continuous_id.prodMk continuous_const)).clm_comp continuous_const)

/-- **Its values are combinations of the frame at the start.** -/
theorem CapTurn.exists_frames_eq_planeProj (γ : CapTurn k n) (w : Fin (k + (n + 1)) → ℝ) :
    ∃ v, (CapTurn.frames γ).1 0 v = γ.planeProj w := by
  have hu : γ.complements 0 (euclidVectorL _ w) ∈ ((γ.1 0).toSubmodule)ᗮ := by
    obtain ⟨S, hS, hPS⟩ := isStarProjection_iff_eq_starProjection.1 (γ.1 0).2.1
    rw [RealGrassmannian.toSubmodule, CapTurn.complements, hPS, Submodule.range_starProjection,
      ← Submodule.starProjection_orthogonal']
    exact Submodule.starProjection_apply_mem _ _
  rw [γ.toSubmodule_eq 0, Submodule.orthogonal_orthogonal] at hu
  obtain ⟨z, hz⟩ := hu
  refine ⟨EuclideanSpace.equiv (Fin (n + 1)) ℝ z, ?_⟩
  show boxCoords _ (γ.frameAt 0 ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm _)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (boxCoords _) hz

/-- It fixes the frame at the start. -/
theorem CapTurn.planeProj_frames (γ : CapTurn k n) (v : Fin (n + 1) → ℝ) :
    γ.planeProj ((CapTurn.frames γ).1 0 v) = (CapTurn.frames γ).1 0 v := by
  show boxCoords _ (γ.complements 0 (euclidVectorL _ (boxCoords _ (γ.frameAt 0 _)))) =
    boxCoords _ (γ.frameAt 0 _)
  rw [euclidVectorL_boxCoords]
  simp [CapTurn.complements, γ.apply_frameAt]

/-- The change of basis from the frame at the start of a turn to a map projected to the plane. -/
def CapTurn.changeTo (γ : CapTurn k n) (G : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (leftInverse ((CapTurn.frames γ).1 0)).comp (γ.planeProj.comp G)

/-- **The projected map is the frame at the start after the change of basis.** -/
theorem CapTurn.frames_comp_changeTo (γ : CapTurn k n)
    (G : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    ((CapTurn.frames γ).1 0).comp (γ.changeTo G) = γ.planeProj.comp G := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, hu⟩ := γ.exists_frames_eq_planeProj (G v)
  simp only [CapTurn.changeTo, ContinuousLinearMap.comp_apply]
  rw [← hu, leftInverse_apply ((CapTurn.frames γ).2.1 0)]

/-- For the frame at the start the change is the identity. -/
theorem CapTurn.changeTo_frames (γ : CapTurn k n) :
    γ.changeTo ((CapTurn.frames γ).1 0) = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [CapTurn.changeTo, ContinuousLinearMap.comp_apply, γ.planeProj_frames,
    leftInverse_apply ((CapTurn.frames γ).2.1 0)]
  rfl

/-- The changes of basis move continuously. -/
theorem CapTurn.continuous_changeTo :
    Continuous fun p : CapTurn k n × ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) =>
      p.1.changeTo p.2 := by
  have hF : Continuous fun γ : CapTurn k n => (CapTurn.frames γ).1 0 :=
    (continuous_eval_const 0).comp (continuous_subtype_val.comp CapTurn.frames.continuous)
  have hi : Continuous fun γ : CapTurn k n => leftInverse ((CapTurn.frames γ).1 0) :=
    continuous_iff_continuousAt.2 fun γ =>
      ContinuousAt.comp (g := leftInverse) (f := fun γ : CapTurn k n => (CapTurn.frames γ).1 0)
        (continuousAt_leftInverse ((CapTurn.frames γ).2.1 0)) hF.continuousAt
  exact (hi.comp continuous_fst).clm_comp
    ((CapTurn.continuous_planeProj.comp continuous_fst).clm_comp continuous_snd)

/-- The change of basis to a map is near the identity. -/
def CapTurn.IsNearFrame (γ : CapTurn k n)
    (G : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) : Prop :=
  ‖γ.changeTo G - 1‖ < 1

/-- The turns and maps near frames form an open set. -/
theorem CapTurn.isOpen_setOf_isNearFrame :
    IsOpen {p : CapTurn k n × ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) |
      p.1.IsNearFrame p.2} :=
  isOpen_lt (CapTurn.continuous_changeTo.sub continuous_const).norm continuous_const

/-- An open relation pulled back by a continuous map is open. -/
private theorem isOpen_setOf_comp {X Y T : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] {c : X → Y} (hc : Continuous c) {S : Y → T → Prop}
    (h : IsOpen {p : Y × T | S p.1 p.2}) : IsOpen {q : X × T | S (c q.1) q.2} :=
  h.preimage (hc.prodMap continuous_id)

/-- The maps near the frame of a turn form a convex set. -/
theorem CapTurn.convex_setOf_isNearFrame (γ : CapTurn k n) :
    Convex ℝ {G | γ.IsNearFrame G} := fun G hG G' hG' a b ha hb hab => by
  show ‖γ.changeTo (a • G + b • G') - 1‖ < 1
  have e : γ.changeTo (a • G + b • G') - 1 =
      a • (γ.changeTo G - 1) + b • (γ.changeTo G' - 1) := by
    obtain rfl : b = 1 - a := by linarith
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [CapTurn.changeTo, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      sub_apply, map_add, map_smul]
    module
  rw [e]
  exact mem_ball_zero_iff.1 (convex_ball _ _ (mem_ball_zero_iff.2 hG)
    (mem_ball_zero_iff.2 hG') ha hb hab)

/-- The frame at the start is near itself. -/
theorem CapTurn.isNearFrame_frames (γ : CapTurn k n) :
    γ.IsNearFrame ((CapTurn.frames γ).1 0) := by
  simp [CapTurn.IsNearFrame, CapTurn.changeTo_frames]

variable (k n) in
/-- A turn with a map whose change of basis is near the identity. -/
abbrev NearFrame : Type :=
  {q : CapTurn k n × ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) // q.1.IsNearFrame q.2}

/-- The path of bases from the change to the identity. -/
def NearFrame.basePath (q : NearFrame k n) (t : I) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  1 + (1 - (t : ℝ)) • (q.1.1.changeTo q.1.2 - 1)

/-- Its values are injective. -/
theorem NearFrame.injective_basePath (q : NearFrame k n) (t : I) : Injective (q.basePath t) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => norm_le_zero_iff.1 ?_
  set a := q.1.1.changeTo q.1.2 - 1
  have e : v = -((1 - (t : ℝ)) • a v) := eq_neg_of_add_eq_zero_left hv
  have h : ‖v‖ ≤ ‖a‖ * ‖v‖ := by
    refine le_trans (le_of_eq (congrArg norm e)) ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])).trans (a.le_opNorm v)
  nlinarith [norm_nonneg v, show ‖a‖ < 1 from q.2]

/-- The changes less the identity move continuously. -/
theorem NearFrame.continuous_changeTo_sub :
    Continuous fun q : NearFrame k n => q.1.1.changeTo q.1.2 - 1 :=
  (CapTurn.continuous_changeTo.comp continuous_subtype_val).sub continuous_const

/-- The bases move continuously. -/
theorem NearFrame.continuous_basePath :
    Continuous fun p : NearFrame k n × I => p.1.basePath p.2 :=
  continuous_const.add ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
    (NearFrame.continuous_changeTo_sub.comp continuous_fst))

/-- At the end the basis is the identity. -/
theorem NearFrame.basePath_one (q : NearFrame k n) : q.basePath 1 = 1 := by
  simp [NearFrame.basePath]

/-- At the start it is the change. -/
theorem NearFrame.basePath_zero (q : NearFrame k n) : q.basePath 0 = q.1.1.changeTo q.1.2 := by
  simp [NearFrame.basePath]

/-- The frame along a turn after the change of basis. -/
def NearFrame.frameAlong (q : NearFrame k n) (t : I) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ((CapTurn.frames q.1.1).1 t).comp (q.basePath t)

/-- It moves continuously. -/
theorem NearFrame.continuous_frameAlong :
    Continuous fun p : NearFrame k n × I => p.1.frameAlong p.2 :=
  ((continuous_subtype_val.comp (CapTurn.frames.continuous.comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))).eval
      continuous_snd).clm_comp NearFrame.continuous_basePath

/-- The frames along a turn after the change form a path. -/
def NearFrame.framePath :
    C(NearFrame k n, C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))) :=
  (⟨fun p => p.1.frameAlong p.2, NearFrame.continuous_frameAlong⟩ :
    C(NearFrame k n × I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))).curry

/-- **The frames along a turn, changed by the fading bases.** -/
def CapFrames.adjusted : C(NearFrame k n, CapFrames k n) :=
  ⟨fun q => ⟨NearFrame.framePath q,
      fun t => ((CapTurn.frames q.1.1).2.1 t).comp (q.injective_basePath t),
      fun v => (CapTurn.frames q.1.1).2.2.1 _, by
      show ((CapTurn.frames q.1.1).1 1).comp (q.basePath 1) = _
      rw [q.basePath_one, (CapTurn.frames q.1.1).2.2.2]
      rfl⟩,
    NearFrame.framePath.continuous.subtype_mk _⟩

/-- Paths of frames which differ by changes of basis have the same planes. -/
theorem CapFrames.plane_eq_of_comp (f f' : CapFrames k n)
    (g : I → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (h : ∀ t, f.1 t = (f'.1 t).comp (g t)) :
    CapFrames.plane f = CapFrames.plane f' := by
  refine Subtype.ext (ContinuousMap.ext fun t => ?_)
  rw [CapFrames.plane_apply, CapFrames.plane_apply]
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (normalPlaneOf _).2.1
    (normalPlaneOf _).2.1).2 ?_)
  refine (toSubmodule_normalPlaneOf _).trans (Eq.trans ?_ (toSubmodule_normalPlaneOf _).symm)
  congr 1
  have hg : Surjective (g t) :=
    LinearMap.injective_iff_surjective.1 (Injective.of_comp (f := f'.1 t) (by
      have := f.2.1 t
      rwa [h t] at this))
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨g t v, congrArg (euclidVectorL _) (DFunLike.congr_fun (h t) v).symm⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := hg v
    exact ⟨w, congrArg (euclidVectorL _) (DFunLike.congr_fun (h t) w)⟩

/-- **The planes of the changed frames are those of the turn.** -/
theorem CapFrames.plane_adjusted (q : NearFrame k n) :
    CapFrames.plane (CapFrames.adjusted q) = q.1.1 :=
  (CapFrames.plane_eq_of_comp _ (CapTurn.frames q.1.1) q.basePath fun _ => rfl).trans
    (CapTurn.plane_frames q.1.1)

/-- **They start at the projected map.** -/
theorem CapFrames.startDir_adjusted (q : NearFrame k n) :
    startDir (CapFrames.adjusted q) = (horizontal k n).comp (q.1.1.planeProj.comp q.1.2) := by
  show (horizontal k n).comp (((CapTurn.frames q.1.1).1 0).comp (q.basePath 0)) = _
  rw [q.basePath_zero, q.1.1.frames_comp_changeTo]

variable {K : SSet.{0}} (r : K ⟶ capTurnSet k n)

/-- The turns read from a simplex. -/
def turnsOf {L : SimplexCategoryᵒᵖ} (x : K.obj L) : C(ExtSimplex L.unop.len, CapTurn k n) :=
  r.app L x

/-- The readings of a face. -/
theorem turnsOf_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : K.obj L)
    (s : ExtSimplex L'.unop.len) :
    turnsOf r (K.map f x) s = turnsOf r x (ExtSimplex.map f.unop.toOrderHom s) :=
  congrArg (fun c : C(ExtSimplex L'.unop.len, CapTurn k n) => c s)
    (ConcreteCategory.congr_hom (r.naturality f) x)

/-- **The maps allowed as frames of the planes of a reading.** -/
def frameMargins : SmoothMargins K ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) where
  Allows _ x s G := (turnsOf r x s).IsNearFrame G
  map_iff _ _ f x s G := by rw [turnsOf_map]
  isOpen _ x := isOpen_setOf_comp (turnsOf r x).continuous CapTurn.isOpen_setOf_isNearFrame
  convex _ x s := CapTurn.convex_setOf_isNearFrame _
  exists_allows _ x s := ⟨_, CapTurn.isNearFrame_frames (turnsOf r x s)⟩

variable (hr : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L),
  ExtSimplex.IsSmooth fun s => ((turnsOf r x s).1 0).1)

/-- The turns and choices of a simplex, as near frames. -/
def nearFrames {L : SimplexCategoryᵒᵖ} (z : (frameMargins r).marked.obj L) :
    C(ExtSimplex L.unop.len, NearFrame k n) :=
  ⟨fun s => ⟨(turnsOf r z.1.1 s, z.1.2 s), z.2.2 s⟩,
    ((turnsOf r z.1.1).continuous.prodMk z.2.1.continuous).subtype_mk _⟩

include hr in
/-- Their paths of frames start smoothly. -/
theorem mem_smoothFrameSet_adjusted {L : SimplexCategoryᵒᵖ}
    (z : (frameMargins r).marked.obj L) :
    CapFrames.adjusted.comp (nearFrames r z) ∈ (smoothFrameSet k n).obj L := by
  obtain ⟨P, hP, hP'⟩ := hr L z.1.1
  obtain ⟨G, hG, hG'⟩ := z.2.1
  refine ⟨fun y => (horizontal k n).comp (((boxCoords _).comp ((1 - P y).comp
    (euclidVectorL _))).comp (G y)), ?_, fun s => ?_⟩
  · exact contDiff_const.clm_comp ((contDiff_const.clm_comp
      ((contDiff_const.sub hP).clm_comp contDiff_const)).clm_comp hG)
  · show _ = startDir (CapFrames.adjusted (nearFrames r z s))
    rw [CapFrames.startDir_adjusted]
    dsimp only
    rw [hP' s, hG' s]
    rfl

/-- The turns and choices of a face. -/
theorem nearFrames_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (frameMargins r).marked.obj L) (s : ExtSimplex L'.unop.len) :
    nearFrames r ((frameMargins r).marked.map f z) s =
      nearFrames r z (ExtSimplex.map f.unop.toOrderHom s) :=
  Subtype.ext (Prod.ext (turnsOf_map r f z.1.1 s) rfl)

/-- **The paths of frames of the choices.** -/
def chosenFrames : (frameMargins r).marked ⟶ (smoothFrameSet k n : SSet.{0}) where
  app _ := ↾fun z => ⟨CapFrames.adjusted.comp (nearFrames r z),
    mem_smoothFrameSet_adjusted r hr z⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext <| show CapFrames.adjusted.comp (nearFrames r ((frameMargins r).marked.map f z)) =
        (ContinuousMap.yonedaPresheaf extSimplexTop (CapFrames k n) : SSet.{0}).map f
          (CapFrames.adjusted.comp (nearFrames r z)) from
      ContinuousMap.ext fun s => congrArg CapFrames.adjusted (nearFrames_map r f z s)

end TangleGeneral.Higher
