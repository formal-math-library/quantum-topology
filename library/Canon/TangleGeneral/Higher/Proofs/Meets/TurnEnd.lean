import Canon.TangleGeneral.Higher.Proofs.Birth.PathStage
import Canon.TangleGeneral.Higher.Proofs.Meets.TurnFrames

/-!
# From the turns after the zoom to those of the starts

When a deformation ends with waiting turns carried along the factors left to run of the squeeze
and sheared by the differential of the height of the start, the homotopy of frames moves the paths
of planes alone to the sheared turns of the starts.  So where its end has the intervals, points and
marks of the starts of the long boxes of a meet, the new deformation ends at these starts.

## Main definitions

* `TangleGeneral.Higher.endPaths`: the paths of planes of the homotopy.
* `TangleGeneral.Higher.HasWaitingTurns`: the paths after the zoom.
* `TangleGeneral.Higher.turnEndStage`: **the deformation.**

## Main results

* `TangleGeneral.Higher.toSimplex_turnEndStage_zero`: it starts at the end of the last one.
* `TangleGeneral.Higher.turnEndStage_eq_boxStart`: **it ends at the starts.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart points)
open TangleGeneral.Continuous
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section Paths

variable {k n : ℕ} {ι : Type*} [Finite ι] {p : Fin (n + 2)}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  (hone : ∃ a, g a = 1)
  {L L' : SimplexCategoryᵒᵖ} (z : (meetFrameSet p g : SSet.{0}).obj L)

/-- **The differential of the height of a start** at the positions and parameters. -/
def startSlope : C(EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 2))) × ExtSimplex L.unop.len,
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ) :=
  ⟨fun x ↦ fderiv ℝ (fun y ↦ meetStartHeight hone z (y, x.2.1))
      (horizontal k (n + 1) fun i ↦ x.1 (Sum.inr i)), by
    have hH := contDiff_meetStartHeight hone z
    have hx : Continuous fun x : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 2))) ×
        ExtSimplex L.unop.len ↦
          ((horizontal k (n + 1) fun i ↦ x.1 (Sum.inr i)), x.2.1) :=
      ((horizontal k (n + 1)).continuous.comp (continuous_pi fun i ↦
        (EuclideanSpace.proj (Sum.inr i)).continuous.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd)
    refine (((hH.continuous_fderiv (by simp)).comp hx).clm_comp (continuous_const
      (y := ContinuousLinearMap.inl ℝ (Fin (k + (n + 1)) → ℝ)
        (Fin (L.unop.len + 1) → ℝ)))).congr fun x ↦ ?_
    exact ((HasFDerivAt.comp (g := meetStartHeight hone z) _
      (hH.differentiable (by simp) _).hasFDerivAt
        (hasFDerivAt_prodMk_left _ x.2.1)).fderiv).symm⟩

/-- **The paths of planes of the homotopy** at given shares of the parameters. -/
def endPaths (a : C(ExtSimplex L.unop.len, I)) :
    C(EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 2))) × ExtSimplex L.unop.len,
      PlanePath k (n + 2)) :=
  (⟨fun q ↦ normalPlaneOf
      (injective_endFrame hone (smoothPoint z q.1.2) (startSlope hone z q.1) (a q.1.2) q.2),
    continuous_normalPlaneOf ((continuous_endFrame hone).comp
      ((((smoothPoint z).continuous.comp continuous_fst.snd).prodMk
        ((startSlope hone z).continuous.comp continuous_fst)).prodMk
          ((a.continuous.comp continuous_fst.snd).prodMk continuous_snd))) fun _ ↦
      injective_endFrame hone _ _ _ _⟩ :
    C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 2))) × ExtSimplex L.unop.len) × I,
      Plane k (n + 2))).curry

/-- Their planes. -/
theorem toSubmodule_endPaths (a : C(ExtSimplex L.unop.len, I))
    (x : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 2))) × ExtSimplex L.unop.len) (τ : I) :
    (endPaths hone z a x τ).toSubmodule =
      (LinearMap.range ((euclidVectorL (k + (n + 2))).comp
        (endFrame hone (smoothPoint z x.2) (startSlope hone z x) (a x.2) τ)).toLinearMap)ᗮ :=
  toSubmodule_normalPlaneOf (injective_endFrame hone _ _ _ τ)

omit [Finite ι] hone z in
/-- Planes are determined by their subspaces. -/
theorem plane_eq_of_toSubmodule {P P' : Plane k n} (h : P.toSubmodule = P'.toSubmodule) : P = P' :=
  Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff P.2.1 P'.2.1).2 h)

variable (φ : L ⟶ L')

/-- The differentials are natural. -/
theorem startSlope_map (y : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 2))))
    (s : ExtSimplex L'.unop.len) :
    startSlope hone ((meetFrameSet p g : SSet.{0}).map φ z) (y, s) =
      startSlope hone z (y, ExtSimplex.map φ.unop.toOrderHom s) := by
  refine congrArg (fun h ↦ fderiv ℝ h (horizontal k (n + 1) fun i ↦ y (Sum.inr i)))
    (funext fun x ↦ ?_)
  simp only [meetStartHeight, flatHeight, pairAxisProfile, meetValue_map]

/-- So are the paths. -/
theorem endPaths_map {a : C(ExtSimplex L.unop.len, I)} {a' : C(ExtSimplex L'.unop.len, I)}
    (ha : ∀ s, a' s = a (ExtSimplex.map φ.unop.toOrderHom s))
    (y : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 2)))) (s : ExtSimplex L'.unop.len) :
    endPaths hone ((meetFrameSet p g : SSet.{0}).map φ z) a' (y, s) =
      endPaths hone z a (y, ExtSimplex.map φ.unop.toOrderHom s) := by
  refine ContinuousMap.ext fun τ ↦ plane_eq_of_toSubmodule ?_
  rw [toSubmodule_endPaths, toSubmodule_endPaths, startSlope_map, smoothPoint_map, ha]

variable {kk : Fin (k + (n + 2)) → ℕ}
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 2)
    (pathStart (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1)))) kk L.unop.len)

/-- **The waiting turns after the zoom**: the paths of the homotopy at the share zero. -/
def HasWaitingTurns : Prop :=
  ∀ (q : points ρ.M) (τ : I), ((ρ.label q).1.2 τ).toSubmodule =
    (LinearMap.range ((euclidVectorL (k + (n + 2))).comp
      (endFrame hone (smoothPoint z q.1.2) (startSlope hone z q.1) 0 τ)).toLinearMap)ᗮ

variable {hone z ρ}

/-- Waiting turns have the ends of all paths of the homotopy. -/
theorem HasWaitingTurns.hasEndsOf (h : HasWaitingTurns hone z ρ)
    (a : C(ExtSimplex L.unop.len, I)) : HasEndsOf ρ (endPaths hone z a) := fun q ↦ by
  constructor <;> refine plane_eq_of_toSubmodule ?_ <;> rw [h, toSubmodule_endPaths]
  · rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp, LinearMap.range_comp]
    refine congrArg (fun W ↦ (Submodule.map _ W)ᗮ) ?_
    exact (range_endFrame_start ..).trans (range_endFrame_start ..).symm
  · rw [endFrame_end, endFrame_end]

end Paths

section Stage

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hp : (p : ℕ) ≤ m) (hone : ∃ i : s, g i = 1)
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} (last : S.Stage)
  (u : ∀ {L : SimplexCategoryᵒᵖ}, S.Data L → (meetParameters p g s).obj L)
  (hcongr : ∀ {L : SimplexCategoryᵒᵖ} {D D' : S.Data L},
    S.toSimplex D = S.toSimplex D' → u D = u D')
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (D : S.Data L),
    u (S.comap f D) = (meetParameters p g s).map f (u D))
  (hlast : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L),
    HasWaitingTurns hone (u D) (endFamily last D))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (γ : C(EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 2))) × ExtSimplex L.unop.len,
      PlanePath k (m + 2))) (h : HasEndsOf (endFamily last D) γ),
    changePaths (endFamily last D) γ h ∈ Z.obj L)

/-- The shares at times of the vertices. -/
def stepShare {l : ℕ} (w : Fin (l + 1) → ℝ) : C(ExtSimplex l, I) :=
  ⟨fun x ↦ ⟨ExtSimplex.stepTime w x, stepTime_mem w x⟩,
    (isSmooth_stepTime w).continuous.subtype_mk _⟩

/-- The paths from the waiting turns to those of the starts. -/
def turnEndChoice : PathChoice Z S last where
  path w D := endPaths hone (u D) (stepShare w)
  hasEnds _ D := (hlast D).hasEndsOf _
  mem _ D := hmem D _ _
  congr := fun {_} _ {_ _} h x ↦ by rw [hcongr h]
  natural := fun {_ _} f w D y x ↦ by
    rw [hnat]
    exact endPaths_map hone (u D) f
      (fun r ↦ Subtype.ext (ExtSimplex.stepTime_map _ w r).symm) y x

/-- **The deformation to the turns of the starts.** -/
def turnEndStage : S.Stage :=
  (turnEndChoice hone last u hcongr hnat hlast hmem).stage

variable {L : SimplexCategoryᵒᵖ}

/-- **It starts at the end of the last one.** -/
theorem toSimplex_turnEndStage_zero (D : S.Data L) :
    S.toSimplex ((turnEndStage hone last u hcongr hnat hlast hmem).deform (fun _ ↦ 0) D) =
      S.toSimplex (last.deform (fun _ ↦ 1) D) := by
  refine (turnEndChoice hone last u hcongr hnat hlast hmem).toSimplex_stage_eq_self _ D
    fun q ↦ ContinuousMap.ext fun τ ↦ plane_eq_of_toSubmodule ?_
  refine (toSubmodule_endPaths hone (u D) _ q.1 τ).trans ?_
  rw [show stepShare (fun _ : Fin (L.unop.len + 1) ↦ (0 : ℝ)) q.1.2 = 0 from
    Subtype.ext (ExtSimplex.stepTime_zero _)]
  exact (hlast D q τ).symm

/-- **It continues reached deformations.** -/
theorem isReached_turnEndStage {f₀ : S.Stage} (hreach : SimplexData.Stage.IsReached f₀ last) :
    SimplexData.Stage.IsReached f₀ (turnEndStage hone last u hcongr hnat hlast hmem) :=
  hreach.step fun _ D ↦ (toSimplex_turnEndStage_zero hone last u hcongr hnat hlast hmem D).symm

/-- **It ends at the starts of the long boxes** where the end of the last one has their intervals,
points and marks. -/
theorem turnEndStage_eq_boxStart (v : Mark k (m + 1)) (D : S.Data L)
    (c : d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)))
    (hI : (endFamily last D).I = startIntervals c)
    (hM : ∀ x : Total 0 (k + (m + 2)) L.unop.len, x ∈ (endFamily last D).M ↔
      x.2 ∈ boxFamily (endFamily last D).I ∧
      (fun r ↦ horizontal k (m + 1) x.2.1 r /
          squeezeScale p (meetMap p hone (startDir (smoothPoint (u D) x.2.2).1)) r) ∈
        LinearMap.range (startDir (smoothPoint (u D) x.2.2).1).toLinearMap ∧
      x.2.1 (Fin.last (k + (m + 1))) =
        meetStartHeight hone (u D) (horizontal k (m + 1) x.2.1, x.2.2.1))
    (hmark : ∀ q, ((endFamily last D).label q).1.1.2 =
      squeezeMark p (meetMap p hone (startDir (smoothPoint (u D) q.1.2).1)) v) :
    (S.toSimplex
        ((turnEndStage hone last u hcongr hnat hlast hmem).deform (fun _ ↦ 1) D)).1 =
      ((boxStart (meetBend hone v)).app d).app L (ULift.up c, u D) := by
  rw [turnEndStage, PathChoice.toSimplex_stage]
  refine eq_boxStart_meetBend_app hone v (ULift.up c, u D) _ hI hM (fun q ↦ hmark q)
    fun q t ↦ ?_
  refine (toSubmodule_endPaths hone (u D) _ q.1 t).trans ?_
  rw [show stepShare (fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ)) q.1.2 = 1 from
    Subtype.ext (ExtSimplex.stepTime_one _), endFrame_one]
  rfl

end Stage

end TangleGeneral.Higher

end
