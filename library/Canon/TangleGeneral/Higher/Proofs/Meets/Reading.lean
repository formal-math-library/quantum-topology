import Canon.TangleGeneral.Higher.Proofs.Birth.WalledBridge
import Canon.TangleGeneral.Higher.Proofs.Classes.Middle
import Canon.TangleGeneral.Higher.Proofs.Meets.ReadingFrames
import Canon.TangleGeneral.Higher.Proofs.Morse.Reading
import Canon.TangleGeneral.Higher.Proofs.Morse.RowTurnValue
import Canon.TangleGeneral.Higher.Proofs.Classes.Slope.Condition

/-!
# The reading at the new points of a meet of slope classes

The slope classes record the vectors of a frame with each coordinate multiplied by the exponential
of half its weight.  So a meet reads at a new point the turn there scaled in the same way, the
scales fading to one along the path, which keeps the frame of the last coordinates at the end.
At a new point of the middle of a step the turn so scaled starts at a frame of the meet.

## Main definitions

* `TangleGeneral.Higher.scaledFrames`: paths of frames scaled by weights, fading at the end.
* `TangleGeneral.Higher.normalTurn`: turns scaled in this way.
* `TangleGeneral.Higher.meetTurnValue G₀`: the scaled turns at the new points.
* `TangleGeneral.Higher.meetTurnReading`: the reading of a centred step in the frames of a meet.

## Main results

* `TangleGeneral.Higher.exists_startDir_normalTurn`: the start of a scaled turn.
* `TangleGeneral.Higher.euclidVectorL_coordVector_mem_start`: frames of charts lie in the start.
* `TangleGeneral.Higher.mem_meetFrames_meetTurnValue`: **the new points start in the meet.**
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism CobordismGeneral HigherBord HigherTangle
  HigherCat
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap pathStart LabelledSimplex PathSpace)
open TangleGeneral.Local (Sub)
open TangleGeneral.FramedFunctions (HasDataAt)
open TangleGeneral.Generation (newPart)

noncomputable section

namespace TangleGeneral.Higher

/-- Two values at marked points as one. -/
def PointMarking.PointValue.pair {N : ℕ} {F : Local.Diagram N} {M : PointMarking F} {R R' : Type}
    [TopologicalSpace R] [TopologicalSpace R'] (v : M.PointValue R) (v' : M.PointValue R') :
    M.PointValue (R × R') where
  value z := (v.value z).prodMk (v'.value z)
  value_map f z y s h := Prod.ext (v.value_map f z y s h) (v'.value_map f z y s h)
  value_app := fun {_ _} g {_} z y s h ↦
    Prod.ext (v.value_app g z y s h) (v'.value_app g z y s h)

variable {k n : ℕ}

/-- The coordinates scaled by the exponentials of half the weights, times a factor. -/
def weightScale (u : ℝ) (w : Fin (k + (n + 1)) → ℝ) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ContinuousLinearMap.pi fun a ↦ Real.exp (u * (w a / 2)) • ContinuousLinearMap.proj a

/-- Its values. -/
@[simp]
theorem weightScale_apply (u : ℝ) (w v : Fin (k + (n + 1)) → ℝ) (a : Fin (k + (n + 1))) :
    weightScale u w v a = Real.exp (u * (w a / 2)) * v a := by
  simp [weightScale]

/-- **Paths of frames scaled by weights**, the scales fading to one at the end. -/
def scaledFrames : C((Fin (k + (n + 1)) → ℝ) × CapFrames k n, CapFrames k n) :=
  let F : C((Fin (k + (n + 1)) → ℝ) × CapFrames k n,
      C(unitInterval, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))) :=
    (⟨fun q ↦ (weightScale (1 - (q.2 : ℝ)) q.1.1).comp (q.1.2.1 q.2), by
      refine Continuous.clm_comp (continuous_clm_apply.2 fun v ↦ continuous_pi fun a ↦ ?_)
        ((continuous_subtype_val.comp continuous_fst.snd).eval continuous_snd)
      simp only [weightScale_apply]
      fun_prop⟩ : C(((Fin (k + (n + 1)) → ℝ) × CapFrames k n) × unitInterval,
        (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))).curry
  ⟨fun q ↦ ⟨F q,
    fun t v v' h ↦ q.2.2.1 t <| funext fun a ↦ by
      have e := congrFun h a
      exact mul_left_cancel₀ (Real.exp_pos ((1 - (t : ℝ)) * (q.1 a / 2))).ne'
        (by simpa [F] using e),
    fun v ↦ by simp [F, q.2.2.2.1 v],
    ContinuousLinearMap.ext fun v ↦ funext fun a ↦ by simp [F, q.2.2.2.2]⟩,
    F.continuous.subtype_mk _⟩

/-- The start of scaled frames. -/
theorem scaledFrames_zero (w : Fin (k + (n + 1)) → ℝ) (f : CapFrames k n) :
    (scaledFrames (w, f)).1 0 = (weightScale 1 w).comp (f.1 0) := by
  show (weightScale (1 - ((0 : unitInterval) : ℝ)) w).comp (f.1 0) = _
  simp

/-- **Turns scaled by weights.** -/
def normalTurn : C((Fin (k + (n + 1)) → ℝ) × CapTurn k n, CapTurn k n) :=
  CapFrames.plane.comp (scaledFrames.comp ((ContinuousMap.id _).prodMap CapTurn.frames))

/-- A path of frames starts at the frames of its turn after a change of basis. -/
theorem exists_startDir_plane (f : CapFrames k n) :
    ∃ C : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ), Function.Injective C ∧
      (startDir (CapTurn.frames (CapFrames.plane f))).comp C = (horizontal k n).comp (f.1 0) :=
  ⟨f.change 0, f.injective_change 0,
    ContinuousLinearMap.ext fun v ↦ congrArg (horizontal k n) (f.lift_change 0 v)⟩

/-- The scaled start of a turn is the start of the scaled turn after a change of basis. -/
theorem exists_startDir_normalTurn (w : Fin (k + (n + 1)) → ℝ) (γ : CapTurn k n) :
    ∃ C : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ), Function.Injective C ∧
      (startDir (CapTurn.frames (normalTurn (w, γ)))).comp C =
        (horizontal k n).comp ((weightScale 1 w).comp ((CapTurn.frames γ).1 0)) := by
  rw [normalTurn, ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.prodMap_apply,
    Prod.map_apply, ContinuousMap.id_apply, ← scaledFrames_zero]
  exact exists_startDir_plane _

/-- A tangent frame at the start of a turn is a change of its starting frame. -/
theorem CapTurn.exists_frames_comp_eq (γ : CapTurn k n)
    {u : Fin (n + 1) → Fin (k + (n + 1)) → ℝ}
    (hu : LinearIndependent ℝ u)
    (hmem : ∀ i, euclidVectorL (k + (n + 1)) (u i) ∈ (γ.1 0).toSubmoduleᗮ) :
    ∃ C : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ), Function.Injective C ∧
      ((CapTurn.frames γ).1 0).comp C = frameMap u := by
  have hex : ∀ i, ∃ τ, (CapTurn.frames γ).1 0 τ = u i := fun i ↦ by
    have hi := hmem i
    rw [γ.toSubmodule_eq 0, Submodule.orthogonal_orthogonal] at hi
    obtain ⟨w, hw⟩ := hi
    refine ⟨EuclideanSpace.equiv (Fin (n + 1)) ℝ w, euclidVectorL_injective _ ?_⟩
    refine (euclidVectorL_boxCoords _).trans ?_
    show γ.frameAt 0 ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm _) = _
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  choose τ hτ using hex
  have e : ((CapTurn.frames γ).1 0).comp (frameMap τ) = frameMap u :=
    ContinuousLinearMap.ext fun v ↦ by simp [frameMap_apply, map_sum, hτ]
  refine ⟨frameMap τ, fun v v' h ↦ ?_, e⟩
  have h' := congrArg ((CapTurn.frames γ).1 0) h
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, e, frameMap_apply,
    frameMap_apply] at h'
  exact funext <| Fintype.linearIndependent_iffₛ.1 hu v v' h'

variable {ι : Type*} {p : Fin (n + 2)}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

/-- **A scaled turn starts in the meet when a normalised frame of its start does.** -/
theorem mem_meetFrames_normalTurn_iff (t : Fin (k + (n + 1 + 1)) → ℝ) (γ : CapTurn k (n + 1))
    {f : Fin (n + 1 + 1) → Canon.Bordism.Ambient (n + 1 + 1)}
    (hf : LinearIndependent ℝ fun i ↦ coordVector (k := k) (f i))
    (hmem : ∀ i,
      euclidVectorL (k + (n + 1 + 1)) (coordVector (f i)) ∈ (γ.1 0).toSubmoduleᗮ) :
    startDir (CapTurn.frames (normalTurn (t, γ))) ∈ meetFrames p g ↔
      frameMap (normalFrame (k := k) t f) ∈ meetFrames p g := by
  obtain ⟨C, hC, hCe⟩ := exists_startDir_normalTurn t γ
  obtain ⟨C', hC', hC'e⟩ := γ.exists_frames_comp_eq hf hmem
  have e : frameMap (normalFrame (k := k) t f) =
      ((startDir (CapTurn.frames (normalTurn (t, γ)))).comp C).comp C' := by
    rw [hCe, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hC'e]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, frameMap_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (v i • ·) ?_
    exact congrArg (horizontal k (n + 1)) (funext fun a ↦ by simp)
  rw [e, mem_meetFrames_comp_iff hC', mem_meetFrames_comp_iff hC]

variable (G₀ : MarkCondition k (n + 1) (Mark k n))

/-- The weights of the marks at the new points. -/
def newWeights :
    (newMarking (baseMap 0 k (n + 1)) G₀).PointValue (Fin (k + (n + 1)) → ℝ) :=
  (pointLabelValue (M := newMarking (baseMap 0 k (n + 1)) G₀) fun _ _ _ h ↦ h.1.1).map
    ⟨fun w ↦ w.1.1.2.2.2, (continuous_fst.comp continuous_subtype_val).snd.snd.snd⟩

/-- **The turns at the new points scaled by the weights of the marks.** -/
def meetTurnValue : (newMarking (baseMap 0 k (n + 1)) G₀).PointValue (CapTurn k n) :=
  ((newWeights G₀).pair (newTurnValue G₀)).map normalTurn

variable {G₀} in
/-- **The frame of a chart at a new point lies in the start of the turn there.** -/
theorem euclidVectorL_coordVector_mem_start {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj K).obj L)
    (x : (newMarking (baseMap 0 k (n + 1)) G₀).Point z)
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (prependTimesEquiv k (n + 1) ''
        (simplexMembers (z : LabelledSimplex _ _ _) x.1.2).base.union)
      (prependTimesEquiv k (n + 1) ((0 : ℕ → ℝ), x.1.1)) f c) (i : Fin (n + 1)) :
    euclidVectorL (k + (n + 1)) (coordVector (f i)) ∈
      (((newTurnValue G₀).value z x).1 0).toSubmoduleᗮ := by
  obtain ⟨⟨y, s⟩, hx⟩ := x
  let σ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)))
    (fun i ↦ (K.unop i).len) L.unop.len := z
  have hv := coordVector_mem_verticalSpace (M := σ.M) (x := ((0 : Fin 0 → ℝ), y, s))
    (U := (simplexMembers σ s).base.union) (fun e he' ↦ ?_) hc i
  · let ρ := framedOf k n z
    let P := horizontalPointOf ρ y s hx.1
    have h0 : (((newTurnValue G₀).value z ⟨(y, s), hx⟩).1 0).toSubmodule =
        (tangentSpace (fibre ρ.M s) P.1.1.1)ᗮ :=
      (ρ.framing s).map_zero_eq ⟨P.1.1.1, P.1.2⟩
    rw [h0, Submodule.orthogonal_orthogonal]
    rw [show euclidVectorL (k + (n + 1)) (coordVector (f i)) =
        euclid 0 _ ((0 : Fin 0 → ℝ), coordVector (f i)) from by
      ext (a | a)
      · exact a.elim0
      · rfl]
    exact (ρ.tangentSpace_fibre_eq hx.1.1).ge ⟨_, hv, rfl⟩
  · obtain ⟨h0, hmem⟩ := mem_union_stableTuple.1 he'
    refine ⟨h0, ?_⟩
    rw [show toEuclid (k + (n + 1)) e = euclid 0 _ ((0 : Fin 0 → ℝ), e.2) from
      congrArg (euclid 0 _) (Prod.ext (Subsingleton.elim _ _) rfl)] at hmem
    simpa [HigherTangle.fibre, euclid] using hmem

variable {G₀ : MarkCondition k (n + 1 + 1) (Mark k (n + 1))}
  {G : MarkCondition k (n + 1 + 1) (Mark k (n + 1))}

/-- **The new points of a meet start at frames of the meet**: in the middle of the step of index
`p + 1`, with unchanged coordinates among the matrices. -/
theorem mem_meetFrames_meetTurnValue (hone : ∃ i, g i = 1)
    (h₀ : ∀ {U e w},
      (filtrationCondition k (n + 1) ((p : ℕ) + 1)).Good U e w → G₀.Good U e w)
    (hG : ∀ {U e w}, G.Good U e w → (middleCondition k (n + 1) ((p : ℕ) + 1)).Good U e w ∧
      ∀ i, (slopeCondition k (n + 1) (g i) ((p : ℕ) + 1)).Good U e w)
    {K : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1))).obj K).obj L)
    (x : (newMarking (baseMap 0 k (n + 1 + 1)) G₀).Point z)
    (hz : (markedSub G (baseMap 0 k (n + 1 + 1))).Mem z) :
    startDir (CapTurn.frames ((meetTurnValue G₀).value z x)) ∈ meetFrames p g := by
  obtain ⟨⟨y, s⟩, hx⟩ := x
  let σ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1 + 1))
    (Mark k (n + 1)))) (fun i ↦ (K.unop i).len) L.unop.len := z
  set U := (simplexMembers σ s).base.union with hU
  have he : ((0, y) : Canon.Bordism.Ambient (k + (n + 1 + 1))) ∈ U :=
    mem_union_simplexMembers σ hx.1.1
  have hlab := label_simplexMembers_of_mem σ he
  set lab := σ.label ⟨(toEuclid (k + (n + 1 + 1)) (0, y), s),
    (mem_union_stableTuple.1 he).2⟩
  obtain ⟨hmid, hslope⟩ := hG (hz s _ _ hlab)
  have hnew : ¬ HasFrameData (CriticalData.IsInFiltration ((p : ℕ) + 1)) U (0, y) lab.1.1.2 :=
    fun h ↦ hx.2 lab hlab (h₀ h)
  simp only [HasFrameData, HasDataAt, not_forall] at hnew
  obtain ⟨f, hf, c, hc, hcrit, hnot⟩ := hnew
  -- the data in this frame
  set J := criticalData c (slopeLabels lab.1.1.2 f)
  set J₀ := criticalData c (readLabels lab.1.1.2 f)
  have hreg₀ := Generation.isRegular_criticalData hc.contDiffAt_snd (readLabels lab.1.1.2 f)
  have hm : (slopeData (1 : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) J).IsMorse
      ((p : ℕ) + 1) :=
    CriticalData.IsMorse.congr (J := J₀) rfl rfl
      (CriticalData.IsBeforeBirths.isMorse_of_not (hmid f hf c hc hcrit) hnot)
  have hs : ∀ i, HasSlope ((p : ℕ) + 1) (slopeData (g i) J) := fun i ↦
    ((hslope i f hf c hc hcrit).resolve_left fun h ↦ hnot (CriticalData.IsInFiltration.congr
      (J := slopeData (g i) J) rfl rfl (fun _ _ ↦ rfl) h)).2
  have key : frameMap J.label.2 ∈ meetFrames p g := by
    have hJ : (slopeData (1 : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) J).IsRegular :=
      ⟨hreg₀.hessian_eq, hreg₀.transpose_eq, hreg₀.cubic_smul⟩
    rcases le_or_gt (p : ℕ) n with hp | hp
    · exact mem_meetFrames_of_isMorseSlope (J := J) hp hone hJ hm fun i ↦ (hs i).1
    · obtain rfl : p = Fin.last (n + 1) := Fin.ext (by have := p.isLt; simp; omega)
      exact mem_meetFrames_of_isFoldSlope (J := J) hone hJ hm fun i ↦ (hs i).2 (n + 1) rfl
  -- the frame spans the start of the turn
  exact (mem_meetFrames_normalTurn_iff lab.1.1.2.2.2 _ (f := f)
    (linearIndependent_coordVector ⟨hf.linearIndependent, hf.eq_zero⟩)
    (euclidVectorL_coordVector_mem_start z ⟨(y, s), hx⟩ hc)).2 key

/-- **The reading of a centred step by turns from the frames of a meet.** -/
def meetTurnReading (hone : ∃ i, g i = 1)
    (h₀ : ∀ {U e w},
      (filtrationCondition k (n + 1) ((p : ℕ) + 1)).Good U e w → G₀.Good U e w)
    (hG : ∀ {U e w}, G.Good U e w → (middleCondition k (n + 1) ((p : ℕ) + 1)).Good U e w ∧
      ∀ i, (slopeCondition k (n + 1) (g i) ((p : ℕ) + 1)).Good U e w)
    {W : Sub (markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1)))}
    (h : IsCentredStep (newMarking (baseMap 0 k (n + 1 + 1)) G₀) W)
    (hW : W ≤ markedSub G (baseMap 0 k (n + 1 + 1)))
    (K : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ) :
    (newPart h.mem_of_simplicial K : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop
      {γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈ meetFrames p g} :=
  h.readingIn (A := {γ | startDir (CapTurn.frames γ) ∈ meetFrames p g}) (meetTurnValue G₀)
    (fun z x hz ↦ mem_meetFrames_meetTurnValue hone h₀ hG z x (hW z hz)) K

end TangleGeneral.Higher

end
