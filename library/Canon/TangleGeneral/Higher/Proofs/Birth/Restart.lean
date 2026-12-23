import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothHomotopy
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Smooth

/-!
# Restarting paths of frames

A deformation of starting frames which begins at the identity prolongs a path of frames
backwards: it first runs back to the old start and then follows the old path.  On families read
smoothly this gives a map homotopic to the identity, whose starting frames are the deformed ones.
So families over special planes, as the planes through the axes of some rows, model all of them.

## Main definitions

* `TangleGeneral.Higher.StartChange V`: deformations of starting frames in a set.
* `TangleGeneral.Higher.StartChange.restarted`: the prolonged paths.
* `TangleGeneral.Higher.StartChange.map`: the map on families read smoothly.

## Main results

* `TangleGeneral.Higher.StartChange.startDir_restarted`: the new starting frames.
* `TangleGeneral.Higher.StartChange.mk_map`: **the map is homotopic to the identity.**
-/

open CategoryTheory HigherBord HigherCat Set
open TangleGeneral.Generation (smoothPart)
open scoped unitInterval ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **A deformation of starting frames in a set**, beginning at the identity, by injective frames
in the set, smooth at smooth times and starting frames. -/
structure StartChange (V : Set ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))) where
  /-- The deformed frames. -/
  start : C(I × {f : CapFrames k n // startDir f ∈ V}, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
  /-- It begins at the start. -/
  start_zero : ∀ f, start (0, f) = startDir f.1
  /-- The deformed frames are injective. -/
  injective : ∀ p, Function.Injective (start p)
  /-- They stay in the set. -/
  mem : ∀ p, start p ∈ V
  /-- Smooth times and starts give smooth frames. -/
  smooth : ∀ {l : ℕ} (x : C(ExtSimplex l, {f : CapFrames k n // startDir f ∈ V}))
    (w : ExtSimplex l → I), ExtSimplex.IsSmooth (fun s ↦ startDirOn V (x s)) →
      ExtSimplex.IsSmooth (fun s ↦ (w s : ℝ)) → ExtSimplex.IsSmooth fun s ↦ start (w s, x s)

namespace StartChange

variable {V : Set ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))} (E : StartChange V)

/-- The time left to run back. -/
def backTime (u t : I) : I :=
  projIcc 0 1 zero_le_one ((u : ℝ) - 2 * t)

/-- The time along the old path. -/
def onwardTime (u t : I) : I :=
  projIcc 0 1 zero_le_one (((t : ℝ) - u / 2) / (1 - u / 2))

/-- The frames of the prolonged path. -/
def restartFrame (p : (I × {f : CapFrames k n // startDir f ∈ V}) × I) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  p.1.2.1.1 (onwardTime p.1.1 p.2) +
    (horizontalIncl k n).comp (E.start (backTime p.1.1 p.2, p.1.2) - startDir p.1.2.1)

/-- They move continuously. -/
theorem continuous_restartFrame : Continuous E.restartFrame := by
  have h₁ : Continuous fun p : (I × {f : CapFrames k n // startDir f ∈ V}) × I ↦
      onwardTime p.1.1 p.2 := by
    refine continuous_projIcc.comp (Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_)
    have := p.1.1.2.2
    exact ne_of_gt (by linarith)
  have h₂ : Continuous fun p : (I × {f : CapFrames k n // startDir f ∈ V}) × I ↦
      backTime p.1.1 p.2 := continuous_projIcc.comp (by fun_prop)
  have hf : Continuous fun p : (I × {f : CapFrames k n // startDir f ∈ V}) × I ↦ p.1.2 := by
    fun_prop
  exact ((continuous_subtype_val.comp (continuous_subtype_val.comp hf)).eval h₁).add
    (continuous_const.clm_comp ((E.start.continuous.comp (h₂.prodMk hf)).sub
      (startDir.continuous.comp (continuous_subtype_val.comp hf))))

/-- The frames are the deformed starts, then those of the old path. -/
theorem restartFrame_eq (u t : I) (f : {f : CapFrames k n // startDir f ∈ V}) :
    E.restartFrame ((u, f), t) = if 2 * (t : ℝ) ≤ u then
      (horizontalIncl k n).comp (E.start (backTime u t, f)) else f.1.1 (onwardTime u t) := by
  have hu := u.2
  have hden : 0 < 1 - (u : ℝ) / 2 := by linarith [hu.2]
  split_ifs with h
  · have e : onwardTime u t = 0 :=
      projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
    simp [restartFrame, e, ContinuousLinearMap.comp_sub, horizontalIncl_comp_startDir]
  · have e : backTime u t = 0 := projIcc_of_le_left _ (by linarith [not_le.1 h])
    simp [restartFrame, e, E.start_zero]

/-- At time zero the deformed start. -/
theorem restartFrame_zero (u : I) (f : {f : CapFrames k n // startDir f ∈ V}) :
    E.restartFrame ((u, f), 0) = (horizontalIncl k n).comp (E.start (u, f)) := by
  rw [restartFrame_eq, if_pos (by simpa using u.2.1),
    show backTime u 0 = u by simp [backTime, projIcc_val]]

/-- At time one the frame of the last coordinates. -/
theorem restartFrame_one (u : I) (f : {f : CapFrames k n // startDir f ∈ V}) :
    E.restartFrame ((u, f), 1) = lastFrame k n := by
  have hu := u.2
  rw [restartFrame_eq, if_neg (by simp; linarith [hu.2]),
    show onwardTime u 1 = 1 from projIcc_of_right_le _ ((one_le_div (by linarith [hu.2])).2 le_rfl),
    f.1.2.2.2]

/-- They are injective. -/
theorem injective_restartFrame (p : (I × {f : CapFrames k n // startDir f ∈ V}) × I) :
    Function.Injective (E.restartFrame p) := by
  obtain ⟨⟨u, f⟩, t⟩ := p
  rw [restartFrame_eq]
  split_ifs
  · refine fun v w h ↦ E.injective (backTime u t, f) (funext fun i ↦ ?_)
    simpa [horizontalIncl] using congrFun h i.castSucc
  · exact f.1.2.1 _

/-- The prolonged path. -/
def restartPath :
    C(I × {f : CapFrames k n // startDir f ∈ V},
      C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))) :=
  ContinuousMap.curry ⟨E.restartFrame, E.continuous_restartFrame⟩

/-- It is a path of frames from a horizontal one to that of the last coordinates. -/
theorem restartPath_spec (p : I × {f : CapFrames k n // startDir f ∈ V}) :
    (∀ t, Function.Injective (E.restartPath p t)) ∧
      (∀ v, E.restartPath p 0 v (Fin.last (k + n)) = 0) ∧ E.restartPath p 1 = lastFrame k n :=
  ⟨fun t ↦ E.injective_restartFrame (p, t), fun v ↦ by
    show E.restartFrame (p, 0) v (Fin.last (k + n)) = 0
    rw [E.restartFrame_zero p.1 p.2]
    exact horizontalIncl_last _, E.restartFrame_one p.1 p.2⟩

/-- Its starting frame is the deformed one. -/
theorem startDir_restartPath (p : I × {f : CapFrames k n // startDir f ∈ V}) :
    startDir ⟨E.restartPath p, E.restartPath_spec p⟩ = E.start p := by
  refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
  show horizontal k n (E.restartFrame (p, 0) v) i = _
  rw [E.restartFrame_zero p.1 p.2]
  simp [horizontal, horizontalIncl]

/-- **The prolonged paths.** -/
def restarted : C(I × {f : CapFrames k n // startDir f ∈ V},
    {f : CapFrames k n // startDir f ∈ V}) :=
  ⟨fun p ↦ ⟨⟨E.restartPath p, E.restartPath_spec p⟩, (E.startDir_restartPath p).symm ▸ E.mem p⟩,
    (E.restartPath.continuous.subtype_mk _).subtype_mk _⟩

/-- **The new starting frames.** -/
theorem startDir_restarted (p : I × {f : CapFrames k n // startDir f ∈ V}) :
    startDir (E.restarted p).1 = E.start p :=
  E.startDir_restartPath p

/-- Without deformation the path stays. -/
theorem restarted_zero (f : {f : CapFrames k n // startDir f ∈ V}) : E.restarted (0, f) = f := by
  refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun t ↦ ?_))
  show E.restartFrame ((0, f), t) = f.1.1 t
  rw [restartFrame_eq]
  have ht := t.2
  split_ifs with h
  · have h0 : t = 0 := Subtype.ext (le_antisymm (by simp at h; simp; linarith) ht.1)
    rw [show backTime 0 t = 0 from projIcc_of_le_left _ (by simp [ht.1]), E.start_zero,
      horizontalIncl_comp_startDir, h0]
  · simp [onwardTime]

/-- **The map of families read smoothly.** -/
def map : (smoothPart (startDirOn (k := k) V) : SSet.{0}) ⟶
    (smoothPart (startDirOn (k := k) V) : SSet.{0}) where
  app L := ↾fun x ↦ ⟨(E.restarted.comp ((ContinuousMap.const _ (1 : I)).prodMk (smoothPoint x)) :
      C(ExtSimplex L.unop.len, {f : CapFrames k n // startDir f ∈ V})),
    Generation.isSmooth_congr
      (E.smooth (smoothPoint x) (fun _ ↦ 1) x.2 (ExtSimplex.isSmooth_const _))
      fun s ↦ (E.startDir_restarted (1, smoothPoint x s)).symm⟩
  naturality _ _ _ := rfl

/-- The starting frames of its values are the deformed ones at time one. -/
theorem startDir_map {L : SimplexCategoryᵒᵖ}
    (x : (smoothPart (startDirOn (k := k) V) : SSet.{0}).obj L) (s : ExtSimplex L.unop.len) :
    startDir (smoothPoint (E.map.app L x) s).1 = E.start (1, smoothPoint x s) :=
  E.startDir_restarted (1, smoothPoint x s)

/-- **It is homotopic to the identity.** -/
theorem mk_map : HomotopyClass.mk E.map = HomotopyClass.mk (𝟙 _) := by
  refine (mk_eq_of_deformation
    (E.restarted.comp (((⟨fun r ↦ projIcc 0 1 zero_le_one (Real.smoothTransition r),
      continuous_projIcc.comp Real.smoothTransition.continuous⟩ : C(ℝ, I)).comp
        ContinuousMap.fst).prodMk ContinuousMap.snd))
    (fun x w hx hw ↦ Generation.isSmooth_congr
      (E.smooth x (fun s ↦ projIcc 0 1 zero_le_one (Real.smoothTransition (w s))) hx
        (Generation.isSmooth_congr (hw.comp_contDiff Real.smoothTransition.contDiff) fun s ↦ ?_))
      fun s ↦ (E.startDir_restarted _).symm)
    (𝟙 _) E.map (fun L x s ↦ ?_) fun L x s ↦ ?_).symm
  · exact (congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)).symm
  · show smoothPoint x s =
      E.restarted (projIcc 0 1 zero_le_one (Real.smoothTransition 0), smoothPoint x s)
    rw [Real.smoothTransition.zero, projIcc_left]
    exact (E.restarted_zero _).symm
  · show E.restarted ((1 : I), smoothPoint x s) =
      E.restarted (projIcc 0 1 zero_le_one (Real.smoothTransition 1), smoothPoint x s)
    rw [Real.smoothTransition.one, projIcc_right]
    rfl

end StartChange

end TangleGeneral.Higher

end
