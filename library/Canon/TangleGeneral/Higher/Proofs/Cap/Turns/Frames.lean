import Canon.CobordismLow.Structured.Proofs.Assembly.ExtSing
import Canon.Lemmas.Analysis.InnerProductSpace.FramePath
import Canon.Lemmas.Tangle.Higher.Limit.ComplPlane
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns
import Canon.TangleGeneral.Higher.Proofs.Members.Frame

/-!
# Paths of frames model cap turns

The frames along a path of planes whose transport reads the last coordinates lift a cap turn to a
path of frames with these planes. A second path of frames with the same planes is the lift followed
by changes of basis, which are the identity at the end, so it deforms to the lift by waiting at
them. Hence taking planes is a homotopy equivalence, and a weak equivalence on families.

## Main definitions

* `TangleGeneral.Higher.CapTurn.frames`: the frames along a cap turn.
* `TangleGeneral.Higher.CapFrames.planeEquiv`: the homotopy equivalence.

## Main results

* `TangleGeneral.Higher.CapTurn.plane_frames`: the planes of the frames are those of the turn.
* `TangleGeneral.Higher.isWeakEquivalence_map_plane`: the weak equivalence on simplices.
-/

open Module HigherTangle HigherBord HigherCat ProjectionPath
open TangleGeneral.Continuous (Plane PlanePath)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The reading of the last coordinates, with Euclidean values. -/
def timesRead (k n : ℕ) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap.comp (timesPart k (n + 1))

/-- The box coordinates of a Euclidean vector. -/
def boxCoords (d : ℕ) : EuclideanSpace ℝ (Fin 0 ⊕ Fin d) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Sum.inr i)

/-- The vector of the coordinates is the vector. -/
theorem euclidVectorL_boxCoords {d : ℕ} (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) :
    euclidVectorL d (boxCoords d v) = v :=
  euclidVectorL_eq v

/-- The complements of the planes of a cap turn. -/
def CapTurn.complements (γ : CapTurn k n) (t : I) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) :=
  1 - (γ.1 t).1

/-- The complements are orthogonal projections. -/
theorem CapTurn.isStarProjection_complements (γ : CapTurn k n) (t : I) :
    IsStarProjection (γ.complements t) :=
  (γ.1 t).2.1.one_sub

/-- The complements move continuously. -/
theorem CapTurn.continuous_complements :
    Continuous fun p : CapTurn k n × I => p.1.complements p.2 :=
  continuous_const.sub (continuous_subtype_val.comp
    ((continuous_subtype_val.comp continuous_fst).eval continuous_snd))

/-- They have dimension `n + 1`. -/
theorem CapTurn.finrank_complements (γ : CapTurn k n) (t : I) :
    finrank ℝ (γ.complements t).range = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
  obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.1 (γ.1 t).2.1
  have hr : finrank ℝ K = 0 + k := by
    rw [← (γ.1 t).2.2, hPK, Submodule.range_starProjection]
  rw [complements, hPK, ← Submodule.starProjection_orthogonal', Submodule.range_starProjection,
    finrank_euclideanSpace_fin]
  have := K.finrank_add_finrank_orthogonal
  simp only [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- At the end a vector of a complement is given by its last coordinates. -/
theorem CapTurn.eq_zero_of_timesRead (γ : CapTurn k n)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) (hv : γ.complements 1 v = v)
    (h : timesRead k n v = 0) : v = 0 := by
  refine eq_zero_of_timesPart ?_
    ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.injective (h.trans (map_zero _).symm))
  rw [← γ.2.2]
  simpa [CapTurn.complements] using hv

/-- The frames along a cap turn, with Euclidean source and target. -/
def CapTurn.frameAt (γ : CapTurn k n) (t : I) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) :=
  frameAlong γ.complements (timesRead k n) t

/-- The complements of one turn move continuously. -/
theorem CapTurn.continuous_complements_apply (γ : CapTurn k n) : Continuous γ.complements :=
  CapTurn.continuous_complements.comp (continuous_const.prodMk continuous_id)

/-- The frames lie in the complements. -/
theorem CapTurn.apply_frameAt (γ : CapTurn k n) (t : I) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    (γ.1 t).1 (γ.frameAt t w) = 0 := by
  have h := apply_frameAlong γ.continuous_complements_apply γ.isStarProjection_complements
    (L := timesRead k n) t w
  simpa [CapTurn.complements] using! h

/-- They are frames. -/
theorem CapTurn.injective_frameAt (γ : CapTurn k n) (t : I) : Function.Injective (γ.frameAt t) :=
  injective_frameAlong γ.continuous_complements_apply γ.isStarProjection_complements
    (γ.finrank_complements 0) γ.eq_zero_of_timesRead t

/-- The projection onto the frames is the complement. -/
theorem CapTurn.proj_frameAt (γ : CapTurn k n) (t : I) :
    RangeProjection.proj (γ.frameAt t) = γ.complements t :=
  proj_frameAlong γ.continuous_complements_apply γ.isStarProjection_complements
    (γ.finrank_complements 0) γ.eq_zero_of_timesRead γ.finrank_complements t

/-- A vector orthogonal to the base plane is the last frame of its last coordinates. -/
theorem boxCoords_eq_lastFrame {u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))}
    {v : Fin (n + 1) → ℝ} (h₀ : u ∈ (basePlane 0 k (n + 1))ᗮ)
    (h₁ : timesPart k (n + 1) u = v) : boxCoords _ u = lastFrame k n v := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    show u (Sum.inr _) = _
    rw [mem_orthogonal_basePlane.1 h₀ i]
    simp [lastFrame]
  | right j =>
    show u (Sum.inr _) = _
    refine (congrFun h₁ j).trans ?_
    simp [lastFrame]

/-- At the end the frames read the last coordinates. -/
theorem CapTurn.timesRead_frameAt_one (γ : CapTurn k n) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    timesRead k n (γ.frameAt 1 w) = w :=
  DFunLike.congr_fun (comp_frameAlong_one γ.continuous_complements_apply
    γ.isStarProjection_complements (γ.finrank_complements 0) γ.eq_zero_of_timesRead) w

/-- Their planes are the complements. -/
theorem CapTurn.toSubmodule_eq (γ : CapTurn k n) (t : I) :
    (γ.1 t).toSubmodule = (γ.frameAt t).rangeᗮ := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) =
      0 + k + finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    simp
  rw [← toSubmodule_complPlane (γ.frameAt t) (γ.injective_frameAt t) hd]
  refine congrArg RealGrassmannian.toSubmodule (Subtype.ext ?_)
  rw [complPlane_val]
  exact (sub_sub_cancel 1 _).symm.trans
    (congrArg (1 - ·) (γ.proj_frameAt t).symm)

/-- The frames along a turn, in box coordinates, move continuously. -/
theorem CapTurn.continuous_boxFrames :
    Continuous fun p : CapTurn k n × I => (boxCoords _).comp ((p.1.frameAt p.2).comp
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap) :=
  continuous_const.clm_comp ((continuous_frameAlong (Γ := fun γ : CapTurn k n => γ.complements)
    CapTurn.continuous_complements CapTurn.isStarProjection_complements
    (fun γ => γ.finrank_complements 0) CapTurn.eq_zero_of_timesRead).clm_comp continuous_const)

/-- The frames along the turns in box coordinates, as paths. -/
def CapTurn.framePaths :
    C(CapTurn k n, C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))) :=
  (⟨_, CapTurn.continuous_boxFrames⟩ :
    C(CapTurn k n × I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))).curry

/-- Their values. -/
theorem CapTurn.framePaths_apply (γ : CapTurn k n) (t : I) :
    CapTurn.framePaths γ t = (boxCoords _).comp ((γ.frameAt t).comp
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap) :=
  ContinuousMap.curry_apply _ γ t

/-- They are paths of frames of a cap. -/
theorem CapTurn.framePaths_spec (γ : CapTurn k n) :
    (∀ t, Function.Injective (CapTurn.framePaths γ t)) ∧
      (∀ v, CapTurn.framePaths γ 0 v (Fin.last (k + n)) = 0) ∧
        CapTurn.framePaths γ 1 = lastFrame k n := by
  simp only [CapTurn.framePaths_apply]
  exact ⟨fun t a b h => (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.injective
      (γ.injective_frameAt t (((euclidVectorL_boxCoords _).symm.trans
        (congrArg (euclidVectorL _) h)).trans (euclidVectorL_boxCoords _))),
    fun v => by
      have h : γ.frameAt 0 ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm v) ∈
          ((γ.1 0).toSubmodule)ᗮ := by
        rw [γ.toSubmodule_eq 0, Submodule.orthogonal_orthogonal]
        exact ⟨_, rfl⟩
      have h' := (Submodule.mem_orthogonal _ _).1 h _ γ.2.1
      rw [real_inner_comm, inner_verticalVector] at h'
      exact h',
    ContinuousLinearMap.ext fun v => by
      let u := γ.frameAt 1 ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm v)
      have h₀ : u ∈ (basePlane 0 k (n + 1))ᗮ :=
        (Submodule.starProjection_apply_eq_zero_iff _).1 (by
          have h := γ.apply_frameAt 1 ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm v)
          rwa [γ.2.2] at h)
      have h₁ : timesPart k (n + 1) u = v :=
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.injective
          (γ.timesRead_frameAt_one ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm v))
      exact boxCoords_eq_lastFrame h₀ h₁⟩

/-- **The frames along a cap turn.** -/
def CapTurn.frames : C(CapTurn k n, CapFrames k n) :=
  ⟨fun γ => ⟨CapTurn.framePaths γ, CapTurn.framePaths_spec γ⟩,
    CapTurn.framePaths.continuous.subtype_mk _⟩

/-- **The planes of the frames along a turn are those of the turn.** -/
theorem CapTurn.plane_frames (γ : CapTurn k n) : CapFrames.plane (CapTurn.frames γ) = γ := by
  refine Subtype.ext (ContinuousMap.ext fun t => ?_)
  rw [CapFrames.plane_apply]
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (normalPlaneOf _).2.1
    (γ.1 t).2.1).2 ?_)
  refine (toSubmodule_normalPlaneOf _).trans (Eq.trans ?_ (γ.toSubmodule_eq t).symm)
  congr 1
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨(EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm v, (euclidVectorL_boxCoords _).symm⟩
  · rintro _ ⟨w, rfl⟩
    refine ⟨EuclideanSpace.equiv (Fin (n + 1)) ℝ w, ?_⟩
    refine (euclidVectorL_boxCoords _).trans ?_
    show γ.frameAt t ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm _) = γ.frameAt t w
    rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The lift of the turn of a path of frames. -/
def CapFrames.lift (f : CapFrames k n) : CapFrames k n :=
  CapTurn.frames (CapFrames.plane f)

/-- The changes of basis from the lift to a path of frames. -/
def CapFrames.change (f : CapFrames k n) (t : I) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (leftInverse (f.lift.1 t)).comp (f.1 t)

/-- A path of frames is its lift followed by the changes of basis. -/
theorem CapFrames.lift_change (f : CapFrames k n) (t : I) (v : Fin (n + 1) → ℝ) :
    f.lift.1 t (f.change t v) = f.1 t v := by
  have h := congrArg (fun γ : CapTurn k n => (γ.1 t).toSubmodule)
    (CapTurn.plane_frames (CapFrames.plane f))
  simp only [CapFrames.plane_apply, toSubmodule_normalPlaneOf] at h
  replace h := congrArg Submodule.orthogonal h
  rw [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h
  obtain ⟨w, hw⟩ : euclidVectorL _ (f.1 t v) ∈ LinearMap.range
      ((euclidVectorL _).comp (f.lift.1 t)).toLinearMap := by
    rw [CapFrames.lift, h]
    exact ⟨v, rfl⟩
  have e : f.lift.1 t w = f.1 t v := euclidVectorL_injective _ hw
  rw [CapFrames.change, ContinuousLinearMap.comp_apply, ← e, leftInverse_apply (f.lift.2.1 t)]

/-- The changes of basis are injective. -/
theorem CapFrames.injective_change (f : CapFrames k n) (t : I) :
    Function.Injective (f.change t) := fun a b h => f.2.1 t (by
  rw [← f.lift_change, h, f.lift_change])

/-- At the end the change of basis is the identity. -/
theorem CapFrames.change_one (f : CapFrames k n) (v : Fin (n + 1) → ℝ) : f.change 1 v = v := by
  have h := leftInverse_apply (f.lift.2.1 1) v
  rw [CapFrames.change, ContinuousLinearMap.comp_apply, f.2.2.2]
  rwa [f.lift.2.2.2] at h ⊢

/-- The lifts move continuously. -/
theorem CapFrames.continuous_lift :
    Continuous fun p : CapFrames k n × I => p.1.lift.1 p.2 :=
  (continuous_subtype_val.comp
    ((CapTurn.frames.continuous.comp CapFrames.plane.continuous).comp continuous_fst)).eval
      continuous_snd

/-- The changes of basis move continuously. -/
theorem CapFrames.continuous_change :
    Continuous fun p : CapFrames k n × I => p.1.change p.2 := by
  have hi : Continuous fun p : CapFrames k n × I => leftInverse (p.1.lift.1 p.2) :=
    continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (g := leftInverse)
      (f := fun p : CapFrames k n × I => p.1.lift.1 p.2)
      (continuousAt_leftInverse (p.1.lift.2.1 p.2)) CapFrames.continuous_lift.continuousAt
  exact hi.clm_comp ((continuous_subtype_val.comp continuous_fst).eval continuous_snd)

/-- The lift waiting until the time `u` at the change of basis. -/
def CapFrames.waitFrame (f : CapFrames k n) (u t : I) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (f.lift.1 t).comp (f.change (max t u))

/-- It moves continuously. -/
theorem CapFrames.continuous_waitFrame :
    Continuous fun p : (I × CapFrames k n) × I => p.1.2.waitFrame p.1.1 p.2 := by
  have h₁ : Continuous fun p : (I × CapFrames k n) × I => p.1.2.lift.1 p.2 :=
    Continuous.comp (g := fun q : CapFrames k n × I => q.1.lift.1 q.2)
      (f := fun p : (I × CapFrames k n) × I => (p.1.2, p.2)) CapFrames.continuous_lift
      (by fun_prop)
  have h₂ : Continuous fun p : (I × CapFrames k n) × I => p.1.2.change (max p.2 p.1.1) :=
    Continuous.comp (g := fun q : CapFrames k n × I => q.1.change q.2)
      (f := fun p : (I × CapFrames k n) × I => (p.1.2, max p.2 p.1.1)) CapFrames.continuous_change
      (by fun_prop)
  exact h₁.clm_comp h₂

/-- It is a path of frames of a cap. -/
theorem CapFrames.waitFrame_spec (f : CapFrames k n) (u : I) :
    (∀ t, Function.Injective (f.waitFrame u t)) ∧
      (∀ v, f.waitFrame u 0 v (Fin.last (k + n)) = 0) ∧ f.waitFrame u 1 = lastFrame k n := by
  refine ⟨fun t => (f.lift.2.1 t).comp (f.injective_change _), fun v => f.lift.2.2.1 _, ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  rw [CapFrames.waitFrame, ContinuousLinearMap.comp_apply, max_eq_left (show u ≤ 1 from u.2.2),
    f.change_one, f.lift.2.2.2]

/-- The waiting lifts, as paths. -/
def CapFrames.waitPath :
    C(I × CapFrames k n, C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))) :=
  (⟨fun p => p.1.2.waitFrame p.1.1 p.2, CapFrames.continuous_waitFrame⟩ :
    C((I × CapFrames k n) × I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))).curry

/-- Their values. -/
theorem CapFrames.waitPath_apply (p : I × CapFrames k n) (t : I) :
    CapFrames.waitPath p t = p.2.waitFrame p.1 t :=
  ContinuousMap.curry_apply _ p t

/-- They are paths of frames of caps. -/
theorem CapFrames.waitPath_spec (p : I × CapFrames k n) :
    (∀ t, Function.Injective (CapFrames.waitPath p t)) ∧
      (∀ v, CapFrames.waitPath p 0 v (Fin.last (k + n)) = 0) ∧
      CapFrames.waitPath p 1 = lastFrame k n := by
  simpa only [CapFrames.waitPath_apply] using p.2.waitFrame_spec p.1

/-- The homotopy from paths of frames to their lifts: waiting at the changes of basis. -/
def CapFrames.waiting : C(I × CapFrames k n, CapFrames k n) :=
  ⟨fun p => ⟨CapFrames.waitPath p, CapFrames.waitPath_spec p⟩,
    CapFrames.waitPath.continuous.subtype_mk _⟩

/-- The values of the homotopy. -/
theorem CapFrames.waiting_apply (u : I) (f : CapFrames k n) (t : I) :
    (CapFrames.waiting (u, f)).1 t = f.waitFrame u t :=
  CapFrames.waitPath_apply (u, f) t

/-- Waiting at the start changes nothing. -/
theorem CapFrames.waiting_zero (f : CapFrames k n) : CapFrames.waiting (0, f) = f :=
  Subtype.ext (ContinuousMap.ext fun t => ContinuousLinearMap.ext fun v => by
    refine (DFunLike.congr_fun (CapFrames.waiting_apply 0 f t) v).trans ?_
    rw [CapFrames.waitFrame, ContinuousLinearMap.comp_apply,
      max_eq_left (show (0 : I) ≤ t from t.2.1), f.lift_change])

/-- Waiting to the end leaves the lift. -/
theorem CapFrames.waiting_one (f : CapFrames k n) : CapFrames.waiting (1, f) = f.lift :=
  Subtype.ext (ContinuousMap.ext fun t => ContinuousLinearMap.ext fun v => by
    refine (DFunLike.congr_fun (CapFrames.waiting_apply 1 f t) v).trans ?_
    rw [CapFrames.waitFrame, ContinuousLinearMap.comp_apply,
      max_eq_right (show t ≤ 1 from t.2.2), f.change_one])

/-- A homotopy of paths of frames from the identity deforms its end to the identity. -/
theorem CapFrames.homotopic_id_of_homotopy (g : C(I × CapFrames k n, CapFrames k n))
    (φ : C(CapFrames k n, CapFrames k n)) (h₀ : ∀ f, g (0, f) = f) (h₁ : ∀ f, g (1, f) = φ f) :
    φ.Homotopic (ContinuousMap.id _) :=
  ⟨(ContinuousMap.Homotopy.mk g h₀ h₁).symm⟩

/-- **Taking planes is a homotopy equivalence from paths of frames to cap turns.** -/
def CapFrames.planeEquiv : ContinuousMap.HomotopyEquiv (CapFrames k n) (CapTurn k n) where
  toFun := CapFrames.plane
  invFun := CapTurn.frames
  left_inv := CapFrames.homotopic_id_of_homotopy CapFrames.waiting _ CapFrames.waiting_zero
    CapFrames.waiting_one
  right_inv := by
    rw [show (CapFrames.plane.comp CapTurn.frames) = ContinuousMap.id (CapTurn k n) from
      ContinuousMap.ext CapTurn.plane_frames]

/-- **Families of paths of frames model families of cap turns.** -/
theorem isWeakEquivalence_map_plane :
    Canon.IsWeakEquivalence (extSing.map (CapFrames.plane (k := k) (n := n))) :=
  (Bridge.isWeakEquivalence_iff _).2
    (CobordismLow.isWeakEquivalence_extSing_map (CapFrames.planeEquiv (k := k) (n := n)))

end TangleGeneral.Higher
