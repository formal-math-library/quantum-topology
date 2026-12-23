import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Frames
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Smooth

/-!
# The parameters of the cells over the rows: turns of planes onto the rows

A member whose last horizontal times read coordinates up to an axis stands over a plane onto
these rows, and its framing at a critical point sees only the path of planes.  So the parameters
of such cells are the cap turns whose starting plane maps onto the rows, an open condition, which
does not depend on the frames over the turn.  Aligned frames exist over each such plane, but are
not parameters: their paths wind inside the planes.

## Main definitions

* `TangleGeneral.Higher.readRows p`: the rows up to the axis.
* `TangleGeneral.Higher.IsOntoRows p`: frames onto them.
* `TangleGeneral.Higher.RowFrames`, `TangleGeneral.Higher.RowTurns`: paths from planes onto rows.
* `TangleGeneral.Higher.rowFrameSet`: the parameters, with smooth starting frames.

## Main results

* `TangleGeneral.Higher.isOpen_setOf_isOntoRows`: openness.
* `TangleGeneral.Higher.planeEquivOn`, `rowPlaneEquiv`: taking planes is a homotopy equivalence.
* `TangleGeneral.Higher.isWeakEquivalence_rowFrameSet_read`: the parameters model the turns.
-/

open CategoryTheory HigherCat
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The coordinate has a row: it is at most the axis and its horizontal time exists. -/
def HasRow (p a : Fin (n + 1)) : Prop :=
  a ≤ p ∧ (p : ℕ) + 1 ≤ n + a

/-- **The rows up to an axis**: the last horizontal times, from the last backwards, as the
coordinates from the axis backwards. -/
def readRows (p : Fin (n + 1)) : (Fin (k + n) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  haveI : DecidablePred (HasRow p) := Classical.decPred _
  ContinuousLinearMap.pi fun a ↦
    if h : HasRow p a then
      ContinuousLinearMap.proj ⟨k + n + a - (p + 1), by have := h.2; have := h.1; omega⟩
    else 0

/-- The row of a coordinate. -/
theorem readRows_apply {p a : Fin (n + 1)} (h : HasRow p a) (x : Fin (k + n) → ℝ) (r : Fin (k + n))
    (hr : (r : ℕ) + p + 1 = k + n + a) : readRows p x a = x r := by
  simp only [readRows, ContinuousLinearMap.coe_pi', dif_pos h, ContinuousLinearMap.proj_apply]
  exact congrArg x (Fin.ext (by simp only; omega))

/-- Coordinates without a row read zero. -/
theorem readRows_of_not_hasRow {p a : Fin (n + 1)} (h : ¬ HasRow p a) (x : Fin (k + n) → ℝ) :
    readRows p x a = 0 := by
  simp [readRows, h]

/-- A frame is onto the rows. -/
def IsOntoRows (p : Fin (n + 1)) (L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) : Prop :=
  ∀ w : Fin (n + 1) → ℝ, ∃ τ, ∀ a, HasRow p a → readRows p (L τ) a = w a

/-- Changes of basis keep being onto. -/
theorem isOntoRows_comp_iff {p : Fin (n + 1)} {L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {C : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} (hC : Function.Injective C) :
    IsOntoRows p (L.comp C) ↔ IsOntoRows p L := by
  refine forall_congr' fun w ↦ ⟨fun ⟨τ, h⟩ ↦ ⟨C τ, h⟩, fun ⟨τ, h⟩ ↦ ?_⟩
  obtain ⟨v, rfl⟩ :=
    (LinearMap.injective_iff_surjective (f := C.toLinearMap)).1 hC τ
  exact ⟨v, h⟩

/-- The coordinates without a row. -/
def offRows (p : Fin (n + 1)) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  haveI : DecidablePred (HasRow p) := Classical.decPred _
  ContinuousLinearMap.pi fun a ↦ if HasRow p a then 0 else ContinuousLinearMap.proj a

/-- It vanishes at a row. -/
theorem offRows_of_hasRow {p a : Fin (n + 1)} (h : HasRow p a) (x : Fin (n + 1) → ℝ) :
    offRows p x a = 0 := by
  simp [offRows, h]

/-- It reads the other coordinates. -/
theorem offRows_of_not_hasRow {p a : Fin (n + 1)} (h : ¬ HasRow p a) (x : Fin (n + 1) → ℝ) :
    offRows p x a = x a := by
  simp [offRows, h]

/-- A frame is onto the rows exactly when some change of basis completes the rows to an
invertible map. -/
theorem isOntoRows_iff {p : Fin (n + 1)} {L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} :
    IsOntoRows p L ↔ ∃ A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ),
      IsUnit (((readRows p).comp L).comp A + offRows p) := by
  refine ⟨fun h ↦ ?_, fun ⟨A, hA⟩ w ↦ ?_⟩
  · classical
    choose τ hτ using fun b : Fin (n + 1) ↦ h (Pi.single b 1)
    let A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
      ∑ b, (ContinuousLinearMap.proj b).smulRight (if HasRow p b then τ b else 0)
    have key : ((readRows p).comp L).comp A + offRows p = 1 := by
      refine ContinuousLinearMap.ext fun x ↦ funext fun a ↦ ?_
      simp only [add_apply, ContinuousLinearMap.comp_apply, Pi.add_apply,
        one_apply_eq_self]
      by_cases ha : HasRow p a
      · rw [offRows_of_hasRow ha, add_zero]
        simp only [A, FunLike.coe_sum, ContinuousLinearMap.smulRight_apply,
          Finset.sum_apply, ContinuousLinearMap.proj_apply, map_sum, map_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single a (fun b _ hb ↦ ?_) (by simp)]
        · simp [ha, hτ a a ha]
        · by_cases hrow : HasRow p b
          · simp [hrow, hτ b a ha, hb.symm]
          · simp [hrow]
      · rw [readRows_of_not_hasRow ha, offRows_of_not_hasRow ha, zero_add]
    exact ⟨A, key ▸ isUnit_one⟩
  · obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hA).2 w
    refine ⟨A x, fun a ha ↦ ?_⟩
    have h := congrFun hx a
    simpa [offRows_of_hasRow ha] using h

/-- **Being onto the rows is open.** -/
theorem isOpen_setOf_isOntoRows (p : Fin (n + 1)) :
    IsOpen {L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) | IsOntoRows p L} := by
  simp only [isOntoRows_iff, Set.ofPred_exists]
  refine isOpen_iUnion fun A ↦ ?_
  have hc : Continuous fun L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) ↦
      ((readRows p).comp L).comp A + offRows p :=
    ((continuous_const.clm_comp continuous_id).clm_comp continuous_const).add continuous_const
  exact hc.isOpen_preimage _ Units.isOpen

variable (k n) in
/-- **The paths of frames from planes onto the rows.** -/
abbrev RowFrames (p : Fin (n + 1)) : Type :=
  {f : CapFrames k n // IsOntoRows p (startDir f)}

variable (k n) in
/-- **The turns from planes onto the rows.** -/
abbrev RowTurns (p : Fin (n + 1)) : Type :=
  {γ : CapTurn k n // IsOntoRows p (startDir (CapTurn.frames γ))}

/-- A path of frames starts with its lift after a change of basis. -/
theorem CapFrames.startDir_eq_lift_comp (f : CapFrames k n) :
    startDir f = (startDir f.lift).comp (f.change 0) :=
  ContinuousLinearMap.ext fun v ↦ congrArg (horizontal k n) (f.lift_change 0 v).symm

/-- A set of frames which changes of basis keep depends on the turn alone. -/
theorem CapFrames.startDir_lift_mem_iff {V : Set ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))}
    (hV : ∀ L (C : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)), Function.Injective C →
      (L.comp C ∈ V ↔ L ∈ V)) (f : CapFrames k n) :
    startDir f.lift ∈ V ↔ startDir f ∈ V := by
  rw [f.startDir_eq_lift_comp, hV _ _ (f.injective_change 0)]

/-- The start while waiting is the lift after a change of basis. -/
theorem CapFrames.startDir_waiting (u : I) (f : CapFrames k n) :
    startDir (CapFrames.waiting (u, f)) = (startDir f.lift).comp (f.change (max 0 u)) :=
  ContinuousLinearMap.ext fun v ↦ congrArg (horizontal k n)
    (DFunLike.congr_fun (CapFrames.waiting_apply u f 0) v)

variable {V : Set ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))}

/-- A homotopy of paths of frames from the identity which keeps those starting in a set deforms
its end on these to the identity. -/
theorem homotopic_id_on_of_homotopy (g : C(I × CapFrames k n, CapFrames k n))
    (φ : C({f : CapFrames k n // startDir f ∈ V}, {f : CapFrames k n // startDir f ∈ V}))
    (hg : ∀ (u : I) (f : CapFrames k n), startDir f ∈ V → startDir (g (u, f)) ∈ V)
    (h₀ : ∀ f, g (0, f) = f) (h₁ : ∀ f, g (1, f.1) = (φ f).1) :
    φ.Homotopic (ContinuousMap.id _) :=
  ⟨ContinuousMap.Homotopy.symm
    { toContinuousMap := ⟨fun q ↦ ⟨g (q.1, q.2.1), hg q.1 q.2.1 q.2.2⟩,
        (g.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
      map_zero_left := fun f ↦ Subtype.ext (h₀ f.1)
      map_one_left := fun f ↦ Subtype.ext (h₁ f) }⟩

/-- **Taking planes of paths of frames from a set which changes of basis keep is a homotopy
equivalence.** -/
def planeEquivOn
    (hV : ∀ L (C : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)), Function.Injective C →
      (L.comp C ∈ V ↔ L ∈ V)) :
    ContinuousMap.HomotopyEquiv {f : CapFrames k n // startDir f ∈ V}
      {γ : CapTurn k n // startDir (CapTurn.frames γ) ∈ V} where
  toFun := ⟨fun f ↦ ⟨CapFrames.plane f.1, (f.1.startDir_lift_mem_iff hV).2 f.2⟩,
    (CapFrames.plane.continuous.comp continuous_subtype_val).subtype_mk _⟩
  invFun := ⟨fun γ ↦ ⟨CapTurn.frames γ.1, γ.2⟩,
    (CapTurn.frames.continuous.comp continuous_subtype_val).subtype_mk _⟩
  left_inv := homotopic_id_on_of_homotopy CapFrames.waiting _
    (fun u f hf ↦ by
      rw [CapFrames.startDir_waiting, hV _ _ (f.injective_change _), f.startDir_lift_mem_iff hV]
      exact hf)
    CapFrames.waiting_zero fun f ↦ CapFrames.waiting_one f.1
  right_inv := by
    refine ⟨(ContinuousMap.Homotopy.refl _).cast ?_ rfl⟩
    exact ContinuousMap.ext fun γ ↦ Subtype.ext (CapTurn.plane_frames γ.1).symm

/-- **Taking planes of paths from planes onto the rows is a homotopy equivalence.** -/
def rowPlaneEquiv (p : Fin (n + 1)) :
    ContinuousMap.HomotopyEquiv (RowFrames k n p) (RowTurns k n p) :=
  planeEquivOn (V := {L | IsOntoRows p L}) fun _ _ hC ↦ isOntoRows_comp_iff hC

variable (k n) in
/-- **The parameters over the rows**: families of paths of frames from planes onto the rows with
smooth starting frames. -/
abbrev rowFrameSet (p : Fin (n + 1)) :
    SSet.Subcomplex (ContinuousMap.yonedaPresheaf extSimplexTop (RowFrames k n p) : SSet.{0}) :=
  Generation.smoothPart (startDirOn (k := k) {L | IsOntoRows p L})

/-- The parameters over the rows form a Kan complex. -/
instance kanComplex_rowFrameSet (p : Fin (n + 1)) :
    SSet.KanComplex (rowFrameSet k n p : SSet.{0}) :=
  (hasSmoothing_startDirOn (isOpen_setOf_isOntoRows p)).kanComplex_smoothPart

/-- **The parameters over the rows model the turns from planes onto the rows.** -/
theorem isWeakEquivalence_rowFrameSet_read (p : Fin (n + 1)) :
    Canon.IsWeakEquivalence
      ((rowFrameSet k n p).ι ≫ extSing.map (rowPlaneEquiv (k := k) p).toFun) :=
  (hasSmoothing_startDirOn (isOpen_setOf_isOntoRows p)).isWeakEquivalence_smoothPart_ι.comp
    ((Bridge.isWeakEquivalence_iff _).2 (CobordismLow.isWeakEquivalence_extSing_map _))

end TangleGeneral.Higher
