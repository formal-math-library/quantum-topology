import Canon.TangleGeneral.Higher.Proofs.Cap.Turns
import Canon.TangleGeneral.Higher.Proofs.Members.Bowl

/-!
# The horizontal points of the members

In the tangle of a family of sheets a point is horizontal exactly when the differential of the
last coordinate vanishes there, so in that of a member exactly when the slope does, and there the
turn of planes is that of the frames of the member.  The horizontal points of a bowl are the
origins, so it reads back the turn with which it was built.

## Main definitions

* `TangleGeneral.Higher.Member.turnFrames`: the frames of a member as paths.
* `TangleGeneral.Higher.Member.bowlOrigin`: the origins of a bowl as horizontal points.

## Main results

* `TangleGeneral.Higher.Sheet.horizontal_iff`, `Member.horizontal_iff`: the horizontal points.
* `TangleGeneral.Higher.Member.capTurnAt_sheet`: their turns.
* `TangleGeneral.Higher.Member.eq_bowlOrigin`: the origins are all horizontal points of a bowl.
* `TangleGeneral.Higher.Member.readCapTurn_bowlTangle`: the reading of a bowl.
-/

open Set Function HigherBord HigherTangle
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {kk : Fin (k + (n + 1)) → ℕ} {I' : ∀ i, IntSimplex (kk i) l}

/-- **A point of sheets is horizontal exactly when the last differential vanishes there.** -/
theorem Sheet.horizontal_iff (C : Sheet k (n + 1) l) (hI : C.IsPlaced I')
    (p : MemberPoint (C.tangle hI)) :
    (∀ v ∈ tangentSpace (fibre (C.tangle hI).M p.1.2) p.1.1,
        v (Sum.inr (Fin.last (k + n))) = 0) ↔
      ∀ v, fderiv ℝ C.path (C.coord (fun i ↦ p.1.1 (Sum.inr i), p.1.2.1), p.1.2.1) (v, 0)
        (Fin.last (k + n)) = 0 := by
  rw [show tangentSpace (fibre (C.tangle hI).M p.1.2) p.1.1 = _ from
    (C.fibre_isLocalEquation p.2).2]
  refine ⟨fun h v ↦ ?_, ?_⟩
  · rw [← C.frame_zero]
    exact h _ ⟨v, rfl⟩
  · rintro h _ ⟨v, rfl⟩
    exact (congrFun (C.frame_zero _ p.1.2 v) (Fin.last (k + n))).trans (h v)

namespace Member

variable (M : Member k n l)

/-- The frames of a member as paths. -/
def turnFrames : C(ExtSimplex l, CapFrames k n) :=
  let T : C(ExtSimplex l, C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))) :=
    (⟨M.turn, M.continuous_turn⟩ : C(ExtSimplex l × I, _)).curry
  ⟨fun s ↦ ⟨T s, fun t ↦ M.injective_turn (s, t),
    fun v ↦ by
      show M.turn (s, 0) v _ = 0
      simp [M.turn_zero, horizontalIncl],
    M.turn_one s⟩, T.continuous.subtype_mk _⟩

/-- **A point of a member is horizontal exactly when the slope vanishes there.** -/
theorem horizontal_iff (hI : M.sheet.IsPlaced I') (p : MemberPoint (M.sheet.tangle hI)) :
    (∀ v ∈ tangentSpace (fibre (M.sheet.tangle hI).M p.1.2) p.1.1,
        v (Sum.inr (Fin.last (k + n))) = 0) ↔
      M.slope (M.sheet.coord (fun i ↦ p.1.1 (Sum.inr i), p.1.2.1), p.1.2.1) = 0 := by
  rw [Sheet.horizontal_iff]
  have h : ∀ q v, fderiv ℝ M.point q (v, 0) (Fin.last (k + n)) = M.slope q v := fun q v ↦ by
    refine (congrFun (DFunLike.congr_fun (M.fderiv_point_inl q) v) _).trans ?_
    simp [horizontalIncl, lastUnit]
  exact ⟨fun e ↦ ContinuousLinearMap.ext fun v ↦ (h _ v).symm.trans (e v),
    fun e v ↦ (h _ v).trans (DFunLike.congr_fun e v)⟩

/-- **At a horizontal point the turn of planes is that of the frames.** -/
theorem capTurnAt_sheet (hI : M.sheet.IsPlaced I') (p : HorizontalPoint (M.sheet.tangle hI)) :
    capTurnAt (M.sheet.tangle hI) p = CapFrames.plane (M.turnFrames p.1.1.2) :=
  Subtype.ext (ContinuousMap.ext fun t ↦ normalPlaneOf_congr (hL := M.sheet.frame_injective _)
    (hL' := M.injective_turn _)
    (M.frame_sheet_of_slope_eq_zero ((M.horizontal_iff hI p.1).1 p.2) t))

variable {dir : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  (hdir : ContDiff ℝ ∞ dir)
  (turn : C(ExtSimplex l × I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)))
  (hinj : ∀ q, Injective (turn q))
  (h0 : ∀ s : ExtSimplex l, turn (s, 0) = (horizontalIncl k n).comp (dir s.1))
  (h1 : ∀ s : ExtSimplex l, turn (s, 1) = lastFrame k n) (hkk : ∀ i, kk i ≤ 1)

/-- The coordinates of the origin. -/
theorem boxFamily_zero (s : ExtSimplex l) :
    ((0 : Fin (k + (n + 1)) → ℝ), s) ∈ (boxFamily fun i ↦ standardIntervals (kk i) l) ↔
      ∀ i, kk i ≠ 0 := by
  refine forall_congr' fun i ↦ ?_
  rcases Nat.eq_zero_or_pos (kk i) with h | h
  · simp [standardIntervals, h]
  · have : (1 : ℝ) ≤ (kk i : ℝ) := Nat.one_le_cast.2 h
    simp [standardIntervals, h.ne']
    linarith

variable (hkk' : ∀ i, kk i ≠ 0)

/-- The origins of a bowl, as horizontal points of its tangle. -/
def bowlOrigin : C(ExtSimplex l, HorizontalPoint (bowlTangle hdir turn hinj h0 h1 hkk)) :=
  ⟨fun s ↦ ⟨⟨(0, s),
      (bowl hdir turn hinj h0 h1).sheet.mem_carrier_iff.2
        ⟨(boxFamily_zero (k := k) (n := n) (kk := kk) s).2 hkk', 0,
          (point_bowl_zero hdir turn hinj h0 h1 s.1).symm⟩⟩,
    (horizontal_iff _ _ _).2 ((slope_bowl_eq_zero_iff hdir turn hinj h0 h1 _ _).2 (by
      show (bowl hdir turn hinj h0 h1).along _ (horizontal k n _) = 0
      exact (congrArg _ (map_zero (horizontal k n))).trans (map_zero _)))⟩,
    ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _⟩

/-- **The origins are all the horizontal points of a bowl.** -/
theorem eq_bowlOrigin (p : HorizontalPoint (bowlTangle hdir turn hinj h0 h1 hkk)) :
    p = bowlOrigin hdir turn hinj h0 h1 hkk hkk' p.1.1.2 := by
  obtain ⟨⟨⟨v, s⟩, hv⟩, hh⟩ := p
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
  have he := (slope_bowl_eq_zero_iff hdir turn hinj h0 h1 _ _).1
    ((horizontal_iff _ _ ⟨(v, s), hv⟩).1 hh)
  show v = 0
  rw [← euclidVectorL_eq v]
  refine (congrArg _ (?_ : (fun i ↦ v (Sum.inr i)) = 0)).trans (map_zero _)
  refine (hv.2).trans ?_
  exact (congrArg (fun τ ↦ (bowl hdir turn hinj h0 h1).point (τ, s.1)) he).trans
    (point_bowl_zero hdir turn hinj h0 h1 s.1)

/-- **A bowl reads back the turn with which it was built.** -/
theorem readCapTurn_bowlTangle :
    readCapTurn (bowlTangle hdir turn hinj h0 h1 hkk)
        (bowlOrigin hdir turn hinj h0 h1 hkk hkk') =
      CapFrames.plane.comp (bowl hdir turn hinj h0 h1).turnFrames :=
  ContinuousMap.ext fun s ↦
    (bowl hdir turn hinj h0 h1).capTurnAt_sheet (isPlaced_bowl hdir turn hinj h0 h1 hkk)
      (bowlOrigin hdir turn hinj h0 h1 hkk hkk' s)

end Member

end TangleGeneral.Higher
