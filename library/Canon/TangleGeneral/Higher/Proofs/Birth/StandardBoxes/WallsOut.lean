import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.Margins
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallIntervals

/-!
# Walls out of the intervals of a straight member

The intervals of a member between walls avoid its point over the axis and surround it.  With a
number far enough for a path from the member, and beyond these intervals, they move out to walls at
the square of the number where nothing is read, at the number in the rows and at a given distance
along the axis.  On the whole way the member is between walls, and at the end so is every member of
the path.

## Main definitions

* `TangleGeneral.Higher.IsSurrounded`: intervals avoid points and surround them.
* `TangleGeneral.Higher.outPlaces`: the walls.
* `TangleGeneral.Higher.CoversBox`: windows and numbers beyond the intervals.

## Main results

* `TangleGeneral.Higher.IsFar.isWalled_outPlaces`: **the members of the path at the end.**
* `TangleGeneral.Higher.IsFar.exists_isWalled_out`: **the first member on the way.**
-/

open Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {kk : Fin (k + (n + 1)) → ℕ} {T : Type} [TopologicalSpace T]

/-- The intervals before the last avoid points and surround them. -/
structure IsSurrounded (c : Fin (k + (n + 1)) → ExtSimplex l → ℝ)
    (J : ∀ i, IntSimplex (kk i) l) : Prop where
  /-- The points are continuous. -/
  continuous : ∀ i, Continuous (c i)
  /-- The intervals avoid them. -/
  avoids : ∀ i, i ≠ Fin.last (k + n) → Avoids (c i) (J i)
  /-- They surround them. -/
  mem : ∀ i, i ≠ Fin.last (k + n) → ∀ s, c i s ∈ Ioo ((J i).a 0 s) ((J i).b (Fin.last _) s)

/-- The distance of the walls in a direction. -/
def outRadius (p : Fin (n + 1)) (N M : ExtSimplex l → ℝ) (i : Fin (k + (n + 1)))
    (s : ExtSimplex l) : ℝ :=
  if outPiece k n p i = 0 then N s * N s else if outPiece k n p i = 1 then N s else M s

variable (p : Fin (n + 1)) (c : Fin (k + (n + 1)) → ExtSimplex l → ℝ)
  (J : ∀ i, IntSimplex (kk i) l) {N M : ExtSimplex l → ℝ}

/-- **The walls** at the sides of the intervals. -/
def outPlaces (hN : ExtSimplex.IsSmooth N) (hM : ExtSimplex.IsSmooth M) (hN₀ : ∀ s, 0 ≤ N s)
    (hM₀ : ∀ s, 0 ≤ M s) : WallPlaces kk l where
  side i := sideOf (c i) (J i)
  monotone i := monotone_sideOf (c i) (J i)
  radius := outRadius p N M
  isSmooth i := by
    unfold outRadius
    split_ifs
    exacts [hN.mul hN, hN, hM]
  nonneg i s := by
    unfold outRadius
    split_ifs
    exacts [mul_self_nonneg _, hN₀ s, hM₀ s]

variable {p c J} (hN : ExtSimplex.IsSmooth N) (hM : ExtSimplex.IsSmooth M) (hN₀ : ∀ s, 0 ≤ N s)
  (hM₀ : ∀ s, 0 ≤ M s)

/-- **They commute with maps of vertices.** -/
theorem outPlaces_spatial (h : IsSurrounded c J) (f : Fin (m + 1) → Fin (l + 1))
    {i : Fin (k + (n + 1))} (hi : i ≠ Fin.last (k + n)) :
    (outPlaces p (fun i s ↦ c i (ExtSimplex.map f s)) (fun i ↦ (J i).spatial f) (hN.comp_map f)
        (hM.comp_map f) (fun _ ↦ hN₀ _) (fun _ ↦ hM₀ _)).side i =
      ((outPlaces p c J hN hM hN₀ hM₀).spatial f).side i :=
  sideOf_spatial (h.avoids i hi) (h.continuous i) f

/-- **Windows and numbers beyond the intervals**: the window holds the walls of the axis and the
intervals of the last time, and the walls are beyond the others. -/
structure CoversBox (p : Fin (n + 1)) (J : ∀ i, IntSimplex (kk i) l) (W : AxisWindow (ExtSimplex l))
    (N M : ExtSimplex l → ℝ) : Prop where
  /-- The window of the axis. -/
  left : ∀ s, W.left s ≤ -(M s + 1)
  /-- Its other end. -/
  right : ∀ s, M s + 1 ≤ W.right s
  /-- The window of the last time. -/
  low : ∀ s, W.low s ≤ (J (Fin.last (k + n))).a 0 s
  /-- Its other end. -/
  high : ∀ s, (J (Fin.last (k + n))).b (Fin.last _) s ≤ W.high s
  /-- The walls are beyond the lower ends. -/
  below : ∀ i, i ≠ Fin.last (k + n) → ∀ s, -outRadius p N M i s ≤ (J i).a 0 s
  /-- And beyond the upper ones. -/
  above : ∀ i, i ≠ Fin.last (k + n) → ∀ s, (J i).b (Fin.last _) s ≤ outRadius p N M i s

variable {W : AxisWindow (ExtSimplex l)}

/-- The ends of the walls. -/
theorem outIntervals_one_apply {i : Fin (k + (n + 1))} (hi : i ≠ Fin.last (k + n))
    (j : Fin (kk i + 1)) (s : ExtSimplex l) :
    (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) i).a j s =
        (if sideOf (c i) (J i) j then outRadius p N M i s else -(outRadius p N M i s + 1)) ∧
      (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) i).b j s =
        (if sideOf (c i) (J i) j then outRadius p N M i s + 1 else -outRadius p N M i s) := by
  rw [outIntervals_one p _ J hi]
  exact ⟨rfl, rfl⟩

/-- **The walls are outward of the intervals.** -/
theorem CoversBox.isOutward (hC : CoversBox p J W N M) (h : IsSurrounded c J) (s : ExtSimplex l) :
    IsOutward (outPlaces p c J hN hM hN₀ hM₀).side (fun i j ↦ (J i).a j s)
      (fun i j ↦ (J i).b j s)
      (fun i j ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) i).a j s)
      fun i j ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) i).b j s := by
  refine ⟨fun i j hj ↦ ?_, fun i j hj ↦ ?_, fun i ↦ ?_, fun j ↦ by simp [outIntervals],
    fun j ↦ by simp [outIntervals]⟩
  all_goals
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
    · simp [outIntervals]
  · change sideOf (c i) (J i) j = true at hj
    rw [(outIntervals_one_apply hN hM hN₀ hM₀ hi j s).1, hj, if_pos rfl]
    exact ((J i).lt j s).le.trans
      (((J i).b_mono j _ (Fin.le_last j) s).trans (hC.above i hi s))
  · change sideOf (c i) (J i) j = false at hj
    rw [(outIntervals_one_apply hN hM hN₀ hM₀ hi j s).2, hj, if_neg Bool.false_ne_true]
    exact (hC.below i hi s).trans
      (((J i).a_mono 0 j (Fin.zero_le j) s).trans ((J i).lt j s).le)
  · -- the intervals at both ends are on their sides of the point
    have h₁ : sideOf (c i) (J i) 0 = false := Bool.eq_false_iff.2 fun e ↦
      (((h.avoids i hi).sideOf_spec (h.continuous i) s 0).1 e).not_gt (h.mem i hi s).1
    have h₂ : sideOf (c i) (J i) (Fin.last _) = true := Bool.of_not_eq_false fun e ↦
      (((h.avoids i hi).sideOf_spec (h.continuous i) s (Fin.last _)).2 e).not_gt (h.mem i hi s).2
    rw [(outIntervals_one_apply hN hM hN₀ hM₀ hi 0 s).1,
      (outIntervals_one_apply hN hM hN₀ hM₀ hi (Fin.last _) s).2, h₁, h₂,
      if_neg Bool.false_ne_true, if_pos rfl]
    exact ⟨by linarith [hC.below i hi s], by linarith [hC.above i hi s]⟩

/-- **The bounds of the walls** in the axis, the rows and the coordinates which are not read. -/
theorem outPlaces_bounds (hpos : 0 < n) (r : Fin (k + n)) (j : Fin (kk r.castSucc + 1))
    (s : ExtSimplex l) :
    ((r : ℕ) + 1 = k + n →
        -(M s + 1) ≤
          (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) r.castSucc).a j s ∧
        (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) r.castSucc).b j s ≤
          M s + 1) ∧
      (IsLowerRow p r →
        -(N s + 1) ≤
          (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) r.castSucc).a j s ∧
        (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) r.castSucc).b j s ≤
          N s + 1 ∧
        (sideOf (c r.castSucc) (J r.castSucc) j = true →
          N s ≤ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) r.castSucc).a j s) ∧
        (sideOf (c r.castSucc) (J r.castSucc) j = false →
          (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) r.castSucc).b j s ≤
            -N s)) ∧
      (IsUnread p r →
        (sideOf (c r.castSucc) (J r.castSucc) j = true →
          N s ^ 2 ≤
            (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) r.castSucc).a j s) ∧
        (sideOf (c r.castSucc) (J r.castSucc) j = false →
          (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) r.castSucc).b j s ≤
            -N s ^ 2)) := by
  have hne : r.castSucc ≠ Fin.last (k + n) := (Fin.castSucc_lt_last r).ne
  obtain ⟨ea, eb⟩ := outIntervals_one_apply (p := p) (c := c) (J := J) hN hM hN₀ hM₀ hne j s
  rw [ea, eb]
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_⟩ <;>
    cases sideOf (c r.castSucc) (J r.castSucc) j
  all_goals simp only [outRadius, outPiece, Fin.val_castSucc]
  all_goals have h₁ := hN₀ s
  all_goals have h₂ := hM₀ s
  all_goals first
    | have h' : (r : ℕ) < k ∨ (r : ℕ) + p + 1 < k + n := hr
      simp [h', sq]
    | have h' : ¬((r : ℕ) < k ∨ (r : ℕ) + p + 1 < k + n) := by omega
      simp [h', hr]
      linarith

variable {σ : ℝ} {Q : SaddlePath k n (ExtSimplex l) T}

/-- **At the end every member of the path is between walls.** -/
theorem IsFar.isWalled_outPlaces (hC : CoversBox p J W N M) (hQ : Q.IsSaddle p σ)
    {s : ExtSimplex l} (hfar : IsFar p σ Q W s (N s)) (τ : T) :
    ∃ B, IsWalled p (outPlaces p c J hN hM hN₀ hM₀).side B (Q.member (s, τ)
        (fun i j ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) i).a j s)
        fun i j ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J (fun _ ↦ 1) i).b j s) ∧
      B.left = W.left s ∧ B.right = W.right s := by
  have hb := fun r j ↦ outPlaces_bounds (p := p) (c := c) (J := J) hN hM hN₀ hM₀ hQ.pos r j s
  refine IsFar.exists_isWalled (side := (outPlaces p c J hN hM hN₀ hM₀).side) hQ hfar τ _ _ ?_ ?_
    ?_ ?_
  · exact fun r hr ↦ ⟨(hC.left s).trans ((hb r 0).1 hr).1, ((hb r _).1 hr).2.trans (hC.right s)⟩
  · simp only [outIntervals, if_true]
    exact ⟨hC.low s, hC.high s⟩
  · exact fun r hr ↦ ⟨⟨((hb r 0).2.1 hr).1, ((hb r _).2.1 hr).2.1⟩,
      fun j ↦ ((hb r j).2.1 hr).2.2⟩
  · exact fun r hr j ↦ (hb r j).2.2 hr

/-- **On the whole way the first member is between walls**, when it is over the intervals and its
walls there are within the window. -/
theorem IsFar.exists_isWalled_out (hC : CoversBox p J W N M) (h : IsSurrounded c J)
    (hQ : Q.IsSaddle p σ) {s : ExtSimplex l} (hfar : IsFar p σ Q W s (N s)) (τ : T)
    {B₀ : WallBudget}
    (h₀ : IsWalled p (outPlaces p c J hN hM hN₀ hM₀).side B₀
      (Q.member (s, τ) (fun i j ↦ (J i).a j s) fun i j ↦ (J i).b j s))
    (hF : IsWalledFold (outPlaces p c J hN hM hN₀ hM₀).side
      (Q.member (s, τ) (fun i j ↦ (J i).a j s) fun i j ↦ (J i).b j s))
    (hwin : W.left s ≤ B₀.left ∧ B₀.right ≤ W.right s) (w : Fin (l + 1) → ℝ) :
    ∃ B, IsWalled p (outPlaces p c J hN hM hN₀ hM₀).side B (Q.member (s, τ)
        (fun i j ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J w i).a j s)
        fun i j ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J w i).b j s) ∧
      IsWalledFold (outPlaces p c J hN hM hN₀ hM₀).side (Q.member (s, τ)
        (fun i j ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J w i).a j s)
        fun i j ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J w i).b j s) := by
  obtain ⟨B, hB, hl, hr⟩ := hfar.isWalled_outPlaces hN hM hN₀ hM₀ hC hQ τ
  exact outIntervals_isWalled (fun _ _ ↦ ⟨rfl, rfl⟩) h₀ hF hB
    (hC.isOutward hN hM hN₀ hM₀ h s) ⟨hl ▸ hwin.1, hr ▸ hwin.2⟩

end TangleGeneral.Higher
