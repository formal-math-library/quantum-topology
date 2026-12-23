import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallIntervals

/-!
# The intervals of walls moved in

Over far walls the intervals of the last time move first, straight to given ones; then those of
the axis, of the rows and of the coordinates which are not read move in, in this order, so that
backwards in time they move out.  Where a member is between far walls with both last times and
between the given intervals, it is between walls on the whole way.

## Main definitions

* `TangleGeneral.Higher.inIntervals`: the moving intervals.

## Main results

* `TangleGeneral.Higher.inIntervals_spatial`, `inIntervals_zero`, `inIntervals_one`.
* `TangleGeneral.Higher.exists_isWalled_inIntervals`: **between walls on the way in.**
-/

open Set Function HigherBord
open TangleGeneral.Generation (vertexRamp contDiff_vertexRamp vertexRamp_comp vertexRamp_zero
  vertexRamp_one)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {kk : Fin (k + (n + 1)) → ℕ}

/-- The clock of the first or second half of a time. -/
def halfClock (j : ℕ) (τ : ℝ) : ℝ :=
  Real.smoothTransition (2 * τ - j)

/-- The time of a direction moving in. -/
def inTime (k n : ℕ) (p : Fin (n + 1)) (i : Fin (k + (n + 1))) (τ : ℝ) : ℝ :=
  if i = Fin.last (k + n) then halfClock 0 τ
  else 1 - pieceClock (outPiece k n p i) (1 - halfClock 1 τ)

/-- It is smooth. -/
theorem contDiff_inTime (p : Fin (n + 1)) (i : Fin (k + (n + 1))) :
    ContDiff ℝ ∞ (inTime k n p i) := by
  have h : ∀ j, ContDiff ℝ ∞ (halfClock j) := fun j ↦
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold inTime
  split_ifs
  exacts [h 0, contDiff_const.sub ((contDiff_pieceClock _).comp (contDiff_const.sub (h 1)))]

/-- It lies in the unit interval. -/
theorem inTime_mem (p : Fin (n + 1)) (i : Fin (k + (n + 1))) (τ : ℝ) :
    inTime k n p i τ ∈ Icc (0 : ℝ) 1 := by
  unfold inTime
  split_ifs
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · obtain ⟨h₀, h₁⟩ := pieceClock_mem (outPiece k n p i) (1 - halfClock 1 τ)
    constructor <;> linarith

variable (p : Fin (n + 1)) (J₀ J₁ : ∀ i, IntSimplex (kk i) l) (w : Fin (l + 1) → ℝ)

/-- **The intervals moving in.** -/
def inIntervals (i : Fin (k + (n + 1))) : IntSimplex (kk i) l :=
  blendIntervals (fun s ↦ inTime k n p i (vertexRamp w s.1))
    ⟨fun x ↦ inTime k n p i (vertexRamp w x), (contDiff_inTime p i).comp (contDiff_vertexRamp w),
      fun _ ↦ rfl⟩
    (fun _ ↦ inTime_mem p i _) (J₀ i) (J₁ i)

/-- **They commute with maps of vertices.** -/
theorem inIntervals_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    inIntervals p (fun i ↦ (J₀ i).spatial f) (fun i ↦ (J₁ i).spatial f) (w ∘ f) =
      fun i ↦ (inIntervals p J₀ J₁ w i).spatial f := by
  funext i
  have e : ∀ s : ExtSimplex m, vertexRamp (w ∘ f) s.1 = vertexRamp w (ExtSimplex.map f s).1 :=
    fun s ↦ vertexRamp_comp w f s.1
  ext j s <;> simp [inIntervals, blendIntervals, IntSimplex.spatial, e]

/-- **They start at the far ones.** -/
theorem inIntervals_zero : inIntervals p J₀ J₁ (fun _ ↦ 0) = J₀ := by
  funext i
  have h : outPiece k n p i ≤ 2 := by
    simp only [outPiece]
    split_ifs <;> omega
  have e : ∀ j : ℕ, halfClock j 0 = 0 := fun j ↦
    Real.smoothTransition.zero_of_nonpos (by simp)
  ext j s <;>
    simp [inIntervals, blendIntervals, inTime, e, pieceClock_one h]

/-- **They end at the given ones.** -/
theorem inIntervals_one : inIntervals p J₀ J₁ (fun _ ↦ 1) = J₁ := by
  funext i
  have e₀ : halfClock 0 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have e₁ : halfClock 1 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  ext j s <;> simp [inIntervals, blendIntervals, inTime, e₀, e₁, pieceClock_zero]

variable {p J₀ J₁ w}

/-- **On the way in a member is between walls**, with the conditions on its profile: when it is so
over the far intervals with either last times and over the given ones, these being inwards. -/
theorem exists_isWalled_inIntervals {s : ExtSimplex l} {side : ∀ i, Fin (kk i + 1) → Bool}
    {B₀ B : WallBudget} {M : BoxMember k n kk}
    (hfar : IsWalled p side B { M with
        lo := fun i j ↦ (J₀ i).a j s, hi := fun i j ↦ (J₀ i).b j s } ∧
      IsWalledFold side { M with lo := fun i j ↦ (J₀ i).a j s, hi := fun i j ↦ (J₀ i).b j s })
    (hmid : IsWalled p side B { M with
        lo := Function.update (fun i j ↦ (J₀ i).a j s) (Fin.last (k + n))
          fun j ↦ (J₁ (Fin.last (k + n))).a j s
        hi := Function.update (fun i j ↦ (J₀ i).b j s) (Fin.last (k + n))
          fun j ↦ (J₁ (Fin.last (k + n))).b j s } ∧
      IsWalledFold side { M with
        lo := Function.update (fun i j ↦ (J₀ i).a j s) (Fin.last (k + n))
          fun j ↦ (J₁ (Fin.last (k + n))).a j s
        hi := Function.update (fun i j ↦ (J₀ i).b j s) (Fin.last (k + n))
          fun j ↦ (J₁ (Fin.last (k + n))).b j s })
    (hend : IsWalled p side B₀ { M with
        lo := fun i j ↦ (J₁ i).a j s, hi := fun i j ↦ (J₁ i).b j s } ∧
      IsWalledFold side { M with lo := fun i j ↦ (J₁ i).a j s, hi := fun i j ↦ (J₁ i).b j s })
    (ho : IsOutward side (fun i j ↦ (J₁ i).a j s) (fun i j ↦ (J₁ i).b j s)
      (Function.update (fun i j ↦ (J₀ i).a j s) (Fin.last (k + n))
        fun j ↦ (J₁ (Fin.last (k + n))).a j s)
      (Function.update (fun i j ↦ (J₀ i).b j s) (Fin.last (k + n))
        fun j ↦ (J₁ (Fin.last (k + n))).b j s))
    (hwin : B.left ≤ B₀.left ∧ B₀.right ≤ B.right) :
    ∃ B', IsWalled p side B' { M with
        lo := fun i j ↦ (inIntervals p J₀ J₁ w i).a j s
        hi := fun i j ↦ (inIntervals p J₀ J₁ w i).b j s } ∧
      IsWalledFold side { M with
        lo := fun i j ↦ (inIntervals p J₀ J₁ w i).a j s
        hi := fun i j ↦ (inIntervals p J₀ J₁ w i).b j s } := by
  set τ := vertexRamp w s.1
  have h₁ : halfClock 1 τ = 0 ∨ halfClock 0 τ = 1 := by
    rcases le_total (2 * τ) 1 with h | h
    · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by push_cast; linarith))
    · exact Or.inr (Real.smoothTransition.one_of_one_le (by push_cast; linarith))
  have hpiece : ∀ i, outPiece k n p i ≤ 2 := fun i ↦ by
    simp only [outPiece]
    split_ifs <;> omega
  rcases h₁ with hb | ha
  · -- the intervals of the last time move over the far walls
    have ht : halfClock 0 τ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have e : ({ M with
        lo := fun i j ↦ (inIntervals p J₀ J₁ w i).a j s
        hi := fun i j ↦ (inIntervals p J₀ J₁ w i).b j s } : BoxMember k n kk) =
        BoxMember.moved { M with lo := fun i j ↦ (J₀ i).a j s, hi := fun i j ↦ (J₀ i).b j s }
          (Function.update (fun i j ↦ (J₀ i).a j s) (Fin.last (k + n))
            fun j ↦ (J₁ (Fin.last (k + n))).a j s)
          (Function.update (fun i j ↦ (J₀ i).b j s) (Fin.last (k + n))
            fun j ↦ (J₁ (Fin.last (k + n))).b j s) (halfClock 0 τ) := by
      simp only [BoxMember.moved, BoxMember.mk.injEq, and_true]
      refine ⟨funext fun i ↦ funext fun j ↦ ?_, funext fun i ↦ funext fun j ↦ ?_⟩ <;>
        rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi <;>
        simp [inIntervals, blendIntervals, inTime, τ, pieceClock_one (hpiece _), *] <;> ring
    rw [e]
    refine ⟨B, hfar.1.moved hmid.1 ht, hfar.2.moved_last hmid.2 (fun r _ j ↦ ?_)
      (fun r _ j ↦ ?_) ht⟩ <;> simp
  · -- the others move in
    set θ : Fin (k + (n + 1)) → ℝ := fun i ↦ pieceClock (outPiece k n p i) (1 - halfClock 1 τ)
    have e : ({ M with
        lo := fun i j ↦ (inIntervals p J₀ J₁ w i).a j s
        hi := fun i j ↦ (inIntervals p J₀ J₁ w i).b j s } : BoxMember k n kk) =
        BoxMember.movedBy { M with lo := fun i j ↦ (J₁ i).a j s, hi := fun i j ↦ (J₁ i).b j s }
          (Function.update (fun i j ↦ (J₀ i).a j s) (Fin.last (k + n))
            fun j ↦ (J₁ (Fin.last (k + n))).a j s)
          (Function.update (fun i j ↦ (J₀ i).b j s) (Fin.last (k + n))
            fun j ↦ (J₁ (Fin.last (k + n))).b j s) θ := by
      simp only [BoxMember.movedBy, BoxMember.mk.injEq, and_true]
      refine ⟨funext fun i ↦ funext fun j ↦ ?_, funext fun i ↦ funext fun j ↦ ?_⟩ <;>
        rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi <;>
        simp [inIntervals, blendIntervals, inTime, τ, θ, *] <;> ring
    rw [e]
    have hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1 := fun i ↦ pieceClock_mem _ _
    have hp := hend.1.pos
    obtain ⟨B', h'⟩ := hend.1.exists_outwards hmid.1 ho hwin hθ
      (u := pieceClock 0 (1 - halfClock 1 τ)) (a := pieceClock 1 (1 - halfClock 1 τ))
      (b := pieceClock 2 (1 - halfClock 1 τ))
      (fun r hr ↦ by
        show pieceClock _ _ = _
        rw [outPiece, if_pos (by simpa using hr)])
      (fun r hr ↦ by
        show pieceClock _ _ = _
        rw [outPiece, if_neg (by simp only [Fin.val_castSucc]; omega),
          if_pos (by simpa using hr.2.2)])
      (fun r hr ↦ by
        show pieceClock _ _ = _
        rw [outPiece, if_neg (by simp only [Fin.val_castSucc]; omega),
          if_neg (by simp only [Fin.val_castSucc]; omega)])
      (pieceClock_succ 0 _) (pieceClock_succ 1 _)
    exact ⟨B', h', hend.2.outwards ho hθ⟩

end TangleGeneral.Higher
