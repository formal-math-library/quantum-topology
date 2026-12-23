import Canon.TangleGeneral.Generation.Proofs.Pair.DataDeform
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightPath
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.Outwards
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Progress

/-!
# The intervals of walls moved out

An interval which avoids a number at each parameter is above it at all parameters or below it at
all, so it has a side.  The intervals of the directions which are not read, then of the rows, then
of the axis move straight onto unit intervals far out on their sides, those of the last time stay.
They commute with maps of vertices.

## Main definitions

* `TangleGeneral.Higher.sideOf c I`: the sides of intervals which avoid a number.
* `TangleGeneral.Higher.wallInterval`: the unit intervals at a distance.
* `TangleGeneral.Higher.outIntervals`: the moving intervals.

## Main results

* `TangleGeneral.Higher.sideOf_spatial`: the sides restrict.
* `TangleGeneral.Higher.outIntervals_spatial`, `outIntervals_zero`, `outIntervals_one`.
* `TangleGeneral.Higher.outIntervals_isWalled`: **the members over them are between walls.**
-/

open Set Function HigherBord
open TangleGeneral.Generation (vertexRamp contDiff_vertexRamp vertexRamp_mem vertexRamp_comp
  vertexRamp_zero vertexRamp_one)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m K : ℕ}

/-- The intervals avoid the number at each parameter. -/
def Avoids (c : ExtSimplex l → ℝ) (I : IntSimplex K l) : Prop :=
  ∀ s j, c s < I.a j s ∨ I.b j s < c s

open Classical in
/-- **The sides of the intervals**: whether they are above the number. -/
def sideOf (c : ExtSimplex l → ℝ) (I : IntSimplex K l) (j : Fin (K + 1)) : Bool :=
  decide (∀ s, c s < I.a j s)

/-- The sides are monotone. -/
theorem monotone_sideOf (c : ExtSimplex l → ℝ) (I : IntSimplex K l) : Monotone (sideOf c I) := by
  classical
  intro i j h
  simp only [sideOf, Bool.le_iff_imp, decide_eq_true_eq]
  exact fun hi s ↦ (hi s).trans_le (I.a_mono i j h s)

variable {c : ExtSimplex l → ℝ} {I : IntSimplex K l}

/-- **Each interval is on its side** at all parameters. -/
theorem Avoids.sideOf_spec (h : Avoids c I) (hc : Continuous c) (s : ExtSimplex l)
    (j : Fin (K + 1)) :
    (sideOf c I j = true → c s < I.a j s) ∧ (sideOf c I j = false → I.b j s < c s) := by
  classical
  refine ⟨fun hj ↦ of_decide_eq_true hj s, fun hj ↦ (h s j).resolve_left fun hs ↦
    of_decide_eq_false hj ?_⟩
  have := ExtSimplex.preconnectedSpace l
  have hb : {t | c t < I.a j t} = {t | c t ≤ I.b j t} := Set.ext fun t ↦
    ⟨fun ht ↦ ht.le.trans (I.lt j t).le, fun ht ↦ (h t j).resolve_right (not_lt.2 ht)⟩
  have hclopen : IsClopen {t | c t < I.a j t} :=
    ⟨hb ▸ isClosed_le hc (I.continuous_b j), isOpen_lt hc (I.continuous_a j)⟩
  exact fun t ↦ (eq_univ_iff_forall.1 (hclopen.eq_univ ⟨s, hs⟩) t :)

/-- **The sides restrict.** -/
theorem sideOf_spatial (h : Avoids c I) (hc : Continuous c) (f : Fin (m + 1) → Fin (l + 1)) :
    sideOf (fun s ↦ c (ExtSimplex.map f s)) (I.spatial f) = sideOf c I := by
  classical
  funext j
  cases hj : sideOf c I j
  · refine decide_eq_false fun hall ↦ ?_
    have h₁ := hall (ExtSimplex.vertex 0)
    have h₂ := (h.sideOf_spec hc (ExtSimplex.map f (ExtSimplex.vertex 0)) j).2 hj
    exact (h₁.trans_le (I.lt j _).le).not_gt h₂
  · exact decide_eq_true fun s ↦ (h.sideOf_spec hc _ j).1 hj

/-- **The unit intervals at a distance** on given sides. -/
def wallInterval (side : Fin (K + 1) → Bool) (hside : Monotone side) (N : ExtSimplex l → ℝ)
    (hN : ExtSimplex.IsSmooth N) (hN₀ : ∀ s, 0 ≤ N s) : IntSimplex K l where
  a j s := if side j then N s else -(N s + 1)
  b j s := if side j then N s + 1 else -N s
  smooth_a j := by
    cases side j
    · simpa using (hN.add (ExtSimplex.isSmooth_const 1)).comp_contDiff contDiff_neg
    · simpa using hN
  smooth_b j := by
    cases side j
    · simpa using hN.comp_contDiff contDiff_neg
    · simpa using hN.add (ExtSimplex.isSmooth_const 1)
  lt j s := by cases side j <;> simp
  a_mono i j h s := by
    have := Bool.le_iff_imp.1 (hside h)
    cases hi : side i <;> cases hj : side j <;> simp [hi, hj] at this ⊢
    linarith [hN₀ s]
  b_mono i j h s := by
    have := Bool.le_iff_imp.1 (hside h)
    cases hi : side i <;> cases hj : side j <;> simp [hi, hj] at this ⊢
    linarith [hN₀ s]

variable {kk : Fin (k + (n + 1)) → ℕ}

/-- **The places to which intervals move**: sides and distances in each direction. -/
structure WallPlaces (kk : Fin (k + (n + 1)) → ℕ) (l : ℕ) where
  /-- The sides. -/
  side : ∀ i, Fin (kk i + 1) → Bool
  /-- They are monotone. -/
  monotone : ∀ i, Monotone (side i)
  /-- The distances. -/
  radius : Fin (k + (n + 1)) → ExtSimplex l → ℝ
  /-- They are smooth. -/
  isSmooth : ∀ i, ExtSimplex.IsSmooth (radius i)
  /-- They are not negative. -/
  nonneg : ∀ i s, 0 ≤ radius i s

namespace WallPlaces

/-- Their pullback along a map of vertices. -/
def spatial (W : WallPlaces kk l) (f : Fin (m + 1) → Fin (l + 1)) : WallPlaces kk m where
  side := W.side
  monotone := W.monotone
  radius i s := W.radius i (ExtSimplex.map f s)
  isSmooth i := (W.isSmooth i).comp_map f
  nonneg i _ := W.nonneg i _

end WallPlaces

/-- The piece of time in which a direction moves: those which are not read, the rows, the axis. -/
def outPiece (k n : ℕ) (p : Fin (n + 1)) (i : Fin (k + (n + 1))) : ℕ :=
  if (i : ℕ) < k ∨ (i : ℕ) + p + 1 < k + n then 0 else if (i : ℕ) + 1 < k + n then 1 else 2

variable (p : Fin (n + 1)) (W : WallPlaces kk l) (J : ∀ i, IntSimplex (kk i) l)
  (w : Fin (l + 1) → ℝ)

/-- The time of a direction. -/
def outTime (i : Fin (k + (n + 1))) (s : ExtSimplex l) : ℝ :=
  pieceClock (outPiece k n p i) (vertexRamp w s.1)

/-- It is smooth and in the unit interval. -/
theorem isSmooth_outTime (i : Fin (k + (n + 1))) :
    ExtSimplex.IsSmooth (outTime (k := k) p w i) :=
  ⟨fun x ↦ pieceClock (outPiece k n p i) (vertexRamp w x),
    (contDiff_pieceClock _).comp (contDiff_vertexRamp w), fun _ ↦ rfl⟩

/-- **The moving intervals.** -/
def outIntervals (i : Fin (k + (n + 1))) : IntSimplex (kk i) l :=
  if i = Fin.last (k + n) then J i else
    blendIntervals (outTime p w i) (isSmooth_outTime p w i) (fun _ ↦ pieceClock_mem _ _) (J i)
      (wallInterval (W.side i) (W.monotone i) (W.radius i) (W.isSmooth i) (W.nonneg i))

/-- Their ends. -/
theorem outIntervals_apply {i : Fin (k + (n + 1))} (hi : i ≠ Fin.last (k + n))
    (j : Fin (kk i + 1)) (s : ExtSimplex l) :
    (outIntervals p W J w i).a j s = (1 - outTime p w i s) * (J i).a j s +
        outTime p w i s * (if W.side i j then W.radius i s else -(W.radius i s + 1)) ∧
      (outIntervals p W J w i).b j s = (1 - outTime p w i s) * (J i).b j s +
        outTime p w i s * (if W.side i j then W.radius i s + 1 else -W.radius i s) := by
  simp only [outIntervals, if_neg hi]
  exact ⟨rfl, rfl⟩

/-- **They commute with maps of vertices.** -/
theorem outIntervals_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    outIntervals p (W.spatial f) (fun i ↦ (J i).spatial f) (w ∘ f) =
      fun i ↦ (outIntervals p W J w i).spatial f := by
  funext i
  simp only [outIntervals]
  split_ifs
  · rfl
  have e : ∀ s : ExtSimplex m, outTime (k := k) p (w ∘ f) i s =
      outTime p w i (ExtSimplex.map f s) := fun s ↦ by
    rw [outTime, vertexRamp_comp]
    rfl
  ext j s <;>
    cases hs : W.side i j <;>
      simp [blendIntervals, wallInterval, IntSimplex.spatial, WallPlaces.spatial, e, hs]

/-- **They start at the given ones.** -/
theorem outIntervals_zero : outIntervals p W J (fun _ ↦ 0) = J := by
  funext i
  simp only [outIntervals]
  split_ifs
  · rfl
  ext j s <;> simp [blendIntervals, outTime, pieceClock_zero]

/-- **They end at the walls.** -/
theorem outIntervals_one {i : Fin (k + (n + 1))} (hi : i ≠ Fin.last (k + n)) :
    outIntervals p W J (fun _ ↦ 1) i =
      wallInterval (W.side i) (W.monotone i) (W.radius i) (W.isSmooth i) (W.nonneg i) := by
  have h : outPiece k n p i ≤ 2 := by
    simp only [outPiece]
    split_ifs <;> omega
  simp only [outIntervals, if_neg hi]
  ext j s <;> simp [blendIntervals, outTime, pieceClock_one h]

variable {p W J w}

/-- **Where the walls are outward of the intervals and hold a member, the member over the moving
intervals is between walls** on the whole way, and its profile keeps its conditions. -/
theorem outIntervals_isWalled {s : ExtSimplex l} {B₀ B : WallBudget} {M : BoxMember k n kk}
    (hM : ∀ i j, M.lo i j = (J i).a j s ∧ M.hi i j = (J i).b j s)
    (h₀ : IsWalled p W.side B₀ M) (hF : IsWalledFold W.side M)
    (h : IsWalled p W.side B { M with
      lo := fun i j ↦ (outIntervals p W J (fun _ ↦ 1) i).a j s
      hi := fun i j ↦ (outIntervals p W J (fun _ ↦ 1) i).b j s })
    (ho : IsOutward W.side M.lo M.hi (fun i j ↦ (outIntervals p W J (fun _ ↦ 1) i).a j s)
      fun i j ↦ (outIntervals p W J (fun _ ↦ 1) i).b j s)
    (hwin : B.left ≤ B₀.left ∧ B₀.right ≤ B.right) :
    ∃ B', IsWalled p W.side B' { M with
        lo := fun i j ↦ (outIntervals p W J w i).a j s
        hi := fun i j ↦ (outIntervals p W J w i).b j s } ∧
      IsWalledFold W.side { M with
        lo := fun i j ↦ (outIntervals p W J w i).a j s
        hi := fun i j ↦ (outIntervals p W J w i).b j s } := by
  set τ := vertexRamp w s.1
  have e : ({ M with
      lo := fun i j ↦ (outIntervals p W J w i).a j s
      hi := fun i j ↦ (outIntervals p W J w i).b j s } : BoxMember k n kk) =
      M.movedBy (fun i j ↦ (outIntervals p W J (fun _ ↦ 1) i).a j s)
        (fun i j ↦ (outIntervals p W J (fun _ ↦ 1) i).b j s) (fun i ↦ outTime p w i s) := by
    simp only [BoxMember.movedBy, BoxMember.mk.injEq, and_true]
    refine ⟨funext fun i ↦ funext fun j ↦ ?_, funext fun i ↦ funext fun j ↦ ?_⟩ <;>
      rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
    · simp only [outIntervals, if_true, (hM _ j).1]
      ring
    · rw [outIntervals_one p W J hi, (hM i j).1, (outIntervals_apply p W J w hi j s).1]
      rfl
    · simp only [outIntervals, if_true, (hM _ j).2]
      ring
    · rw [outIntervals_one p W J hi, (hM i j).2, (outIntervals_apply p W J w hi j s).2]
      rfl
  rw [e]
  have hθ : ∀ i, outTime (k := k) p w i s ∈ Icc (0 : ℝ) 1 := fun _ ↦ pieceClock_mem _ _
  obtain ⟨B', h'⟩ := h₀.exists_outwards h ho hwin hθ (u := pieceClock 0 τ) (a := pieceClock 1 τ)
    (b := pieceClock 2 τ)
    (fun r hr ↦ by
      show pieceClock _ τ = _
      rw [outPiece, if_pos (by simpa using hr)])
    (fun r hr ↦ by
      show pieceClock _ τ = _
      rw [outPiece, if_neg (by simp only [Fin.val_castSucc]; omega),
        if_pos (by simpa using hr.2.2)])
    (fun r hr ↦ by
      show pieceClock _ τ = _
      have hp := h₀.pos
      rw [outPiece, if_neg (by simp only [Fin.val_castSucc]; omega),
        if_neg (by simp only [Fin.val_castSucc]; omega)])
    (pieceClock_succ 0 τ) (pieceClock_succ 1 τ)
  exact ⟨B', h', hF.outwards ho hθ⟩

end TangleGeneral.Higher
