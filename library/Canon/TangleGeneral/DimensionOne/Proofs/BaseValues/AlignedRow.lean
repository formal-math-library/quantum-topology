import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.BoundaryFamily
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedValues
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TwoColours
import Canon.TangleGeneral.Generation.Proofs.Pair.AlignedMember
import Canon.TangleGeneral.Values.Proofs.Aligned

/-!
# The two ends at an aligned turn, in a row

At an aligned turn the two ends of a minimum lie on the line of the last direction of space, on
either side of the origin.  Cutting that direction at the origin gives a row of two points: its
outer face is what the minimum leaves on the top edge of its cell, and each of its short faces
slides to the framed point with the colour of the end in it.

## Main definitions

* `TangleGeneral.DimensionOne.splitIntervals n l`: the outer standard intervals and middle cuts.
* `TangleGeneral.DimensionOne.alignedRow j s`: the row of the two ends.
* `TangleGeneral.DimensionOne.pointSlide j s b`: the framed point sliding to an end.

## Main results

* `TangleGeneral.DimensionOne.turnDirections_eq_alignedDirections`: the directions at an aligned
  turn.
* `TangleGeneral.DimensionOne.endsBoundary_alignedDirections`: the outer face.
* `TangleGeneral.DimensionOne.pointSlide_zero`, `TangleGeneral.DimensionOne.pointSlide_one`: the
  two ends of the slide.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.DimensionZero (ExtCurve ofSections eq_of_meet mem_sections)
open TangleGeneral.Generation (Turn IsAligned axisStart)
open TangleGeneral.Labels (LabelledSimplex)
open TangleGeneral.Slices (pointTime)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ}

/-- **The outer standard intervals, with all intervals between them around the origin.**  For one
interval it is that of the framed point, for two they are the standard ones. -/
def splitIntervals (n l : ℕ) : IntSimplex n l where
  a x _ := if (x : ℕ) = 0 then -3 else if (x : ℕ) = n then 1 else -1 / 4
  b x _ := if (x : ℕ) = 0 then -1 else if (x : ℕ) = n then 3 else 1 / 4
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt x _ := by split_ifs <;> norm_num
  a_mono x y h _ := by
    have := Fin.le_def.1 h
    have := y.isLt
    split_ifs <;> first | (norm_num; done) | omega
  b_mono x y h _ := by
    have := Fin.le_def.1 h
    have := y.isLt
    split_ifs <;> first | (norm_num; done) | omega

/-- The directions avoid the cuts: where there are any, they have a coordinate over one half. -/
def IsSplit (J : Fin (k + 0) → ℕ) (u : Directions k l) : Prop :=
  ∀ i, J i = 1 ∨ 1 < J i ∧ ∀ s, 1 / 2 < |u.curve.toFun s i|

/-- An end avoids the intervals with middle cuts. -/
theorem splitIntervals_avoid {J : Fin (k + 0) → ℕ} {u : Directions k l} (h : IsSplit J u)
    (b : Bool) (i : Fin (k + 0)) (x : Fin (J i + 1)) (s : ExtSimplex l) :
    (u.endCurve b).toFun s i < (splitIntervals (J i) l).a x s ∨
      (splitIntervals (J i) l).b x s < (u.endCurve b).toFun s i := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (u.abs_endCurve b s i)
  dsimp only [splitIntervals]
  by_cases hx : (x : ℕ) = 0
  · exact Or.inr (by rw [if_pos hx]; exact h₁)
  by_cases hn : (x : ℕ) = J i
  · exact Or.inl (by rw [if_neg hx, if_pos hn]; exact h₂)
  rw [if_neg hx, if_neg hn, if_neg hx, if_neg hn]
  have := x.isLt
  rcases h i with h' | ⟨-, h'⟩
  · omega
  · change ((if b then (1 / 2 : ℝ) else -(1 / 2)) * _ < _) ∨
      _ < (if b then (1 / 2 : ℝ) else -(1 / 2)) * _
    rcases lt_abs.1 (h' s) with h' | h' <;> cases b <;>
      simp only [↓reduceIte, Bool.false_eq_true] <;>
      first | (left; linarith) | (right; linarith)

/-- An end lies in the box of the intervals with middle cuts. -/
theorem endCurve_mem_splitIntervals {J : Fin (k + 0) → ℕ} {u : Directions k l} (h : IsSplit J u)
    (b : Bool) (s : ExtSimplex l) :
    ((u.endCurve b).toFun s, s) ∈ boxFamily fun i ↦ splitIntervals (J i) l := fun i ↦ by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (u.abs_endCurve b s i)
  have hJ : J i ≠ 0 := by rcases h i with h | ⟨h, -⟩ <;> omega
  simp only [splitIntervals, Fin.val_zero, Fin.val_last, if_pos, if_neg hJ]
  constructor <;> linarith

variable {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}

/-- The two ends among intervals with middle cuts, as a tangle of dimension zero. -/
def splitTangle {J : Fin (k + 0) → ℕ} (u : Directions k l) (h : IsSplit J u) :
    TangSimplex 0 k 0 J l :=
  ofSections (T := u.ends) (fun i ↦ splitIntervals (J i) l)
    (fun p hp s ↦ by
      obtain ⟨b, rfl⟩ := Directions.mem_ends.1 hp
      exact endCurve_mem_splitIntervals h b s)
    (fun p hp i x s ↦ by
      obtain ⟨b, rfl⟩ := Directions.mem_ends.1 hp
      exact splitIntervals_avoid h b i x s)
    fun p hp q hq s e ↦ eq_of_meet (σ := endTangle u)
      (mem_sections.2 fun _ ↦ ⟨p, hp, rfl⟩) (mem_sections.2 fun _ ↦ ⟨q, hq, rfl⟩) e

/-- The two ends among intervals with middle cuts, labelled through the sides. -/
def splitPair {J : Fin (k + 0) → ℕ} (u : Directions k l) (h : IsSplit J u)
    (c : C(ExtSimplex l × Bool, P)) : LabelledSimplex a J l where
  toPBordSimplex := (splitTangle u h).toPBordSimplex
  isSubmanifold s := ((splitTangle u h).framing s).isSubmanifold
  label := c.comp ((ContinuousMap.mk (fun q : Labels.points (endTangle u).M ↦ q.1.2)
    (continuous_snd.comp continuous_subtype_val)).prodMk (endBool u))
  toSubmodule_label q :=
    ((toSubmodule_eq_top _).trans (toSubmodule_eq_top _).symm).trans
      (((splitTangle u h).framing q.1.2).map_zero ⟨q.1.1, q.2⟩)

section Aligned

variable (j : ℕ)

/-- The direction along the last coordinate of space, forwards for `true`. -/
def alignedDirections (s : Bool) : Directions (j + 1) l where
  curve :=
    { toFun := fun _ i ↦ if (i : ℕ) = j then (if s then 1 else -1) else 0
      smooth := ExtSimplex.isSmooth_const _ }
  ne_zero _ e := by
    have h := congrFun e (Fin.last j)
    cases s <;> simp at h
  abs_le _ i := by by_cases h : (i : ℕ) = j <;> cases s <;> simp [h]

/-- **At an aligned turn the directions are aligned.** -/
theorem turnDirections_eq_alignedDirections (a : (turns (j + 1)).obj (op ⦋0⦌))
    (ha : IsAligned (turnsOf a (ExtSimplex.vertex 0))) :
    turnDirections a = alignedDirections j
      (decide (0 < axisStart (turnsOf a (ExtSimplex.vertex 0)))) := by
  refine Directions.ext (ExtCurve.ext (funext fun σ ↦ funext fun i ↦ ?_))
  obtain rfl : σ = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  change Generation.startVector (turnsOf a (ExtSimplex.vertex 0)) (Sum.inr i.castSucc) = _
  by_cases hi : (i : ℕ) = j
  · obtain rfl : i = Fin.last j := Fin.ext hi
    change axisStart (turnsOf a (ExtSimplex.vertex 0)) = _
    rcases ha.1 with h | h <;> rw [h] <;> simp [alignedDirections]
  · refine (ha.2 i fun e ↦ hi (congrArg Fin.val e)).trans ?_
    simp [alignedDirections, hi]

/-- Two intervals in the last direction of space, one in the others, none in time. -/
def alignedRowIndex : Fin (j + 1 + (0 + 1)) → SimplexCategory :=
  Fin.snoc (α := fun _ : Fin (j + 1 + 1) ↦ SimplexCategory)
    (Values.alignedIndex (Fin.last j)) ⦋0⦌

/-- The lengths of the index of a row. -/
theorem len_alignedRowIndex (i : Fin (j + 1 + (0 + 1))) :
    (alignedRowIndex j i).len = if (i : ℕ) < j then 1 else if (i : ℕ) = j then 2 else 0 := by
  refine Fin.lastCases (n := j + 1) ?_ (fun i ↦ ?_) i
  · simp [alignedRowIndex]
  · rw [alignedRowIndex, Fin.snoc_castSucc, Values.len_alignedIndex]
    have := i.isLt
    simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
    split_ifs <;> omega

/-- The lengths of the index of the cell. -/
theorem len_cellIndex (i : Fin (j + 1 + (0 + 1))) :
    (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) i).len = if (i : ℕ) ≤ j then 1 else 0 := by
  unfold HigherCat.cellIndex
  split_ifs <;> first | rfl | omega

/-- The aligned directions avoid the cuts of a row. -/
theorem isSplit_alignedDirections (s : Bool) :
    IsSplit (fun i : Fin (j + 1 + 0) ↦ (alignedRowIndex j i.castSucc).len)
      (alignedDirections j s : Directions (j + 1) l) := fun i ↦ by
  have hi := i.isLt
  by_cases h : (i : ℕ) = j
  · refine Or.inr ⟨?_, fun _ ↦ ?_⟩
    · change 1 < (alignedRowIndex j i.castSucc).len
      simp [len_alignedRowIndex, h]
    · cases s <;> norm_num [alignedDirections, h]
  · refine Or.inl ?_
    change (alignedRowIndex j i.castSucc).len = 1
    rw [len_alignedRowIndex, if_pos (show (i.castSucc : ℕ) < j by rw [Fin.val_castSucc]; omega)]

/-- **The row of the two ends of a minimum at an aligned turn**, coloured by their sides, over
the upper interval of time. -/
def alignedRow (s : Bool) :
    ((timedLabelled (basePlanes (j + 1) Bool)).obj (op (alignedRowIndex j))).obj (op ⦋0⦌) :=
  (splitPair (alignedDirections j s) (isSplit_alignedDirections j s) ContinuousMap.snd,
    (standardIntervals 1 0).reindex (OrderHom.const _ 1))

/-- The outer face of a row. -/
def outerFace : HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) ⟶ alignedRowIndex j := fun i ↦
  SimplexCategory.Hom.mk
    { toFun := fun x ↦ ⟨if (i : ℕ) = j then 2 * x else x, by
        have := len_alignedRowIndex j i
        have := len_cellIndex j i
        have := x.isLt
        split_ifs at * <;> omega⟩
      monotone' := fun x y h ↦ by
        have := Fin.le_def.1 h
        rw [Fin.le_def]
        dsimp only
        split_ifs <;> omega }

/-- The upper short face of a row for `true`, the lower one for `false`. -/
def shortFace (upper : Bool) :
    HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) ⟶ alignedRowIndex j := fun i ↦
  SimplexCategory.Hom.mk
    { toFun := fun x ↦ ⟨if (i : ℕ) = j ∧ upper = true then x + 1 else x, by
        have := len_alignedRowIndex j i
        have := len_cellIndex j i
        have := x.isLt
        split_ifs at * <;> omega⟩
      monotone' := fun x y h ↦ by
        have := Fin.le_def.1 h
        rw [Fin.le_def]
        dsimp only
        split_ifs <;> omega }

/-- The values of the outer face. -/
theorem val_outerFace (i : Fin (j + 1 + (0 + 1)))
    (x : Fin ((HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) i).len + 1)) :
    ((outerFace j i).toOrderHom x : ℕ) = if (i : ℕ) = j then 2 * (x : ℕ) else x :=
  rfl

/-- The values of a short face. -/
theorem val_shortFace (upper : Bool) (i : Fin (j + 1 + (0 + 1)))
    (x : Fin ((HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) i).len + 1)) :
    ((shortFace j upper i).toOrderHom x : ℕ) =
      if (i : ℕ) = j ∧ upper = true then (x : ℕ) + 1 else x :=
  rfl

/-- **The outer face of the row is what a minimum leaves on the top edge of its cell.** -/
theorem endsBoundary_alignedDirections (s : Bool)
    (z : ((HigherCat.representableBoundary.{0}
      (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1 + (0 + 1))) ⋙ tensorRight Δ[0]).obj
        (op (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1)))).obj (op ⦋0⦌))
    (hspace : ∀ (i : Fin (j + 1 + 0)) x, (select z.1.1.down i.castSucc x : ℕ) = x)
    (htop : ∀ x, select z.1.1.down (Fin.last (j + 1 + 0)) x = 1) :
    ((endsBoundary true (alignedDirections j s : Directions (j + 1) 0)).app
        (op (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1)))).app (op ⦋0⦌) z =
      (((configBase (j + 1)).app ⦋0⦌).app _).app (op ⦋0⦌)
        (((timedLabelled (basePlanes (j + 1) Bool)).map (outerFace j).op).app (op ⦋0⦌)
          (alignedRow j s), z.2) := by
  have hI : ∀ i : Fin (j + 1 + 0), (standardIntervals 1 0).reindex (select z.1.1.down i.castSucc) =
      (splitIntervals (alignedRowIndex j i.castSucc).len 0).reindex
        (outerFace j i.castSucc).toOrderHom := fun i ↦ by
    have hi := i.isLt
    have hc := len_cellIndex j i.castSucc
    have hr := len_alignedRowIndex j i.castSucc
    rw [Fin.val_castSucc] at hc hr
    rw [if_pos (show (i : ℕ) ≤ j by omega)] at hc
    refine IntSimplex.ext (funext fun x ↦ funext fun _ ↦ ?_) (funext fun x ↦ funext fun _ ↦ ?_)
    all_goals
      have hv := val_outerFace j i.castSucc x
      rw [Fin.val_castSucc] at hv
      have hx : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by
        have : (x : ℕ) < (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) i.castSucc).len + 1 :=
          x.isLt
        omega
      simp only [IntSimplex.reindex, splitIntervals, standardIntervals, hspace, hv, hr]
      obtain h | h := hx
      all_goals by_cases hj : (i : ℕ) = j <;>
        norm_num [h, hj, show (i : ℕ) ≤ j by omega, lt_iff_le_and_ne]
  refine Prod.ext (LabelledSimplex.ext_label (PBordSimplex.ext ?_ ?_) fun q hq hq' ↦ ?_) ?_
  · refine (endsFace_I _ _ _ _).trans (funext fun i ↦ hI i)
  · refine Set.ext fun x ↦ (mem_endsFace_M _ _ _ _ _).trans ?_
    change _ ↔ (∃ p ∈ (alignedDirections j s : Directions (j + 1) 0).ends,
      x.2.1 = p.toFun x.2.2) ∧ x.2 ∈ boxFamily fun i : Fin (j + 1 + 0) ↦
        (splitIntervals (alignedRowIndex j i.castSucc).len 0).reindex
          (outerFace j i.castSucc).toOrderHom
    rw [show (fun i : Fin (j + 1 + 0) ↦
      (standardIntervals 1 0).reindex (select z.1.1.down i.castSucc)) = _ from funext hI]
    simp only [Directions.mem_ends]
    exact ⟨fun ⟨_, h, b, e⟩ ↦ ⟨⟨_, ⟨b, rfl⟩, e⟩, h⟩,
      fun ⟨⟨_, ⟨b, rfl⟩, e⟩, h⟩ ↦ ⟨htop _, h, b, e⟩⟩
  · obtain ⟨-, -, b, e⟩ := (mem_endsFace_M _ _ _ _ _).1 hq
    refine (endsFace_label _ _ _ _ ⟨q, hq⟩ e).trans (Prod.ext rfl ?_)
    exact (beq_true b).trans (endBool_eq (alignedDirections j s) ⟨q, hq'.1⟩ e).symm
  · change (standardIntervals 1 0).reindex (select z.1.1.down (Fin.last (j + 1 + 0))) =
      (standardIntervals 1 0).reindex (OrderHom.const _ 1)
    exact congrArg (fun g ↦ IntSimplex.reindex g (standardIntervals 1 0))
      (OrderHom.ext _ _ (funext htop))

/-- The weight of the slide, from zero to one. -/
def slideWeight (p : ExtSimplex 1) : ℝ :=
  Real.smoothTransition (ExtSimplex.affine ![0, 1] p)

/-- The sliding point. -/
def slideCurve (s b : Bool) : ExtCurve (j + 1 + 0) 1 where
  toFun p i := slideWeight p * ((alignedDirections j s : Directions (j + 1) 1).endCurve b).toFun p i
  smooth := by
    obtain ⟨G, hG, hG'⟩ :=
      ((alignedDirections j s : Directions (j + 1) 1).endCurve b).smooth
    obtain ⟨F, hF, hF'⟩ : ExtSimplex.IsSmooth slideWeight :=
      (ExtSimplex.isSmooth_affine ![0, 1]).comp_contDiff Real.smoothTransition.contDiff
    exact ⟨fun y i ↦ F y * G y i, contDiff_pi.2 fun i ↦ hF.mul (contDiff_pi.1 hG i),
      fun p ↦ funext fun i ↦ congrArg₂ (· * ·) (hF' p) (congrFun (hG' p) i)⟩

/-- The sliding intervals. -/
def slideIntervals (upper : Bool) (i : Fin (j + 1 + 0)) :
    IntSimplex (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) i.castSucc).len 1 :=
  IntSimplex.conv ![0, 1] (standardIntervals _ 1)
    ((splitIntervals (alignedRowIndex j i.castSucc).len 1).reindex
      (shortFace j upper i.castSucc).toOrderHom)

/-- The sliding point avoids the sliding intervals. -/
theorem slideIntervals_avoid (s b : Bool) (i : Fin (j + 1 + 0))
    (x : Fin ((HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) i.castSucc).len + 1))
    (p : ExtSimplex 1) :
    (slideCurve j s b).toFun p i < (slideIntervals j (b == s) i).a x p ∧ (x : ℕ) = 1 ∨
      (slideIntervals j (b == s) i).b x p < (slideCurve j s b).toFun p i ∧ (x : ℕ) = 0 := by
  have hi := i.isLt
  have hx := x.isLt
  have hc := len_cellIndex j i.castSucc
  have hr := len_alignedRowIndex j i.castSucc
  have hv := val_shortFace j (b == s) i.castSucc x
  rw [Fin.val_castSucc] at hc hr hv
  rw [if_pos (show (i : ℕ) ≤ j by omega)] at hc
  have h0 : 0 ≤ slideWeight p := Real.smoothTransition.nonneg _
  have h1 : slideWeight p ≤ 1 := Real.smoothTransition.le_one _
  simp only [slideIntervals, IntSimplex.conv, IntSimplex.reindex, splitIntervals,
    standardIntervals, slideCurve, Directions.endCurve, alignedDirections, Pi.smul_apply,
    smul_eq_mul, ← slideWeight.eq_def, hv, hr]
  have hij : (i : ℕ) ≤ j := by omega
  obtain h | h : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by omega
  · refine Or.inr ⟨?_, h⟩
    by_cases hj : (i : ℕ) = j <;> cases s <;> cases b <;>
      norm_num [h, hj, hij, Nat.lt_iff_le_and_ne] <;> linarith
  · refine Or.inl ⟨?_, h⟩
    by_cases hj : (i : ℕ) = j <;> cases s <;> cases b <;>
      norm_num [h, hj, hij, Nat.lt_iff_le_and_ne] <;> linarith

/-- The sliding point stays in the box of the sliding intervals. -/
theorem slideCurve_mem (s b : Bool) (p : ExtSimplex 1) :
    ((slideCurve j s b).toFun p, p) ∈ boxFamily (slideIntervals j (b == s)) := fun i ↦ by
  have hc := len_cellIndex j i.castSucc
  have hi := i.isLt
  rw [Fin.val_castSucc, if_pos (show (i : ℕ) ≤ j by omega)] at hc
  refine ⟨?_, ?_⟩
  · rcases slideIntervals_avoid j s b i 0 p with h | h
    · simp at h
    · exact ((slideIntervals j (b == s) i).lt 0 p).trans h.1
  · rcases slideIntervals_avoid j s b i (Fin.last _) p with h | h
    · exact h.1.trans ((slideIntervals j (b == s) i).lt _ p)
    · simp [hc] at h

/-- The sliding point with its intervals. -/
def slideTangle (s b : Bool) :
    TangSimplex 0 (j + 1) 0
      (fun i ↦ (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1) i.castSucc).len) 1 :=
  ofSections (T := {slideCurve j s b}) (slideIntervals j (b == s))
    (fun q hq p ↦ by
      rw [Finset.mem_singleton.1 hq]
      exact slideCurve_mem j s b p)
    (fun q hq i x p ↦ by
      rw [Finset.mem_singleton.1 hq]
      exact (slideIntervals_avoid j s b i x p).imp And.left And.left)
    fun q hq q' hq' _ _ ↦ (Finset.mem_singleton.1 hq).trans (Finset.mem_singleton.1 hq').symm

/-- **The framed point with colour `b` slides to the end on the side `b` of the row**, over
intervals that move to those of its short face. -/
def pointSlide (s b : Bool) :
    ((timedLabelled (basePlanes (j + 1) Bool)).obj
      (op (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1)))).obj (op ⦋1⦌) :=
  ({ toPBordSimplex := (slideTangle j s b).toPBordSimplex
     isSubmanifold := fun p ↦ ((slideTangle j s b).framing p).isSubmanifold
     label := ContinuousMap.const _ b
     toSubmodule_label := fun q ↦
      ((toSubmodule_eq_top _).trans (toSubmodule_eq_top _).symm).trans
        (((slideTangle j s b).framing q.1.2).map_zero ⟨q.1.1, q.2⟩) },
    IntSimplex.conv ![0, 1] (pointTime _ 1) ((standardIntervals 1 1).reindex (OrderHom.const _ 1)))

/-- The weight at the two vertices. -/
theorem slideWeight_map (v : Fin 2) (p : ExtSimplex 0) :
    slideWeight (ExtSimplex.map (fun _ : Fin 1 ↦ v) p) = (v : ℕ) := by
  rw [slideWeight, ExtSimplex.affine_map]
  fin_cases v
  · exact (congrArg Real.smoothTransition (ExtSimplex.affine_zero p)).trans (by simp)
  · exact (congrArg Real.smoothTransition (ExtSimplex.affine_one p)).trans (by simp)

/-- **The slide starts at the framed point with its colour.** -/
theorem pointSlide_zero (s b : Bool) :
    ((timedLabelled (basePlanes (j + 1) Bool)).obj _).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (pointSlide j s b) =
      ((timedPointFamily (basePlanes (j + 1) Bool)).app
        (op (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1)))).app (op ⦋0⦌)
          (⟨𝟙 _⟩, boolVertex b) := by
  refine Prod.ext (LabelledSimplex.ext_label (PBordSimplex.ext ?_ ?_) fun q hq hq' ↦ rfl) ?_
  · funext i
    exact (IntSimplex.conv_spatial _ _ _ _).trans (IntSimplex.conv_eq_left (fun _ ↦ rfl) _ _)
  · refine Set.ext fun x ↦ ?_
    change (∃ p ∈ ({slideCurve j s b} : Finset _), x.2.1 = p.toFun (ExtSimplex.map _ x.2.2)) ↔
      ((x.1 = 0 ∧ (∀ i : Fin (j + 1), x.2.1 (Fin.castAdd 0 i) = 0) ∧ _) ∧ _)
    simp only [Finset.mem_singleton, exists_eq_left]
    have e : (slideCurve j s b).toFun (ExtSimplex.map (fun _ : Fin 1 ↦ (0 : Fin 2)) x.2.2) = 0 :=
      funext fun i ↦ by simp [slideCurve, slideWeight_map]
    constructor
    · intro h
      have h' : x.2.1 = 0 := h.trans e
      refine ⟨⟨funext fun i ↦ i.elim0, fun i ↦ congrFun h' _, ?_⟩, ?_⟩
      all_goals
        intro i
        have hi := i.isLt
        have hc := len_cellIndex j i.castSucc
        rw [Fin.val_castSucc, if_pos (show (i : ℕ) ≤ j by omega)] at hc
        change (standardIntervals (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1)
            i.castSucc).len 0).a 0 x.2.2 < x.2.1 i ∧
          x.2.1 i < (standardIntervals (HigherCat.cellIndex (j + 1 + (0 + 1)) (j + 1)
            i.castSucc).len 0).b (Fin.last _) x.2.2
        rw [h']
        simp [standardIntervals, hc]
    · rintro ⟨⟨-, h, -⟩, -⟩
      exact (funext fun i ↦ h i).trans e.symm
  · exact (IntSimplex.conv_spatial _ _ _ _).trans (IntSimplex.conv_eq_left (fun _ ↦ rfl) _ _)

/-- Of the two ends only that on the side `b` lies in its short face. -/
theorem eq_of_endCurve_mem {s b b' : Bool} {y : (Fin (j + 1 + 0) → ℝ) × ExtSimplex 0}
    (hy : y.1 = ((alignedDirections j s : Directions (j + 1) 0).endCurve b').toFun y.2)
    (h : y ∈ boxFamily fun i : Fin (j + 1 + 0) ↦
      (splitIntervals (alignedRowIndex j i.castSucc).len 0).reindex
        (shortFace j (b == s) i.castSucc).toOrderHom) : b' = b := by
  obtain ⟨h0, h1⟩ := h (Fin.last j)
  rw [hy] at h0 h1
  have hc := len_cellIndex j (Fin.last j).castSucc
  have hr := len_alignedRowIndex j (Fin.last j).castSucc
  have hv := val_shortFace j (b == s) (Fin.last j).castSucc
  simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, le_refl, if_true, if_false] at hc hr
  simp only [IntSimplex.reindex, splitIntervals, hv, hr, Fin.val_castSucc, Fin.val_last,
    Fin.val_zero, hc, Directions.endCurve, alignedDirections, Pi.smul_apply, smul_eq_mul,
    true_and] at h0 h1
  cases s <;> cases b <;> cases b' <;> first | rfl | (exfalso; simp at h0 h1; linarith)

/-- **The slide ends at the short face of the row with the end on the side `b`.** -/
theorem pointSlide_one (s b : Bool) :
    ((timedLabelled (basePlanes (j + 1) Bool)).obj _).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (pointSlide j s b) =
      ((timedLabelled (basePlanes (j + 1) Bool)).map (shortFace j (b == s)).op).app (op ⦋0⦌)
        (alignedRow j s) := by
  have hI : ∀ i, (slideIntervals j (b == s) i).spatial (fun _ : Fin 1 ↦ (1 : Fin 2)) =
      (splitIntervals (alignedRowIndex j i.castSucc).len 0).reindex
        (shortFace j (b == s) i.castSucc).toOrderHom := fun i ↦
    (IntSimplex.conv_spatial _ _ _ _).trans (IntSimplex.conv_eq_right (fun _ ↦ rfl) _ _)
  have e : ∀ p : ExtSimplex 0,
      (slideCurve j s b).toFun (ExtSimplex.map (fun _ : Fin 1 ↦ (1 : Fin 2)) p) =
        ((alignedDirections j s : Directions (j + 1) 0).endCurve b).toFun p := fun p ↦
    funext fun i ↦ by simp [slideCurve, slideWeight_map, Directions.endCurve, alignedDirections]
  refine Prod.ext
    (LabelledSimplex.ext_label (PBordSimplex.ext (funext hI) ?_) fun q hq hq' ↦ ?_) ?_
  · refine Set.ext fun x ↦ ?_
    change (∃ p ∈ ({slideCurve j s b} : Finset _), x.2.1 = p.toFun (ExtSimplex.map _ x.2.2)) ↔
      (∃ p ∈ (alignedDirections j s : Directions (j + 1) 0).ends, x.2.1 = p.toFun x.2.2) ∧ _
    simp only [Finset.mem_singleton, exists_eq_left, Directions.mem_ends]
    constructor
    · intro h
      refine ⟨⟨_, ⟨b, rfl⟩, h.trans (e _)⟩, fun i ↦ ?_⟩
      have hb := slideCurve_mem j s b (ExtSimplex.map (fun _ : Fin 1 ↦ (1 : Fin 2)) x.2.2) i
      change ((splitIntervals (alignedRowIndex j i.castSucc).len 0).reindex
          (shortFace j (b == s) i.castSucc).toOrderHom).a 0 x.2.2 < x.2.1 i ∧
        x.2.1 i < ((splitIntervals (alignedRowIndex j i.castSucc).len 0).reindex
          (shortFace j (b == s) i.castSucc).toOrderHom).b (Fin.last _) x.2.2
      rw [← hI i, congrFun h i]
      exact hb
    · rintro ⟨⟨_, ⟨b', rfl⟩, h⟩, hbox⟩
      rw [h.trans (congrArg (fun c ↦ Directions.endCurve _ c |>.toFun x.2.2)
        (eq_of_endCurve_mem j h hbox))]
      exact (e _).symm
  · obtain ⟨⟨_, hp, h⟩, hbox⟩ := hq'
    obtain ⟨b', rfl⟩ := Directions.mem_ends.1 hp
    refine (?_ : b = endBool _ ⟨q, ⟨_, hp, h⟩⟩)
    rw [endBool_eq _ _ h]
    exact (eq_of_endCurve_mem j h hbox).symm
  · exact (IntSimplex.conv_spatial _ _ _ _).trans (IntSimplex.conv_eq_right (fun _ ↦ rfl) _ _)

end Aligned

end TangleGeneral.DimensionOne
