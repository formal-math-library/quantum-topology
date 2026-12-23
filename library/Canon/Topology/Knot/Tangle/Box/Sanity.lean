import Canon.Models.TangleUnknot
import Canon.Topology.Knot.Tangle.Box
import Canon.Topology.Knot.Tangle.Category

/-!
# Tests for tangles in an arbitrary box, their width and their height

The pure braid on two strands and the round unknot as tangles in boxes, their widths and
heights, the behaviour under translations of the box, the position of a tangle in its box, and
maps and boxes that carry no tangle.
-/

namespace BoxedTangleSanity

open Function Set

/-- The pure braid `id₂`: two vertical strands `x = 1` and `x = 2` in the box
`[0, 3] × [-1, 1] × [0, 1]`. -/
noncomputable def id₂ : BoxedTangle (TangleSkeleton.signedStrands [1, 1]) :=
  BoxedTangle.ofTangle (Tangle.signedStrands [1, 1] 1 one_pos)

/-- The pure braid `id₂` has width `3` and height `1`. -/
theorem widthHeight_id₂ : id₂.widthHeight = (3, 1) := by
  simp only [BoxedTangle.widthHeight, id₂, BoxedTangle.ofTangle, Tangle.signedStrands, sub_zero,
    List.length_cons, List.length_nil, Prod.mk.injEq, and_true]
  norm_num

/-- The strands of `id₂` are vertical: the point at time `s` of the strand `j` is
`(j + 1, 0, s)`. -/
theorem toFun_id₂ (j : Fin 2) (s : unitInterval) :
    id₂.toFun (Sum.inr (j, s)) = !₂[(j.val : ℝ) + 1, 0, s] := by
  show !₂[(j.val : ℝ) + 1, 0, if [(1 : ℤˣ), 1].get j = 1 then 1 * (s : ℝ) else 1 * (1 - s)] = _
  have h : [(1 : ℤˣ), 1].get j = 1 := by fin_cases j <;> rfl
  rw [if_pos h, one_mul]

/-- Moving `id₂` to the box `[5, 8] × [-1, 1] × [-2, -1]` changes neither width nor height. -/
theorem widthHeight_translate_id₂ : (id₂.translate 5 (-2)).widthHeight = (3, 1) := by
  simp only [BoxedTangle.widthHeight, BoxedTangle.translate, id₂, BoxedTangle.ofTangle,
    Tangle.signedStrands, List.length_cons, List.length_nil, Prod.mk.injEq]
  norm_num

/-- The box of the moved `id₂` is `[5, 8] × [-1, 1] × [-2, -1]`. -/
theorem box_translate_id₂ :
    (id₂.translate 5 (-2)).w₀ = 5 ∧ (id₂.translate 5 (-2)).w₁ = 8 ∧
      (id₂.translate 5 (-2)).h₀ = -2 ∧ (id₂.translate 5 (-2)).h₁ = -1 := by
  simp only [BoxedTangle.translate, id₂, BoxedTangle.ofTangle, Tangle.signedStrands,
    List.length_cons, List.length_nil]
  norm_num

/-- The round unknot in its box `[0, 2] × [-1, 1] × [0, 2]` has width `2` and height `2`. -/
theorem widthHeight_unknot :
    (BoxedTangle.ofTangle TangleUnknotModel.unknotTangle).widthHeight = (2, 2) := by
  simp only [BoxedTangle.widthHeight, BoxedTangle.ofTangle, TangleUnknotModel.unknotTangle,
    sub_zero]

/-- Width and height do not change under translations of the box. -/
theorem widthHeight_translate {X : TangleSkeleton} (T : BoxedTangle X) (a b : ℝ) :
    (T.translate a b).widthHeight = T.widthHeight := by
  simp only [BoxedTangle.widthHeight, BoxedTangle.translate, add_sub_add_right_eq_sub]

/-- For a tangle of `Tangle X` in its own box, width and height are those of `Tangle X`. -/
theorem widthHeight_ofTangle {X : TangleSkeleton} (T : Tangle X) :
    (BoxedTangle.ofTangle T).widthHeight = (T.width, T.height) := by
  simp only [BoxedTangle.widthHeight, BoxedTangle.ofTangle, sub_zero]

/-- Width and height are positive: no tangle, not even the empty one, lies in a flat or an
inverted box. -/
theorem widthHeight_pos {X : TangleSkeleton} (T : BoxedTangle X) :
    0 < T.widthHeight.1 ∧ 0 < T.widthHeight.2 := by
  obtain ⟨T', hw, hh, -⟩ := T.exists_tangle
  refine ⟨?_, ?_⟩
  · show 0 < T.w₁ - T.w₀
    rw [← hw]
    exact T'.width_pos
  · show 0 < T.h₁ - T.h₀
    rw [← hh]
    exact T'.height_pos

/-- Every tangle in a box is a translate of a tangle of `Tangle X` in its own box. -/
theorem exists_ofTangle_translate_eq {X : TangleSkeleton} (T : BoxedTangle X) :
    ∃ T' : Tangle X, (BoxedTangle.ofTangle T').translate T.w₀ T.h₀ = T := by
  obtain ⟨T', hw, hh, hf⟩ := T.exists_tangle
  refine ⟨T', BoxedTangle.ext (zero_add _) ?_ (zero_add _) ?_ (funext fun p => (hf p).symm)⟩
  · show T'.width + T.w₀ = T.w₁
    rw [hw, sub_add_cancel]
  · show T'.height + T.h₀ = T.h₁
    rw [hh, sub_add_cancel]

/-- The ends of an interval of a tangle of `Tangle X` lie in the plane `y = 0`, on the open top
face or on the open bottom face of its box. -/
theorem arc_end_mem {X : TangleSkeleton} (T : Tangle X) (j : Fin X.arcs) (b : Bool) :
    T.arc j (if b then 1 else 0) 0 ∈ Ioo 0 T.width ∧ T.arc j (if b then 1 else 0) 1 = 0 ∧
      (T.arc j (if b then 1 else 0) 2 = T.height ∨ T.arc j (if b then 1 else 0) 2 = 0) := by
  rw [T.arc_end j b]
  rcases X.ends (j, b) with k | k
  · exact ⟨T.topX_mem k, rfl, Or.inl rfl⟩
  · exact ⟨T.bottomX_mem k, rfl, Or.inr rfl⟩

/-- The ends of the intervals of a tangle in a box lie in the plane `y = 0`, on the open top
face `z = h₁` or on the open bottom face `z = h₀` of the box. -/
theorem toFun_end_mem {X : TangleSkeleton} (T : BoxedTangle X) (j : Fin X.arcs) (b : Bool) :
    T.toFun (Sum.inr (j, if b then 1 else 0)) 0 ∈ Ioo T.w₀ T.w₁ ∧
      T.toFun (Sum.inr (j, if b then 1 else 0)) 1 = 0 ∧
      (T.toFun (Sum.inr (j, if b then 1 else 0)) 2 = T.h₁ ∨
        T.toFun (Sum.inr (j, if b then 1 else 0)) 2 = T.h₀) := by
  obtain ⟨T', hw, hh, hf⟩ := T.exists_tangle
  have hp : T'.toFun (Sum.inr (j, if b then 1 else 0)) = T'.arc j (if b then 1 else 0) := by
    cases b <;> rfl
  obtain ⟨⟨h0, h0'⟩, h1, h2⟩ := arc_end_mem T' j b
  rw [hf, hp]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show T.w₀ < T'.arc j (if b then 1 else 0) 0 + T.w₀
    linarith
  · show T'.arc j (if b then 1 else 0) 0 + T.w₀ < T.w₁
    linarith
  · show T'.arc j (if b then 1 else 0) 1 + 0 = 0
    rw [h1, add_zero]
  · rcases h2 with h2 | h2
    · left
      show T'.arc j (if b then 1 else 0) 2 + T.h₀ = T.h₁
      rw [h2, hh, sub_add_cancel]
    · right
      show T'.arc j (if b then 1 else 0) 2 + T.h₀ = T.h₀
      rw [h2, zero_add]

/-- The circles of a tangle in a box lie in the interior of the box. -/
theorem toFun_circle_mem {X : TangleSkeleton} (T : BoxedTangle X) (i : Fin X.circles)
    (z : Circle) :
    T.toFun (Sum.inl (i, z)) 0 ∈ Ioo T.w₀ T.w₁ ∧ T.toFun (Sum.inl (i, z)) 1 ∈ Ioo (-1 : ℝ) 1 ∧
      T.toFun (Sum.inl (i, z)) 2 ∈ Ioo T.h₀ T.h₁ := by
  obtain ⟨T', hw, hh, hf⟩ := T.exists_tangle
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩ := T'.circ_mem i z
  rw [hf]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · show T.w₀ < T'.circ i z 0 + T.w₀
    linarith
  · show T'.circ i z 0 + T.w₀ < T.w₁
    linarith
  · show -1 < T'.circ i z 1 + 0
    linarith
  · show T'.circ i z 1 + 0 < 1
    linarith
  · show T.h₀ < T'.circ i z 2 + T.h₀
    linarith
  · show T'.circ i z 2 + T.h₀ < T.h₁
    linarith

/-- The inner points of the intervals of a tangle in a box lie in the interior of the box. -/
theorem toFun_arc_mem {X : TangleSkeleton} (T : BoxedTangle X) (j : Fin X.arcs)
    (s : unitInterval) (hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1) :
    T.toFun (Sum.inr (j, s)) 0 ∈ Ioo T.w₀ T.w₁ ∧ T.toFun (Sum.inr (j, s)) 1 ∈ Ioo (-1 : ℝ) 1 ∧
      T.toFun (Sum.inr (j, s)) 2 ∈ Ioo T.h₀ T.h₁ := by
  obtain ⟨T', hw, hh, hf⟩ := T.exists_tangle
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩ := T'.arc_mem j s hs
  rw [hf]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · show T.w₀ < T'.arc j s 0 + T.w₀
    linarith
  · show T'.arc j s 0 + T.w₀ < T.w₁
    linarith
  · show -1 < T'.arc j s 1 + 0
    linarith
  · show T'.arc j s 1 + 0 < 1
    linarith
  · show T.h₀ < T'.arc j s 2 + T.h₀
    linarith
  · show T'.arc j s 2 + T.h₀ < T.h₁
    linarith

/-- A tangle in a box is injective on the points of its skeleton. -/
theorem toFun_injective {X : TangleSkeleton} (T : BoxedTangle X) : Injective T.toFun := by
  obtain ⟨T', -, -, hf⟩ := T.exists_tangle
  intro p q hpq
  rw [hf p, hf q] at hpq
  exact T'.injective (add_right_cancel hpq)

/-- A map that sends the two strands to one point is not a tangle, whatever the box. -/
theorem not_exists_toFun_const :
    ¬ ∃ T : BoxedTangle (TangleSkeleton.signedStrands [1, 1]), ∀ p q, T.toFun p = T.toFun q :=
  fun ⟨T, h⟩ => by
    have h01 := toFun_injective T (h (Sum.inr (⟨0, by decide⟩, 0)) (Sum.inr (⟨1, by decide⟩, 0)))
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, zero_ne_one, and_true] at h01

end BoxedTangleSanity
