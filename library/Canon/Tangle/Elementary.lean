/-
The elementary tangles of Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants,
§1.7.5, as explicit parametrised tangles: parallel vertical strands, the two crossings, the cap
and the cup, each with all its orientations.

They are drawn in boxes of height `1` whose end points stand over the points `x = 1/2, 3/2, …`
of the bottom and top lines, and every arc is, near each of its end points, a vertical segment
run at unit speed; so two of these tangles whose end points match can be put on top of each other
without any corner to smooth.

Main declarations: `TangleB.strands`, `TangleB.crossing`, `TangleB.cap`, `TangleB.cup`.
-/
import Canon.Tangle.Basic
import Canon.Lemmas.Tangle.Curves
import Canon.Lemmas.Tangle.CollaredCurves

open Set
open scoped ContDiff

namespace TangleB

/-- The tangle of parallel vertical strands with the sign word `w`: one straight vertical strand
for each letter of `w`, in the box of height `1`. The strand of the `i`-th letter, counting from
`0`, stands over the point `x = 1/2 + i` of the bottom line; it is directed downwards when the
letter is `true`, the sign `+`, and upwards when it is `false`, the sign `-`. There are no
closed components. For a word of one letter this is the elementary tangle `id` or `id*`, and in
general the tangle representing the identity morphism of the category of tangles.

See more: egno-tensor-categories p.46
See more: cdm-vassiliev-book p.31
Convention: the box has width `max 1 n` for a word of `n` letters, so the empty word gives the empty tangle in a box of width `1`; a letter is `true` where the strand is directed downwards.
-/
noncomputable def strands (w : List Bool) : TangleB w.length 0 where
  width := max 1 (w.length : ℝ)
  height := 1
  width_pos := lt_max_of_lt_left one_pos
  height_pos := one_pos
  arc := fun i => Curve.strand (1 / 2 + (i : ℕ)) 1 (w.get i)
  circle := fun j => j.elim0
  arc_contDiff := fun _ => Curve.contDiff_strand _ _ _
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => Curve.deriv_strand_ne_zero _ one_ne_zero _ t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun _ _ _ _ _ _ h =>
    Curve.strand_family_injective (Curve.offset_injective _ _) one_ne_zero (fun i => w.get i) h
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := fun i _ ht =>
    Curve.strand_mem_box (Curve.offset_mem (by norm_num) (by norm_num) i) _ ht
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := fun i =>
    Curve.strand_zero_mem_ends (Curve.offset_mem (by norm_num) (by norm_num) i) _
  arc_one_mem := fun i =>
    Curve.strand_one_mem_ends (Curve.offset_mem (by norm_num) (by norm_num) i) _

/-- The side of the plane `y = 0` on which the first arc of a crossing passes the second:
`-1`, the side of the viewer, for `pos = true`, and `1` for `pos = false`. -/
def crossSign (pos : Bool) : ℝ :=
  if pos then (-1) else 1

/-- The side of a crossing differs from its opposite. -/
theorem crossSign_ne_neg (pos : Bool) : crossSign pos ≠ -crossSign pos := by
  cases pos <;> norm_num [crossSign]

/-- The side of a crossing has absolute value at most `1`. -/
theorem abs_crossSign_le (pos : Bool) : |crossSign pos| ≤ 1 := by
  cases pos <;> norm_num [crossSign]

/-- The elementary tangles `X₊` (for `pos = true`) and `X₋` (for `pos = false`): two strands in
the box of width `2` and height `1` that exchange the positions `x = 1/2` and `x = 3/2`. Arc `0`
joins the lower left end point to the upper right one and arc `1` the lower right end point to
the upper left one; they pass each other over the point `x = 1` at the height `1/2`. In `X₊` arc
`0` is the over-strand and in `X₋` it is the under-strand. Arc `0` is directed upwards for
`up₀ = true` and downwards otherwise, and likewise arc `1` for `up₁`. When both arcs are directed
the same way, `X₊` is the positive, right-handed crossing and `X₋` the negative one.

See more: cdm-vassiliev-book p.31
Convention: the tangle is drawn by projecting to the plane of `x` and `z` and is looked at from the side of negative `y`, so the over-strand is the one with the smaller `y`; `X₊` is the crossing that is right-handed when both strands point the same way.
-/
noncomputable def crossing (pos up₀ up₁ : Bool) : TangleB 2 0 where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  arc := ![Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign pos)),
    Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign pos))]
  circle := fun j => j.elim0
  arc_contDiff := Fin.forall_fin_two.2
    ⟨Curve.directed_contDiff _ (Curve.crossArc_contDiff _ _ _),
      Curve.directed_contDiff _ (Curve.crossArc_contDiff _ _ _)⟩
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := Fin.forall_fin_two.2
    ⟨Curve.directed_deriv_ne_zero _ fun t _ => Curve.crossArc_deriv_ne_zero _ _ _ t,
      Curve.directed_deriv_ne_zero _ fun t _ => Curve.crossArc_deriv_ne_zero _ _ _ t⟩
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact fun t _ t' _ h => ⟨rfl, Curve.directed_injective _ (Curve.crossArc_injective _ _ _) h⟩
    · exact fun t _ t' _ h => absurd h (Curve.directed_ne
        (Curve.crossArc_ne (by norm_num) (by norm_num) (crossSign_ne_neg pos)) _ _ t t')
    · exact fun t _ t' _ h => absurd h.symm (Curve.directed_ne
        (Curve.crossArc_ne (by norm_num) (by norm_num) (crossSign_ne_neg pos)) _ _ t' t)
    · exact fun t _ t' _ h => ⟨rfl, Curve.directed_injective _ (Curve.crossArc_injective _ _ _) h⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := Fin.forall_fin_two.2
    ⟨fun _ ht => Curve.crossArc_mem_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (abs_crossSign_le pos) (Curve.directed_param_mem_Ioo _ ht),
      fun _ ht => Curve.crossArc_mem_box (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_neg]; exact abs_crossSign_le pos) (Curve.directed_param_mem_Ioo _ ht)⟩
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := Fin.forall_fin_two.2
    ⟨Curve.crossArc_mem_ends _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Curve.directed_param_zero _),
      Curve.crossArc_mem_ends _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Curve.directed_param_zero _)⟩
  arc_one_mem := Fin.forall_fin_two.2
    ⟨Curve.crossArc_mem_ends _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Curve.directed_param_one _),
      Curve.crossArc_mem_ends _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Curve.directed_param_one _)⟩

/-- The elementary tangle `max`, a cap: one arc in the box of width `2` and height `1` with both
end points on the bottom line, at `x = 1/2` and `x = 3/2`, and a single local maximum of the
height, the value `1/2`, in between. It is directed from its left end point to its right end
point for `rightward = true` and from right to left otherwise.

See more: cdm-vassiliev-book p.31
-/
noncomputable def cap (rightward : Bool) : TangleB 1 0 where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  arc := fun _ => Curve.directed rightward (Curve.bendArc (1 / 2) 1 false)
  circle := fun j => j.elim0
  arc_contDiff := fun _ => Curve.directed_contDiff _ (Curve.bendArc_contDiff _ _ _)
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ =>
    Curve.directed_deriv_ne_zero _ fun t _ => Curve.bendArc_deriv_ne_zero _ one_ne_zero _ t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun _ _ _ _ _ _ h =>
    ⟨Subsingleton.elim _ _,
      Curve.directed_injective _ (Curve.bendArc_injective _ one_ne_zero _) h⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := fun _ _ ht =>
    Curve.bendArc_mem_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
      (Curve.directed_param_mem_Ioo _ ht)
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := fun _ =>
    Curve.bendArc_mem_ends (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
      (Curve.directed_param_zero _)
  arc_one_mem := fun _ =>
    Curve.bendArc_mem_ends (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
      (Curve.directed_param_one _)

/-- The elementary tangle `min`, a cup: one arc in the box of width `2` and height `1` with both
end points on the top line, at `x = 1/2` and `x = 3/2`, and a single local minimum of the
height, the value `1/2`, in between. It is directed from its left end point to its right end
point for `rightward = true` and from right to left otherwise.

See more: cdm-vassiliev-book p.31
-/
noncomputable def cup (rightward : Bool) : TangleB 1 0 where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  arc := fun _ => Curve.directed rightward (Curve.bendArc (1 / 2) 1 true)
  circle := fun j => j.elim0
  arc_contDiff := fun _ => Curve.directed_contDiff _ (Curve.bendArc_contDiff _ _ _)
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ =>
    Curve.directed_deriv_ne_zero _ fun t _ => Curve.bendArc_deriv_ne_zero _ one_ne_zero _ t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun _ _ _ _ _ _ h =>
    ⟨Subsingleton.elim _ _,
      Curve.directed_injective _ (Curve.bendArc_injective _ one_ne_zero _) h⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_openBox := fun _ _ ht =>
    Curve.bendArc_mem_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
      (Curve.directed_param_mem_Ioo _ ht)
  circle_mem_openBox := fun j => j.elim0
  arc_zero_mem := fun _ =>
    Curve.bendArc_mem_ends (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
      (Curve.directed_param_zero _)
  arc_one_mem := fun _ =>
    Curve.bendArc_mem_ends (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
      (Curve.directed_param_one _)

end TangleB
