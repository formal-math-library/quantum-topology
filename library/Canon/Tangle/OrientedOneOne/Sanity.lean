import Canon.Tangle.OrientedOneOne
import Canon.Tangle.OneOneTangle
import Canon.Tangle.Elementary
import Canon.Tangle.EndWord.Sanity
import Canon.Lemmas.Tangle.BendFamily
import Canon.Lemmas.Tangle.ReverseArcs
import Canon.Lemmas.Tangle.MidStrandCircle
import Canon.Lemmas.Tangle.SlantStartStrand

/-!
# Tests for oriented (1,1)-tangles

The vertical strand over the middle point with either orientation, and the strand beside a
circle, are oriented `(1,1)`-tangles.  The cap and the cup, a strand over another point, strands
that leave the vertical line at once at both ends or at the initial point only, and a strand in a
taller slab are not.  The flag `upward`
is determined by the tangle, the interval crosses the two planes at right angles, pointing up at
both ends exactly when it is upward, reversing the interval exchanges upward and downward, and
the sign words on the two boundary lines have one letter each, the sign of the direction of the
interval.
-/

namespace TangleB.OrientedOneOneSanity

open Set
open scoped ContDiff

variable {c : ℕ}

/-- The vertical strand run from the bottom to the top is an upward oriented `(1,1)`-tangle
without circles. -/
theorem exists_strands_false :
    ∃ T : OrientedOneOne 0, T.toTangleB = strands [false] ∧ T.upward = true :=
  ⟨⟨strands [false], rfl, true, by simp [strands, Curve.strand],
    ⟨1, one_pos, fun t _ _ => by simp [strands, Curve.strand]⟩⟩, rfl, rfl⟩

/-- The vertical strand run from the top to the bottom is a downward oriented `(1,1)`-tangle
without circles. -/
theorem exists_strands_true :
    ∃ T : OrientedOneOne 0, T.toTangleB = strands [true] ∧ T.upward = false :=
  ⟨⟨strands [true], rfl, false, by simp [strands, Curve.strand],
    ⟨1, one_pos, fun t _ _ => by simp [strands, Curve.strand]⟩⟩, rfl, rfl⟩

/-- The vertical strand over the middle point, run downwards, beside a round circle is a downward
oriented `(1,1)`-tangle with one circle. -/
theorem exists_midStrandAndCircle :
    ∃ T : OrientedOneOne 1, T.toTangleB = midStrandAndCircle ∧ T.upward = false :=
  ⟨⟨midStrandAndCircle, rfl, false, by simp [midStrandAndCircle_arc],
    ⟨1, one_pos, fun t _ _ => by simp [midStrandAndCircle_arc]⟩⟩, rfl, rfl⟩

/-- The interval of an upward oriented `(1,1)`-tangle runs from the fixed point of the bottom
plane to the fixed point of the top plane. -/
theorem arc_of_upward (T : OrientedOneOne c) (h : T.upward = true) :
    T.arc 0 0 = (T.width / 2, 0, 0) ∧ T.arc 0 1 = (T.width / 2, 0, 1) := by
  have h1 := T.ends
  rw [h, T.height_eq] at h1
  simpa using h1

/-- The interval of a downward oriented `(1,1)`-tangle runs from the fixed point of the top plane
to the fixed point of the bottom plane. -/
theorem arc_of_upward_eq_false (T : OrientedOneOne c) (h : T.upward = false) :
    T.arc 0 0 = (T.width / 2, 0, 1) ∧ T.arc 0 1 = (T.width / 2, 0, 0) := by
  have h1 := T.ends
  rw [h, T.height_eq] at h1
  simpa using h1

/-- The interval of an oriented `(1,1)`-tangle is upward exactly when it starts in the bottom
plane. -/
theorem upward_iff (T : OrientedOneOne c) : T.upward = true ↔ (T.arc 0 0).2.2 = 0 := by
  cases hu : T.upward
  · simp [(arc_of_upward_eq_false T hu).1]
  · simp [(arc_of_upward T hu).1]

/-- The interval of an oriented `(1,1)`-tangle is downward exactly when it starts in the top
plane `z = 1`. -/
theorem upward_eq_false_iff (T : OrientedOneOne c) : T.upward = false ↔ (T.arc 0 0).2.2 = 1 := by
  cases hu : T.upward
  · simp [(arc_of_upward_eq_false T hu).1]
  · simp [(arc_of_upward T hu).1]

/-- The two end points of the interval are the two fixed points, one in each plane. -/
theorem image_arc_pair (T : OrientedOneOne c) :
    T.arc 0 '' {0, 1} = {(T.width / 2, 0, 0), (T.width / 2, 0, 1)} := by
  rw [image_pair]
  cases hu : T.upward
  · rw [(arc_of_upward_eq_false T hu).1, (arc_of_upward_eq_false T hu).2, pair_comm]
  · rw [(arc_of_upward T hu).1, (arc_of_upward T hu).2]

/-- An oriented `(1,1)`-tangle is determined by its tangle: the flag `upward` is no choice. -/
theorem toTangleB_injective :
    Function.Injective (OrientedOneOne.toTangleB : OrientedOneOne c → TangleB 1 c) := by
  intro T T' h
  have hu : T.upward = T'.upward := by
    cases hT : T.upward
    · have h1 := (upward_eq_false_iff T).1 hT
      rw [h] at h1
      exact ((upward_eq_false_iff T').2 h1).symm
    · have h1 := (upward_iff T).1 hT
      rw [h] at h1
      exact ((upward_iff T').2 h1).symm
  cases T
  cases T'
  cases h
  cases hu
  rfl

/-- On an interval on which a smooth curve stays on one vertical line, its velocity is
vertical. -/
theorem deriv_eq_of_vertical {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {s₀ s₁ x y : ℝ}
    (hs : s₀ < s₁) (hx : ∀ t ∈ Icc s₀ s₁, (γ t).1 = x) (hy : ∀ t ∈ Icc s₀ s₁, (γ t).2.1 = y)
    {t : ℝ} (ht : t ∈ Icc s₀ s₁) : deriv γ t = (0, 0, (deriv γ t).2.2) := by
  have hdiff : DifferentiableAt ℝ γ t := (hγ.differentiable (by simp)) t
  have hu : UniqueDiffWithinAt ℝ (Icc s₀ s₁) t := uniqueDiffOn_Icc hs t ht
  have h1 : (deriv γ t).1 = 0 := by
    rw [Curve.deriv_fst hdiff, ← hdiff.fst.derivWithin hu,
      derivWithin_congr (f := fun _ => x) hx (hx t ht)]
    exact (hasDerivWithinAt_const t (Icc s₀ s₁) _).derivWithin hu
  have h2 : (deriv γ t).2.1 = 0 := by
    rw [Curve.deriv_snd_fst hdiff, ← hdiff.snd.fst.derivWithin hu,
      derivWithin_congr (f := fun _ => y) hy (hy t ht)]
    exact (hasDerivWithinAt_const t (Icc s₀ s₁) _).derivWithin hu
  exact Prod.ext h1 (Prod.ext h2 rfl)

/-- An initial and a final piece of the interval of an oriented `(1,1)`-tangle on which
it stays on the vertical line through the two fixed points. -/
theorem exists_vertical_pieces (T : OrientedOneOne c) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ t ∈ Icc 0 δ, (T.arc 0 t).1 = T.width / 2 ∧ (T.arc 0 t).2.1 = 0) ∧
      ∀ t ∈ Icc (1 - δ) 1, (T.arc 0 t).1 = T.width / 2 ∧ (T.arc 0 t).2.1 = 0 := by
  obtain ⟨ε, hε, h⟩ := T.vertical
  have h1 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
  have h2 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  refine ⟨min (ε / 2) (1 / 2), lt_min (by positivity) (by norm_num), by linarith,
    fun t ht => h t ⟨ht.1, by linarith [ht.2]⟩ (Or.inl (by linarith [ht.2])),
    fun t ht => h t ⟨by linarith [ht.1], ht.2⟩ (Or.inr (by linarith [ht.1]))⟩

/-- The interval crosses the bottom or top plane at its initial point at a right angle: its
velocity there is vertical and not zero, and it points up exactly when the interval is upward. -/
theorem deriv_arc_zero (T : OrientedOneOne c) :
    ∃ v : ℝ, v ≠ 0 ∧ deriv (T.arc 0) 0 = (0, 0, v) ∧ (0 < v ↔ T.upward = true) := by
  obtain ⟨δ, hδ, hδ1, h0, -⟩ := exists_vertical_pieces T
  have hsm := T.arc_contDiff 0
  have hd : ∀ t ∈ Icc 0 δ, deriv (T.arc 0) t ≠ 0 := fun t ht =>
    T.arc_deriv_ne_zero 0 t ⟨ht.1, by linarith [ht.2]⟩
  have hbox := T.arc_mem_openBox 0 δ ⟨hδ, hδ1⟩
  have hmem : (0 : ℝ) ∈ Icc 0 δ := left_mem_Icc.2 hδ.le
  have e := deriv_eq_of_vertical hsm hδ (fun t ht => (h0 t ht).1) (fun t ht => (h0 t ht).2) hmem
  have hx : ∀ t ∈ Icc 0 δ, (T.arc 0 t).1 = (T.arc 0 0).1 := fun t ht => by
    rw [(h0 t ht).1, (h0 0 hmem).1]
  have hy : ∀ t ∈ Icc 0 δ, (T.arc 0 t).2.1 = (T.arc 0 0).2.1 := fun t ht => by
    rw [(h0 t ht).2, (h0 0 hmem).2]
  cases hu : T.upward
  · have hz : (T.arc 0 δ).2.2 < (T.arc 0 0).2.2 := by
      rw [(arc_of_upward_eq_false T hu).1]
      exact hbox.2.2.2.2.2.trans_eq T.height_eq
    have hneg := (Curve.vertical_of_gt hsm hδ hx hy hd hz hmem).1
    exact ⟨_, hneg.ne, e, by simpa using hneg.le⟩
  · have hz : (T.arc 0 0).2.2 < (T.arc 0 δ).2.2 := by
      rw [(arc_of_upward T hu).1]
      exact hbox.2.2.2.2.1
    have hpos := (Curve.vertical_of_lt hsm hδ hx hy hd hz hmem).1
    exact ⟨_, hpos.ne', e, by simpa using hpos⟩

/-- The interval crosses the top or bottom plane at its final point at a right angle: its
velocity there is vertical and not zero, and it points up exactly when the interval is upward. -/
theorem deriv_arc_one (T : OrientedOneOne c) :
    ∃ v : ℝ, v ≠ 0 ∧ deriv (T.arc 0) 1 = (0, 0, v) ∧ (0 < v ↔ T.upward = true) := by
  obtain ⟨δ, hδ, hδ1, -, h1⟩ := exists_vertical_pieces T
  have hsm := T.arc_contDiff 0
  have hlt : 1 - δ < 1 := by linarith
  have hd : ∀ t ∈ Icc (1 - δ) 1, deriv (T.arc 0) t ≠ 0 := fun t ht =>
    T.arc_deriv_ne_zero 0 t ⟨by linarith [ht.1], ht.2⟩
  have hbox := T.arc_mem_openBox 0 (1 - δ) ⟨by linarith, hlt⟩
  have hmem : (1 : ℝ) ∈ Icc (1 - δ) 1 := right_mem_Icc.2 hlt.le
  have hmem' : 1 - δ ∈ Icc (1 - δ) 1 := left_mem_Icc.2 hlt.le
  have e := deriv_eq_of_vertical hsm hlt (fun t ht => (h1 t ht).1) (fun t ht => (h1 t ht).2) hmem
  have hx : ∀ t ∈ Icc (1 - δ) 1, (T.arc 0 t).1 = (T.arc 0 (1 - δ)).1 := fun t ht => by
    rw [(h1 t ht).1, (h1 _ hmem').1]
  have hy : ∀ t ∈ Icc (1 - δ) 1, (T.arc 0 t).2.1 = (T.arc 0 (1 - δ)).2.1 := fun t ht => by
    rw [(h1 t ht).2, (h1 _ hmem').2]
  cases hu : T.upward
  · have hz : (T.arc 0 1).2.2 < (T.arc 0 (1 - δ)).2.2 := by
      rw [(arc_of_upward_eq_false T hu).2]
      exact hbox.2.2.2.2.1
    have hneg := (Curve.vertical_of_gt hsm hlt hx hy hd hz hmem).1
    exact ⟨_, hneg.ne, e, by simpa using hneg.le⟩
  · have hz : (T.arc 0 (1 - δ)).2.2 < (T.arc 0 1).2.2 := by
      rw [(arc_of_upward T hu).2]
      exact hbox.2.2.2.2.2.trans_eq T.height_eq
    have hpos := (Curve.vertical_of_lt hsm hlt hx hy hd hz hmem).1
    exact ⟨_, hpos.ne', e, by simpa using hpos⟩

/-- The upward strand is upward in every way of regarding it as an oriented `(1,1)`-tangle. -/
theorem upward_of_strands_false (T : OrientedOneOne 0) (h : T.toTangleB = strands [false]) :
    T.upward = true := by
  rw [upward_iff, h]
  simp [strands, Curve.strand]

/-- The downward strand is not upward. -/
theorem upward_of_strands_true (T : OrientedOneOne 0) (h : T.toTangleB = strands [true]) :
    T.upward = false := by
  rw [upward_eq_false_iff, h]
  simp [strands, Curve.strand]

/-- One of the two end points of the interval of an oriented `(1,1)`-tangle lies in the
plane `z = 1`. -/
theorem arc_zero_or_arc_one (T : OrientedOneOne c) :
    (T.arc 0 0).2.2 = 1 ∨ (T.arc 0 1).2.2 = 1 := by
  cases hu : T.upward
  · exact Or.inl (by rw [(arc_of_upward_eq_false T hu).1])
  · exact Or.inr (by rw [(arc_of_upward T hu).2])

/-- The cap, with both end points in the bottom plane, is not an oriented `(1,1)`-tangle. -/
theorem toTangleB_ne_cap (T : OrientedOneOne 0) (r : Bool) : T.toTangleB ≠ cap r := by
  intro h
  have h1 := arc_zero_or_arc_one T
  rw [h] at h1
  have h0 : ((cap r).arc 0 0).2.2 = 0 := by
    change (Curve.directed r (Curve.bendArc (1 / 2) 1 false) 0).2.2 = 0
    cases r <;> simp [Curve.directed, Curve.bendArc_zero, Curve.bendArc_one]
  have h0' : ((cap r).arc 0 1).2.2 = 0 := by
    change (Curve.directed r (Curve.bendArc (1 / 2) 1 false) 1).2.2 = 0
    cases r <;> simp [Curve.directed, Curve.bendArc_zero, Curve.bendArc_one]
  rw [h0, h0'] at h1
  simp at h1

/-- The cup, with both end points in the top plane, is not an oriented `(1,1)`-tangle. -/
theorem toTangleB_ne_cup (T : OrientedOneOne 0) (r : Bool) : T.toTangleB ≠ cup r := by
  intro h
  have h1 := image_arc_pair T
  rw [h, image_pair] at h1
  have h0 : ((cup r).arc 0 0).2.2 = 1 := by
    change (Curve.directed r (Curve.bendArc (1 / 2) 1 true) 0).2.2 = 1
    cases r <;> simp [Curve.directed, Curve.bendArc_zero, Curve.bendArc_one]
  have h0' : ((cup r).arc 0 1).2.2 = 1 := by
    change (Curve.directed r (Curve.bendArc (1 / 2) 1 true) 1).2.2 = 1
    cases r <;> simp [Curve.directed, Curve.bendArc_zero, Curve.bendArc_one]
  have h2 : ((cup r).width / 2, (0 : ℝ), (0 : ℝ)) ∈
      ({(cup r).arc 0 0, (cup r).arc 0 1} : Set (ℝ × ℝ × ℝ)) := h1 ▸ mem_insert _ _
  rcases h2 with h2 | h2
  · rw [← h2] at h0
    norm_num at h0
  · rw [← mem_singleton_iff.1 h2] at h0'
    norm_num at h0'

/-- A vertical strand that does not pass through the two fixed points is not an oriented
`(1,1)`-tangle: the strand over the point `(1/4, 0)` beside a circle, in the box whose middle
point is `(1/2, 0)`. -/
theorem toTangleB_ne_strandAndCircle (T : OrientedOneOne 1) :
    T.toTangleB ≠ strandAndCircle 1 one_pos := by
  intro h
  have h1 : ((strandAndCircle 1 one_pos).width / 2, (0 : ℝ), (0 : ℝ)) ∈
      (strandAndCircle 1 one_pos).arc 0 '' {0, 1} := by
    rw [← h, image_arc_pair T]
    exact mem_insert _ _
  rw [image_pair, strandAndCircle_arc, strandAndCircle_arc] at h1
  rcases h1 with h1 | h1
  · have := congrArg Prod.fst h1
    norm_num at this
  · have := congrArg Prod.fst (mem_singleton_iff.1 h1)
    norm_num at this

/-- A strand that joins the two fixed points but leaves the vertical line through them at once
is not an oriented `(1,1)`-tangle: near the end points it is not perpendicular to the planes. -/
theorem toTangleB_ne_humpKnot (T : OrientedOneOne 0) : T.toTangleB ≠ humpKnot 1 one_pos := by
  intro h
  obtain ⟨δ, hδ, hδ1, h0, -⟩ := exists_vertical_pieces T
  have h1 := (h0 (min δ (1 / 4)) ⟨le_min hδ.le (by norm_num), min_le_left _ _⟩).1
  rw [h, humpKnot_arc] at h1
  simp only [humpStrand, humpKnot_width] at h1
  have hpos : 0 < Real.sin (2 * Real.pi * min δ (1 / 4)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := lt_min hδ (by norm_num : (0 : ℝ) < 1 / 4)
      positivity
    · have h3 : min δ (1 / 4) ≤ 1 / 4 := min_le_right _ _
      nlinarith [Real.pi_pos]
  linarith

/-- A strand that joins the two fixed points and runs along the vertical line through them in
its second half, but leaves this line at once at its initial point, is not an oriented
`(1,1)`-tangle: the interval is perpendicular to the planes near both end points. -/
theorem toTangleB_ne_slantStartStrand (T : OrientedOneOne 0) :
    T.toTangleB ≠ slantStartStrand := by
  intro h
  obtain ⟨δ, hδ, hδ1, h0, -⟩ := exists_vertical_pieces T
  have h1 := (h0 (min δ (1 / 8)) ⟨le_min hδ.le (by norm_num), min_le_left _ _⟩).1
  rw [h, slantStartStrand_arc] at h1
  have hpos : 0 < slantStartShift (min δ (1 / 8)) :=
    slantStartShift_pos (lt_min hδ (by norm_num))
      ((min_le_right _ _).trans_lt (by norm_num))
  simp only [slantStartStrand_width] at h1
  linarith

/-- A strand between the planes `z = 0` and `z = 2` is not an oriented `(1,1)`-tangle: the slab
lies between `z = 0` and `z = 1`. -/
theorem toTangleB_ne_risingStrand_two (T : OrientedOneOne 0) :
    T.toTangleB ≠ risingStrand 2 two_pos := by
  intro h
  have h1 := T.height_eq
  rw [h] at h1
  norm_num at h1

/-- Every component may be oriented either way: running the interval of an oriented
`(1,1)`-tangle backwards gives an oriented `(1,1)`-tangle with the same circles, in which upward
and downward are exchanged. -/
theorem exists_reversed (T : OrientedOneOne c) :
    ∃ T' : OrientedOneOne c, (∀ t, T'.arc 0 t = T.arc 0 (1 - t)) ∧ T'.circle = T.circle ∧
      T'.upward = !T.upward := by
  have h := T.ends
  obtain ⟨ε, hε, hv⟩ := T.vertical
  refine ⟨⟨T.toTangleB.reverseArcs fun _ => true, T.height_eq, !T.upward, ?_,
    ⟨ε, hε, fun t ht ht' => ?_⟩⟩, fun t => ?_, rfl, rfl⟩
  · cases hu : T.upward
    · rw [hu] at h
      simpa [reverseArcs_arc, and_comm] using h
    · rw [hu] at h
      simpa [reverseArcs_arc, and_comm] using h
  · simp only [reverseArcs_arc, if_true, reverseArcs_width]
    exact hv (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (ht'.symm.imp (fun h' => by linarith) fun h' => by linarith)
  · simp [reverseArcs_arc]

/-- Link with the (1,1)-tangles of the library, whose interval runs from the fixed point of the
bottom plane to the fixed point of the top plane: an oriented `(1,1)`-tangle is one of them
exactly when it is upward. -/
theorem isOneOneTangle_iff (T : OrientedOneOne c) :
    T.toTangleB.IsOneOneTangle ↔ T.upward = true := by
  constructor
  · intro h
    rw [upward_iff, h.2.1]
  · intro h
    exact ⟨T.height_eq, arc_of_upward T h⟩

/-- A list without repetition, in the sense of an irreflexive relation, whose members are
exactly `x` is `[x]`. -/
theorem eq_singleton_of_pairwise {α : Type*} {R : α → α → Prop} (hR : ∀ a, ¬ R a a) {l : List α}
    (hp : l.Pairwise R) (x : α) (hx : ∀ e, e ∈ l ↔ e = x) : l = [x] := by
  match l, hp, hx with
  | [], _, hx => exact absurd ((hx x).2 rfl) (by simp)
  | [a], _, hx => rw [(hx a).1 (by simp)]
  | a :: b :: l', hp, hx =>
    have ha : a = x := (hx a).1 (by simp)
    have hb : b = x := (hx b).1 (by simp)
    have hab : R a b := (List.pairwise_cons.1 hp).1 b (by simp)
    rw [ha, hb] at hab
    exact absurd hab (hR x)

/-- Link with the sign words of the library: an oriented `(1,1)`-tangle has one end point on each
boundary line, and both one-letter words are the sign of the direction of the interval, `-`
(`false`) when it is upward and `+` (`true`) when it is downward. -/
theorem words (T : OrientedOneOne c) :
    T.topWord = [!T.upward] ∧ T.botWord = [!T.upward] := by
  obtain ⟨l, hl, hp, hw, -⟩ := EndWordSanity.topWord_spec T.toTangleB
  obtain ⟨l', hl', hp', hw', -⟩ := EndWordSanity.botWord_spec T.toTangleB
  have hpos := T.height_pos
  have hT := T.height_eq
  have key : ∀ (l : List (Fin 1 × Bool)) (b : Bool),
      l.Pairwise (fun e e' => (T.arc e.1 (if e.2 then 1 else 0)).1 <
        (T.arc e'.1 (if e'.2 then 1 else 0)).1) → (∀ e, e ∈ l ↔ e = (0, b)) → l = [(0, b)] :=
    fun l b hp hx => eq_singleton_of_pairwise
      (R := fun e e' : Fin 1 × Bool => (T.arc e.1 (if e.2 then 1 else 0)).1 <
        (T.arc e'.1 (if e'.2 then 1 else 0)).1) (fun a => lt_irrefl _) hp _ hx
  cases hu : T.upward
  · have h := arc_of_upward_eq_false T hu
    have e1 : l = [(0, false)] := key l false hp fun e => by
      rw [hl]
      obtain ⟨i, b⟩ := e
      obtain rfl : i = 0 := Subsingleton.elim _ _
      cases b
      · simp [h.1, hT]
      · simp [h.2, hT]
    have e2 : l' = [(0, true)] := key l' true hp' fun e => by
      rw [hl']
      obtain ⟨i, b⟩ := e
      obtain rfl : i = 0 := Subsingleton.elim _ _
      cases b
      · simp [h.1]
      · simp [h.2]
    rw [hw, hw', e1, e2]
    exact ⟨rfl, rfl⟩
  · have h := arc_of_upward T hu
    have e1 : l = [(0, true)] := key l true hp fun e => by
      rw [hl]
      obtain ⟨i, b⟩ := e
      obtain rfl : i = 0 := Subsingleton.elim _ _
      cases b
      · simp [h.1, hT]
      · simp [h.2, hT]
    have e2 : l' = [(0, false)] := key l' false hp' fun e => by
      rw [hl']
      obtain ⟨i, b⟩ := e
      obtain rfl : i = 0 := Subsingleton.elim _ _
      cases b
      · simp [h.1]
      · simp [h.2]
    rw [hw, hw', e1, e2]
    exact ⟨rfl, rfl⟩

end TangleB.OrientedOneOneSanity
