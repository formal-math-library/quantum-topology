import Canon.RepresentationTheory.QuantumGroup.SlTwo.Braided.Sanity
import Canon.Diagram.BottomTangleLinkingMatrix.Sanity
import Canon.Topology.Knot.BottomTangle.UniversalInvariant
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Tests for bottom tangle diagrams

## The clasp `C₊`

The clasp is the diagram of two caps whose inner strands cross twice.  The tests read off its two
positive crossings, the strings of its two components, the linking number of the components, and
the two words whose products give the clasp element `Σ S(α) S(β') ⊗ α' β`.
-/

namespace BottomTangleDiagram.CPlusSanity

open FundamentalTangle QuantumSl2 Diagram.Sliced

/-- Value: the clasp has exactly two crossings, both positive. -/
theorem cPlus_crossings : cPlus.crossings = [.positive, .positive] := by decide

/-- Value: the first component, read from its right end, runs under the second crossing, under
the first crossing, and over its cap. -/
theorem cPlus_word_zero :
    cPlus.word 0 = [.crossing 1 1 true, .crossing 0 0 true, .turn true false] := by
  decide +kernel

/-- Value: the second component runs over its cap, then through the first crossing and the
second crossing. -/
theorem cPlus_word_one :
    cPlus.word 1 = [.turn true false, .crossing 0 1 false, .crossing 1 0 false] := by
  decide +kernel

/-- Value: the two components of the clasp hook once around each other: the linking matrix has
zero diagonal and off-diagonal entries `-1`, the linking matrix of a Hopf link. -/
theorem cPlus_linkingMatrix :
    cPlus.linkingMatrix = !![0, -1; -1, 0] := by
  decide +kernel

/-- Non-instance: the clasp is not algebraically split, since its components are linked. -/
theorem not_isDiag_cPlus : ¬ (cPlus.linkingMatrix).IsDiag := fun h => by
  have h01 := h (show (0 : Fin 2) ≠ 1 by decide)
  rw [cPlus_linkingMatrix] at h01
  exact absurd h01 (by decide)

/-- The clasp element: with the first crossing carrying `α ⊗ β = a 0 ⊗ a 1` and the second
`α' ⊗ β' = a 2 ⊗ a 3`, the first component reads `S(α) S(β')` and the second `α' β`, the two
tensor factors of `c = Σ S(α) S(β') ⊗ α' β`. -/
theorem cPlus_word_eval (S : HopfStructure) (a : ℕ → Uh) :
    ((cPlus.word 0).reverse.map (Label.eval S a)).prod =
        (S.antipode (a 0)).unop * (S.antipode (a 3)).unop ∧
      ((cPlus.word 1).reverse.map (Label.eval S a)).prod = a 2 * a 1 := by
  rw [cPlus_word_zero, cPlus_word_one]
  simp [Label.eval]

end BottomTangleDiagram.CPlusSanity

namespace BottomTangleDiagram.Sanity

open FundamentalTangle QuantumSl2 Diagram.Sliced

/-- Example: a single cap is a bottom tangle with one component; its string, read from the right
end, has one turn, from right to left over the maximum, and it is algebraically split and
`0`-framed: its linking matrix is zero. -/
theorem cap_example : ∃ D : BottomTangleDiagram 1, D.rows = [[.localMax]] ∧
    D.word 0 = [.turn true false] ∧ D.linkingMatrix = 0 :=
  ⟨⟨[[.localMax]], by decide, by decide, by decide⟩, rfl, by decide, by decide +kernel⟩

/-- Example: for `n = 0` there is the empty diagram, without rows and without crossings. -/
theorem empty_example : ∃ D : BottomTangleDiagram 0, D.rows = [] ∧ D.crossings = [] :=
  ⟨⟨[], by decide, by decide, by decide⟩, rfl, rfl⟩

/-- Non-example: a cap above a closed circle has the widths and the end points of a bottom
tangle, but no diagram of a bottom tangle has these rows, as the circle is a closed component. -/
theorem circle_not_bottomTangle :
    ¬ ∃ D : BottomTangleDiagram 1, D.rows = [[.localMax], [.localMin], [.localMax]] := by
  rintro ⟨⟨rows, w, e, c⟩, rfl⟩
  revert c
  decide

/-- Non-example: two caps with one crossing between them join the end points `1, 3` and `2, 4`,
so no diagram of a bottom tangle has these rows. -/
theorem crossedCaps_not_bottomTangle : ¬ ∃ D : BottomTangleDiagram 2,
    D.rows = [[.localMax, .localMax], [.vertical, .positive, .vertical]] := by
  rintro ⟨⟨rows, w, e, c⟩, rfl⟩
  revert e
  decide

/-- Value: a cap with a positive crossing below it is a component of framing `-1`: the crossing
is met first upwards and then downwards, so that the two directions differ, and the maximum is
crossed from left to right. -/
theorem kink_example : ∃ D : BottomTangleDiagram 1, D.rows = [[.localMax], [.positive]] ∧
    D.word 0 = [.crossing 0 0 true, .turn true true, .crossing 0 1 false] ∧
    D.linkingMatrix = !![-1] :=
  ⟨⟨[[.localMax], [.positive]], by decide, by decide, by decide⟩, rfl, by decide,
    by decide +kernel⟩

/-- Value: opposite crossings under a cap cancel in the framing, so the diagram is algebraically
split and `0`-framed although it has crossings. -/
theorem cancelledKink_example : ∃ D : BottomTangleDiagram 1,
    D.rows = [[.localMax], [.positive], [.negative]] ∧
    D.crossings = [.positive, .negative] ∧ D.linkingMatrix = 0 :=
  ⟨⟨[[.localMax], [.positive], [.negative]], by decide, by decide, by decide⟩, rfl, by decide,
    by decide +kernel⟩

/-- Value: two crossings in one row are numbered from left to right, so the second component of
two kinked caps meets the crossing number `1`; the linking matrix is diagonal with framings
`-1` and `1`. -/
theorem twoKinks_example : ∃ D : BottomTangleDiagram 2,
    D.rows = [[.localMax, .localMax], [.positive, .negative]] ∧
    D.word 1 = [.crossing 1 0 true, .turn true true, .crossing 1 1 false] ∧
    D.linkingMatrix = !![-1, 0; 0, 1] :=
  ⟨⟨[[.localMax, .localMax], [.positive, .negative]], by decide, by decide, by decide⟩, rfl,
    by decide +kernel,
    by decide +kernel⟩

/-- Value: a snake that goes over a maximum, under a minimum and over a maximum, each time from
right to left, gets the trivial label at all three turns. -/
theorem snake_example : ∃ D : BottomTangleDiagram 1,
    D.rows = [[.localMax], [.vertical, .vertical, .localMax], [.vertical, .localMin, .vertical]] ∧
    D.word 0 = [.turn true false, .turn false false, .turn true false] :=
  ⟨⟨[[.localMax], [.vertical, .vertical, .localMax], [.vertical, .localMin, .vertical]], by decide,
    by decide +kernel, by decide +kernel⟩, rfl, by decide +kernel⟩

/-- Value: the mirror image of the clasp has linking number `1`. -/
theorem mirrorClasp_example : ∃ D : BottomTangleDiagram 2,
    D.rows = [[.localMax, .localMax], [.vertical, .negative, .vertical],
      [.vertical, .negative, .vertical]] ∧
    D.linkingMatrix = !![0, 1; 1, 0] :=
  ⟨⟨[[.localMax, .localMax], [.vertical, .negative, .vertical],
    [.vertical, .negative, .vertical]], by decide, by decide +kernel, by decide +kernel⟩, rfl,
    by decide +kernel⟩

/-- Value: the second cap is pulled out from inside the first, so the two components cross at two
pieces of the same type, once with both strands directed upwards and once with opposite
directions.  The contributions cancel: the tangle is algebraically split and `0`-framed although
its components cross; with opposite types of pieces the linking number is `1`. -/
theorem sameDirection_example :
    (∃ D : BottomTangleDiagram 2,
      D.rows = [[.localMax], [.vertical, .localMax, .vertical], [.vertical, .vertical, .positive],
        [.vertical, .positive, .vertical]] ∧
      D.crossings = [.positive, .positive] ∧ D.linkingMatrix = 0) ∧
    ∃ D : BottomTangleDiagram 2,
      D.rows = [[.localMax], [.vertical, .localMax, .vertical], [.vertical, .vertical, .positive],
        [.vertical, .negative, .vertical]] ∧
      D.linkingMatrix = !![0, 1; 1, 0] :=
  ⟨⟨⟨[[.localMax], [.vertical, .localMax, .vertical], [.vertical, .vertical, .positive],
      [.vertical, .positive, .vertical]], by decide, by decide +kernel, by decide +kernel⟩, rfl,
      by decide, by decide +kernel⟩,
    ⟨⟨[[.localMax], [.vertical, .localMax, .vertical], [.vertical, .vertical, .positive],
      [.vertical, .negative, .vertical]], by decide, by decide +kernel, by decide +kernel⟩, rfl,
      by decide +kernel⟩⟩

/-- The pieces with two strands in and two out are the positive and the negative crossing alone:
there is no crossing without over and under strand. -/
theorem eq_positive_or_negative (t : FundamentalTangle) (h : t.arity = (2, 2)) :
    t = .positive ∨ t = .negative := by
  cases t <;> simp_all [arity]

/-- The events that get a label: apart from the crossings there are the four oriented extrema,
a maximum or a minimum passed rightwards or leftwards, and nothing for a vertical strand. -/
theorem label_events (l : Label) :
    (∃ c s up, l = .crossing c s up) ∨
      l ∈ [.turn true true, .turn true false, .turn false true, .turn false false] := by
  rcases l with ⟨c, s, up⟩ | ⟨m, r⟩
  · exact Or.inl ⟨c, s, up, rfl⟩
  · exact Or.inr (by cases m <;> cases r <;> simp)

/-- The rule for the turns: nothing at a turn from right to left, `κ` at a minimum and `S(κ)` at a
maximum taken from left to right; a crossing gives `S` of its leg on a strand directed upwards
and the leg itself on a strand directed downwards. -/
theorem label_eval (S : HopfStructure) (a : ℕ → Uh) (m : Bool) (c : ℕ) :
    Label.eval S a (.turn m false) = 1 ∧
      Label.eval S a (.turn false true) = S.ribbonGrouplike ∧
      Label.eval S a (.turn true true) = (S.antipode S.ribbonGrouplike).unop ∧
      Label.eval S a (.crossing c 1 false) = a (2 * c + 1) ∧
      Label.eval S a (.crossing c 0 true) = (S.antipode (a (2 * c))).unop :=
  ⟨by cases m <;> rfl, rfl, rfl, rfl, rfl⟩

/-- The numbers of end points of the five pieces, on top and at the bottom. -/
theorem arity_table :
    FundamentalTangle.vertical.arity = (1, 1) ∧ FundamentalTangle.positive.arity = (2, 2) ∧
      FundamentalTangle.negative.arity = (2, 2) ∧ FundamentalTangle.localMin.arity = (2, 0) ∧
      FundamentalTangle.localMax.arity = (0, 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Property: the pieces have the end points of the elementary pieces of sliced diagrams. -/
theorem arity_eq_ends (t : FundamentalTangle) :
    t.arity = ((toElementary t).ends true, (toElementary t).ends false) := by
  cases t <;> rfl

/-- Agreement with sliced diagrams: the clasp is drawn by a sliced diagram of a bottom tangle. -/
theorem cPlus_sliced : Diagram.Sliced.IsBottomTangle cPlus.slicedWord 2 := by decide +kernel

/-- Agreement with sliced diagrams: the rows refused here are refused there. -/
theorem refused_sliced :
    ¬ Diagram.Sliced.IsBottomTangle
        ([[.localMax], [.localMin], [.localMax]].map (List.map toElementary)) 1 ∧
      ¬ Diagram.Sliced.IsBottomTangle
        ([[.localMax, .localMax], [.vertical, .positive, .vertical]].map
          (List.map toElementary)) 2 := by
  decide +kernel


open scoped Manifold ContDiff in
/-- Agreement with the closure: every framed link of the `3`-sphere which is the closure of the
clasp has the linking matrix of the clasp as its linking matrix, and there is one. -/
theorem cPlus_closure :
    (∃ K, Diagram.Sliced.IsClosureLink cPlus.slicedWord 2 K) ∧
      ∀ K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
        Diagram.Sliced.IsClosureLink cPlus.slicedWord 2 K →
          K.toLink.linkingMatrix K.framing = cPlus.linkingMatrix := by
  have hw : cPlus.slicedWord = Diagram.Sliced.BottomWord.clasp := by decide
  obtain ⟨h₁, h₂⟩ := BottomTangleLinkingMatrixSanity.linkingMatrix_closure_clasp
  rw [linkingMatrix, hw]
  exact ⟨⟨_, h₁⟩, h₂⟩

open scoped Manifold ContDiff in
/-- Agreement with the closure: the entries on the diagonal are the framings of the components of
every closure, for every diagram. -/
theorem framing_closure {n : ℕ} (D : BottomTangleDiagram n)
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Diagram.Sliced.IsClosureLink D.slicedWord n K) (i : Fin n) :
    K.framing i = D.linkingMatrix i i :=
  BottomTangleLinkingMatrixSanity.framing_closure h i

/-- Property: the linking matrix of every diagram is symmetric. -/
theorem linkingMatrix_isSymm {n : ℕ} (D : BottomTangleDiagram n) : D.linkingMatrix.IsSymm :=
  BottomTangleLinkingMatrixSanity.isSymm_bottomTangleLinkingMatrix _ _

open PowerSeries in
/-- Property: a cap alone, which is the trivial bottom tangle, reads the unit. -/
theorem cap_eval (S : HopfStructure) (a : ℕ → Uh) : ∃ D : BottomTangleDiagram 1,
    D.rows = [[.localMax]] ∧ ((D.word 0).reverse.map (Label.eval S a)).prod = 1 :=
  ⟨⟨[[.localMax]], by decide, by decide, by decide⟩, rfl, by
    simp [word, traceComponent, traceString, locate, arity, Label.eval]⟩

open PowerSeries in
/-- Property: a wiggle, which passes rightwards over a maximum and then under a minimum, can be
pulled straight, so what it reads must be `1`: the two elements at its turns cancel (checked here
modulo `h²`, where `κ ≡ K⁻¹`). -/
theorem wiggle_eval (S : HopfStructure) (a : ℕ → Uh) : ∃ D : BottomTangleDiagram 1,
    D.rows = [[.localMax], [.vertical, .localMax, .vertical],
      [.vertical, .vertical, .localMin]] ∧
    D.word 0 = [.turn true true, .turn false true, .turn true false] ∧
    ∃ z : Uh, ((D.word 0).reverse.map (Label.eval S a)).prod = 1 + (X ^ 2 : ℚ⟦X⟧) • z := by
  refine ⟨⟨[[.localMax], [.vertical, .localMax, .vertical], [.vertical, .vertical, .localMin]],
    by decide, by decide +kernel, by decide +kernel⟩, rfl, by decide +kernel, ?_⟩
  rw [show word ⟨[[.localMax], [.vertical, .localMax, .vertical],
      [.vertical, .vertical, .localMin]], _, _, _⟩ (0 : Fin 1) =
    [.turn true true, .turn false true, .turn true false] by decide +kernel]
  obtain ⟨k, hk⟩ := SlTwoBraided.Sanity.ribbonGrouplike_eq_Kinv_modSq S
  obtain ⟨z, hz⟩ := SlTwoBraided.Sanity.Kinv_expand (0 : Fin 1)
  have hg : S.ribbonGrouplike = 1 + (X : ℚ⟦X⟧) • ((C (-1 / 2 : ℚ) : ℚ⟦X⟧) • gen 0 .H) +
      (X ^ 2 : ℚ⟦X⟧) • (z + k) := by rw [hk, hz, smul_add, ← add_assoc]
  have hS : (S.antipode S.ribbonGrouplike).unop = 1 + (X : ℚ⟦X⟧) •
      ((C (-1 / 2 : ℚ) : ℚ⟦X⟧) • -gen 0 .H) +
      (X ^ 2 : ℚ⟦X⟧) • (S.antipode (z + k)).unop := by
    rw [hg]
    simp only [map_add, map_one, map_smul, S.antipode_H, MulOpposite.unop_add,
      MulOpposite.unop_one, MulOpposite.unop_smul, MulOpposite.unop_op]
  obtain ⟨w, hw⟩ := SlTwoBraided.Sanity.mul_expand (1 : Uh)
    ((C (-1 / 2 : ℚ) : ℚ⟦X⟧) • gen 0 .H) (z + k)
    1 ((C (-1 / 2 : ℚ) : ℚ⟦X⟧) • -gen 0 .H) (S.antipode (z + k)).unop
  refine ⟨w, ?_⟩
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, Label.eval, if_true, if_false,
    Bool.false_eq_true, mul_one, one_mul]
  rw [hS, hg, hw]
  simp

open PowerSeries in
/-- Property: what the two turns of a wiggle read cancels, so a wiggle reads `1` modulo `h²`, as
the straight strand does, and the label of a turn must tell a maximum from a minimum. -/
theorem wiggle_cancels (S : HopfStructure) (a : ℕ → Uh) (D : BottomTangleDiagram 1)
    (hD : D.rows = [[.localMax], [.vertical, .localMax, .vertical],
      [.vertical, .vertical, .localMin]]) :
    ∃ z : Uh, ((D.word 0).reverse.map (Label.eval S a)).prod = 1 + (X ^ 2 : ℚ⟦X⟧) • z := by
  obtain ⟨D', hD', -, z, hz⟩ := wiggle_eval S a
  refine ⟨z, ?_⟩
  have h : D.word 0 = D'.word 0 := by simp only [word, hD, hD']
  rw [h, hz]

/-- There are two different crossings. -/
theorem exists_two_crossings : ∃ t u : FundamentalTangle,
    t ≠ u ∧ t.arity = (2, 2) ∧ u.arity = (2, 2) :=
  ⟨.positive, .negative, by decide, rfl, rfl⟩

end BottomTangleDiagram.Sanity
