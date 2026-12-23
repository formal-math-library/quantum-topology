import Canon.WFoam.ArrowOperation
import Canon.Lemmas.WFoam.ArrowOperationSame
import Canon.Lemmas.WFoam.RelSpan.Stable
import Canon.Lemmas.WFoam.TailCapUnzip
import Mathlib.Tactic

/-!
# Tests for the operations on arrow diagrams on foam skeleta

The values of the operations on concrete arrow diagrams: the diagram that a wiring gives, the
signs of the orientation switch and of wenjugation, the sums of `2 ^ m` diagrams of the
unzips, the diagrams that a deletion sends to zero and those from which it removes a strand,
and the switch and the deletion of a closed component. The operations are linear in every entry,
vanish where the operation is not defined, and on skeleta they are the operations on skeleta of
the same name. Wenjugation is that of the spaces of arrow diagrams: it sends every combination
of relations to a combination of relations, which the rule that counts the arrow tails on one
edge only does not. The operations do not depend on the encoding of an arrow diagram by a
`WFoamB.Diagram Unit`: the numbers of the arrows, the order of the edges, the order of the closed
components and the points from which these are read.
-/

namespace WFoamB.ArrowOperationSanity

open Diagram

/-! ### The arrow diagrams and the wiring diagrams of the tests -/
/-- Two strands and one arrow from the first to the second. -/
def arrow : Diagram Unit :=
  crossing ()

/-- One strand with one arrow, whose tail comes before its head. -/
def kink : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.tangle 1)] [] [()]

/-- Three strands, from the ends `0`, `1`, `2` to the ends `3`, `4`, `5`, with an arrow from
the first to the second and an arrow from the second to the third. -/
def chain : Diagram Unit :=
  Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
    (End.tangle 1, [Mark.under 0, Mark.over 1], End.tangle 4),
    (End.tangle 2, [Mark.under 1], End.tangle 5)] [] [(), ()]

/-- A vertex of type `t` at which the outer and the inner edge come in from the ends `0` and
`1`, joined by its stem, with the word `x`, to a vertex of type `t'` from which the inner and
the outer edge leave to the ends `2` and `3`; beside them a strand with the word `y` from the
end `4` to the end `5`; `n` arrows. -/
def stemArrows (t t' : Bool) (x y : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 6 [t, t'] 0 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, x, End.leg 1 0), (End.leg 1 1, [], End.tangle 2),
    (End.leg 1 2, [], End.tangle 3), (End.tangle 4, y, End.tangle 5)] [] (List.replicate n ())

/-- A vertex at which the outer and the inner edge come in from the ends `0` and `1`, whose
stem, with the word `x`, runs to a cap; beside it a strand with the word `y` from the end `2`
to the end `3`; `n` arrows. -/
def cappedArrows (x y : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 4 [true] 1 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, x, End.cap 0), (End.tangle 2, y, End.tangle 3)] [] (List.replicate n ())

/-- The diagram `cappedArrows` with the three edges at its vertex in the other direction. -/
def cappedArrowsRev (x y : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 4 [true] 1 [(End.leg 0 2, [], End.tangle 0), (End.leg 0 1, [], End.tangle 1),
    (End.cap 0, x, End.leg 0 0), (End.tangle 2, y, End.tangle 3)] [] (List.replicate n ())

/-- The shape of the diagram `stemArrows true false x y n` after the unzip of its stem: the
copy of the stem between the outer edges, from the end `0` to the end `3`, with the word `a`,
the copy between the inner edges, from the end `1` to the end `2`, with the word `b`, and the
strand from the end `4` to the end `5` with the word `y`; `n` arrows. -/
def unzipped (a b y : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 6 [] 0 [(End.tangle 0, a, End.tangle 3), (End.tangle 1, b, End.tangle 2),
    (End.tangle 4, y, End.tangle 5)] [] (List.replicate n ())

/-- The shape of the diagram `cappedArrowsRev x y n` after the unzip of its capped stem: the
copy of the stem that continues into the outer edge, from a new cap to the end `0`, with the
word `a`, the copy that continues into the inner edge, from the old cap to the end `1`, with
the word `b`, and the strand from the end `2` to the end `3` with the word `y`; `n` arrows. -/
def discUnzippedRev (a b y : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 4 [] 2 [(End.cap 1, a, End.tangle 0), (End.cap 0, b, End.tangle 1),
    (End.tangle 2, y, End.tangle 3)] [] (List.replicate n ())

/-- Two tangles on two strands, one after the other with a twist between them. -/
def stack : WiringDiagram [[false, false, true, true], [false, false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 10, 11, 0, 1, 9, 8, 7, 6, 2, 3] 0 (by decide)

/-- A tangle on two strands followed by a strand and by a capped end. -/
def capWen : WiringDiagram [[false, false, true, true], [false, true], [false]]
    [false, false, true] :=
  WiringDiagram.ofList [3, 4, 8, 0, 1, 7, 9, 5, 2, 6] 0 (by decide)

/-- All these are valid arrow diagrams; an arrow with two tails and no head is not one. -/
theorem valid_examples :
    arrow.Valid ∧ kink.Valid ∧ chain.Valid ∧
    (stemArrows true false [Mark.over 0] [Mark.under 0] 1).Valid ∧
    (cappedArrows [Mark.over 0] [Mark.under 0] 1).Valid ∧
    (cappedArrowsRev [Mark.over 0] [Mark.under 0] 1).Valid ∧
    ¬ (stemArrows true false [Mark.over 0] [Mark.over 0] 1).Valid := by
  decide

/-! ### The operations on formal combinations -/

/-- One diagram is the formal sum with one term and the sign `1`. -/
theorem single_one (K : Type*) [Field K] (D : Diagram Unit) :
    Finsupp.single D (1 : K) = ArrowRel.formalSum K [(1, D)] := by
  simp [ArrowRel.formalSum]

/-- Minus one diagram is the formal sum with one term and the sign `-1`. -/
theorem single_neg_one (K : Type*) [Field K] (D : Diagram Unit) :
    Finsupp.single D (-1 : K) = ArrowRel.formalSum K [(-1, D)] := by
  simp [ArrowRel.formalSum]

/-- The sum of two formal sums is the formal sum of the two lists of terms together. -/
theorem formalSum_add (K : Type*) [Field K] (ts ts' : List (ℤ × Diagram Unit)) :
    ArrowRel.formalSum K ts + ArrowRel.formalSum K ts' = ArrowRel.formalSum K (ts ++ ts') := by
  simp [ArrowRel.formalSum]

/-- The extension of a rule takes, on a list of arrow diagrams, the value of the rule. -/
theorem extend_single (K : Type*) [Field K] (f : List (Diagram Unit) → (Diagram Unit →₀ K))
    (l : List (Diagram Unit)) :
    ArrowOp.extend K f (l.map fun d => Finsupp.single d 1) = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons d l ih =>
    rw [List.map_cons, ArrowOp.extend, Finsupp.sum_single_index (by simp), one_smul, ih]

/-- On arrow diagrams an operation takes the signed sum of its terms, and `0` where it is not
defined. -/
theorem arrowOperation_single (K : Type*) [Field K] (o : DiagramOp) (l : List (Diagram Unit)) :
    arrowOperation K (Sum.inl o) (l.map fun d => Finsupp.single d 1) =
      ((arrowTerms o l).map (ArrowRel.formalSum K)).getD 0 :=
  extend_single K _ l

/-- On arrow diagrams on which an operation is defined, its value is the signed sum of the
terms. -/
theorem arrowOperation_terms (K : Type*) [Field K] (o : DiagramOp) (l : List (Diagram Unit))
    (ts : List (ℤ × Diagram Unit)) (h : arrowTerms o l = some ts) :
    arrowOperation K (Sum.inl o) (l.map fun d => Finsupp.single d 1) = ArrowRel.formalSum K ts := by
  rw [arrowOperation_single, h]
  rfl

/-- On arrow diagrams on which an operation is not defined, its value is zero. -/
theorem arrowOperation_none (K : Type*) [Field K] (o : DiagramOp) (l : List (Diagram Unit))
    (h : arrowTerms o l = none) :
    arrowOperation K (Sum.inl o) (l.map fun d => Finsupp.single d 1) = 0 := by
  rw [arrowOperation_single, h]
  rfl

/-- The extension of a rule is additive in every entry. -/
theorem extend_add (K : Type*) [Field K] (f : List (Diagram Unit) → (Diagram Unit →₀ K))
    (pre post : List (Diagram Unit →₀ K)) (x y : Diagram Unit →₀ K) :
    ArrowOp.extend K f (pre ++ (x + y) :: post) =
      ArrowOp.extend K f (pre ++ x :: post) + ArrowOp.extend K f (pre ++ y :: post) := by
  induction pre generalizing f with
  | nil =>
    simp only [List.nil_append, ArrowOp.extend]
    exact Finsupp.sum_add_index' (by simp) (by intro d a b; rw [add_smul])
  | cons z pre ih =>
    simp only [List.cons_append, ArrowOp.extend, ih, smul_add]
    exact Finsupp.sum_add

/-- The extension of a rule is homogeneous in every entry. -/
theorem extend_smul (K : Type*) [Field K] (f : List (Diagram Unit) → (Diagram Unit →₀ K))
    (pre post : List (Diagram Unit →₀ K)) (c : K) (x : Diagram Unit →₀ K) :
    ArrowOp.extend K f (pre ++ (c • x) :: post) =
      c • ArrowOp.extend K f (pre ++ x :: post) := by
  induction pre generalizing f with
  | nil =>
    simp only [List.nil_append, ArrowOp.extend]
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
    simp only [smul_smul, smul_eq_mul]
  | cons z pre ih =>
    simp only [List.cons_append, ArrowOp.extend, ih, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun d _ => ?_
    rw [smul_comm]

/-- Every operation is additive in every entry. -/
theorem arrowOperation_add (K : Type*) [Field K] (o : DiagramOp ⊕ ArrowOp.LoopOp)
    (pre post : List (Diagram Unit →₀ K)) (x y : Diagram Unit →₀ K) :
    arrowOperation K o (pre ++ (x + y) :: post) =
      arrowOperation K o (pre ++ x :: post) + arrowOperation K o (pre ++ y :: post) :=
  extend_add K _ pre post x y

/-- Every operation is homogeneous in every entry. -/
theorem arrowOperation_smul (K : Type*) [Field K] (o : DiagramOp ⊕ ArrowOp.LoopOp)
    (pre post : List (Diagram Unit →₀ K)) (c : K) (x : Diagram Unit →₀ K) :
    arrowOperation K o (pre ++ (c • x) :: post) = c • arrowOperation K o (pre ++ x :: post) :=
  extend_smul K _ pre post c x

/-- The value of an operation on a multiple of one arrow diagram. -/
theorem arrowOperation_single_smul (K : Type*) [Field K] (o : DiagramOp ⊕ ArrowOp.LoopOp)
    (c : K) (d : Diagram Unit) :
    arrowOperation K o [Finsupp.single d c] = c • arrowOperation K o [Finsupp.single d 1] := by
  have h := arrowOperation_smul K o [] [] c (Finsupp.single d 1)
  rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h

/-- A wiring diagram with two inputs is linear in each: here on the sum of two combinations
in the first entry and a multiple in the second. -/
theorem wire_bilinear (K : Type*) [Field K] (x y z : Diagram Unit →₀ K) (c : K) :
    arrowOperation K (Sum.inl (DiagramOp.wire stack)) [x + y, c • z] =
      c • arrowOperation K (Sum.inl (DiagramOp.wire stack)) [x, z] +
        c • arrowOperation K (Sum.inl (DiagramOp.wire stack)) [y, z] := by
  have h1 := arrowOperation_smul K (Sum.inl (DiagramOp.wire stack)) [x + y] [] c z
  have h2 := arrowOperation_add K (Sum.inl (DiagramOp.wire stack)) [] [z] x y
  simp only [List.nil_append, List.cons_append] at h1 h2
  rw [h1, h2, smul_add]

/-! ### The values on arrow diagrams -/

/-- A wiring diagram keeps the arrows and gives one diagram, without sign: two arrows wired one
after the other with a twist between them; an arrow, a wen and a cap wired together. -/
theorem wire_values :
    arrowOperation ℚ (Sum.inl (DiagramOp.wire stack))
        [Finsupp.single arrow 1, Finsupp.single arrow 1] =
      Finsupp.single (Diagram.mk 4 [] 0
        [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 3),
        (End.tangle 1, [Mark.under 0, Mark.over 1], End.tangle 2)] [] [(), ()]) 1 ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.wire capWen))
        [Finsupp.single arrow 1, Finsupp.single wen 1, Finsupp.single cap 1] =
      Finsupp.single (Diagram.mk 3 [] 1
        [(End.tangle 0, [Mark.over 0, Mark.wen], End.tangle 2),
        (End.tangle 1, [Mark.under 0], End.cap 0)] [] [()]) 1 := by
  refine ⟨?_, ?_⟩
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [arrow, arrow] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [arrow, wen, cap] _ (by decide)

/-- The orientation switch reverses the edge, with the sign `-1` for each arrow end on it: `-1`
for the strand with the tail of the one arrow and for the strand with its head, `1` for the
strand of the kink, which carries both and on which head and tail change their order. -/
theorem switch_values :
    arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 0))) [Finsupp.single arrow 1] =
      Finsupp.single (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()]) (-1) ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 3))) [Finsupp.single arrow 1] =
      Finsupp.single (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 2),
        (End.tangle 3, [Mark.under 0], End.tangle 1)] [] [()]) (-1) ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 0))) [Finsupp.single kink 1] =
      Finsupp.single (Diagram.mk 2 [] 0
        [(End.tangle 1, [Mark.under 0, Mark.over 0], End.tangle 0)] [] [()]) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [arrow] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [arrow] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [kink] _ (by decide)

/-- The orientation switch of the middle strand of the chain, which carries a head and a tail,
has the sign `1`; a wen on the edge is not counted. -/
theorem switch_chain :
    arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 1))) [Finsupp.single chain 1] =
      Finsupp.single (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
        (End.tangle 4, [Mark.over 1, Mark.under 0], End.tangle 1),
        (End.tangle 2, [Mark.under 1], End.tangle 5)] [] [(), ()]) 1 ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 0))) [Finsupp.single wen 1] =
      Finsupp.single (Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.wen], End.tangle 0)] [] []) 1 := by
  refine ⟨?_, ?_⟩
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [chain] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [wen] _ (by decide)

/-- The unzip of the stem between two vertices, with the tail of an arrow on the stem: the
value is the sum of two diagrams, the tail on the copy between the inner edges, and the tail
on the copy between the outer edges. -/
theorem unzip_values :
    arrowOperation ℚ (Sum.inl (DiagramOp.unzip (End.leg 0 0)))
        [Finsupp.single (stemArrows true false [Mark.over 0] [Mark.under 0] 1) 1] =
      Finsupp.single (Diagram.mk 6 [] 0 [(End.tangle 0, [], End.tangle 3),
        (End.tangle 1, [Mark.over 0], End.tangle 2),
        (End.tangle 4, [Mark.under 0], End.tangle 5)] [] [()]) 1 +
        Finsupp.single (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
          (End.tangle 1, [], End.tangle 2),
          (End.tangle 4, [Mark.under 0], End.tangle 5)] [] [()]) 1 := by
  conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
  exact arrowOperation_terms ℚ _ [stemArrows true false [Mark.over 0] [Mark.under 0] 1]
    _ (by decide)

/-- With no arrow end on the stem the value of the unzip is one diagram; the stem may be named
by either of its ends. -/
theorem unzip_stem_ends :
    arrowOperation ℚ (Sum.inl (DiagramOp.unzip (End.leg 0 0)))
        [Finsupp.single (stemArrows true false [] [Mark.over 0, Mark.under 0] 1) 1] =
      Finsupp.single (Diagram.mk 6 [] 0 [(End.tangle 0, [], End.tangle 3),
        (End.tangle 1, [], End.tangle 2),
        (End.tangle 4, [Mark.over 0, Mark.under 0], End.tangle 5)] [] [()]) 1 ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.unzip (End.leg 1 0)))
        [Finsupp.single (stemArrows true false [Mark.over 0] [Mark.under 0] 1) 1] =
      arrowOperation ℚ (Sum.inl (DiagramOp.unzip (End.leg 0 0)))
          [Finsupp.single (stemArrows true false [Mark.over 0] [Mark.under 0] 1) 1] := by
  refine ⟨?_, ?_⟩
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [stemArrows true false [] [Mark.over 0, Mark.under 0] 1]
      _ (by decide)
  · exact (arrowOperation_terms ℚ _ [stemArrows true false [Mark.over 0] [Mark.under 0] 1]
      _ (by decide)).trans
      (arrowOperation_terms ℚ _ [stemArrows true false [Mark.over 0] [Mark.under 0] 1]
        ((arrowTerms (DiagramOp.unzip (End.leg 1 0))
        [stemArrows true false [Mark.over 0] [Mark.under 0] 1]).getD []) (by decide)).symm

/-- With both ends of an arrow on the stem the value of the unzip is the sum of four diagrams,
and two ends lifted to one copy keep their order. -/
theorem unzip_both_ends :
    arrowOperation ℚ (Sum.inl (DiagramOp.unzip (End.leg 0 0)))
        [Finsupp.single (stemArrows true false [Mark.over 0, Mark.under 0] [] 1) 1] =
      Finsupp.single (unzipped [] [Mark.over 0, Mark.under 0] [] 1) 1 +
        Finsupp.single (unzipped [Mark.over 0] [Mark.under 0] [] 1) 1 +
        Finsupp.single (unzipped [Mark.under 0] [Mark.over 0] [] 1) 1 +
        Finsupp.single (unzipped [Mark.over 0, Mark.under 0] [] [] 1) 1 := by
  conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
  exact arrowOperation_terms ℚ _ [stemArrows true false [Mark.over 0, Mark.under 0] [] 1]
    _ (by decide)

/-- The unzip of a capped stem follows the same rule. With the tail of an arrow on the stem
the value is the sum of two diagrams, the tail on the capped copy of the inner edge and on
that of the outer edge, whether the edge is named by its cap or by its end at the vertex. -/
theorem discUnzip_values :
    arrowOperation ℚ (Sum.inl (DiagramOp.discUnzip (End.cap 0)))
        [Finsupp.single (cappedArrows [Mark.over 0] [Mark.under 0] 1) 1] =
      Finsupp.single (Diagram.mk 4 [] 2 [(End.tangle 0, [], End.cap 1),
        (End.tangle 1, [Mark.over 0], End.cap 0),
        (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()]) 1 +
        Finsupp.single (Diagram.mk 4 [] 2 [(End.tangle 0, [Mark.over 0], End.cap 1),
          (End.tangle 1, [], End.cap 0),
          (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()]) 1 ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.discUnzip (End.leg 0 0)))
        [Finsupp.single (cappedArrows [Mark.over 0] [Mark.under 0] 1) 1] =
      arrowOperation ℚ (Sum.inl (DiagramOp.discUnzip (End.cap 0)))
          [Finsupp.single (cappedArrows [Mark.over 0] [Mark.under 0] 1) 1] := by
  refine ⟨?_, ?_⟩
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [cappedArrows [Mark.over 0] [Mark.under 0] 1] _ (by decide)
  · exact (arrowOperation_terms ℚ _ [cappedArrows [Mark.over 0] [Mark.under 0] 1]
      _ (by decide)).trans
      (arrowOperation_terms ℚ _ [cappedArrows [Mark.over 0] [Mark.under 0] 1]
        ((arrowTerms (DiagramOp.discUnzip (End.leg 0 0))
        [cappedArrows [Mark.over 0] [Mark.under 0] 1]).getD []) (by decide)).symm

/-- The unzip of a capped stem in the other direction of the three edges at the vertex: the
sum of two diagrams again, the tail on either copy. -/
theorem discUnzip_reversed :
    arrowOperation ℚ (Sum.inl (DiagramOp.discUnzip (End.cap 0)))
        [Finsupp.single (cappedArrowsRev [Mark.over 0] [Mark.under 0] 1) 1] =
      Finsupp.single (Diagram.mk 4 [] 2 [(End.cap 1, [], End.tangle 0),
        (End.cap 0, [Mark.over 0], End.tangle 1),
        (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()]) 1 +
        Finsupp.single (Diagram.mk 4 [] 2 [(End.cap 1, [Mark.over 0], End.tangle 0),
          (End.cap 0, [], End.tangle 1),
          (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()]) 1 := by
  conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
  exact arrowOperation_terms ℚ _ [cappedArrowsRev [Mark.over 0] [Mark.under 0] 1]
    _ (by decide)

/-- With no arrow end on the capped stem the value of the unzip is one diagram. -/
theorem discUnzip_no_end :
    arrowOperation ℚ (Sum.inl (DiagramOp.discUnzip (End.cap 0)))
        [Finsupp.single (cappedArrows [] [Mark.over 0, Mark.under 0] 1) 1] =
      Finsupp.single (Diagram.mk 4 [] 2 [(End.tangle 0, [], End.cap 1),
        (End.tangle 1, [], End.cap 0),
        (End.tangle 2, [Mark.over 0, Mark.under 0], End.tangle 3)] [] [()]) 1 := by
  conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
  exact arrowOperation_terms ℚ _ [cappedArrows [] [Mark.over 0, Mark.under 0] 1]
    _ (by decide)

/-- With both ends of an arrow on a stem that runs from the cap, the value of the unzip is the
sum of four diagrams, and two ends lifted to one copy keep their order. -/
theorem discUnzip_both_ends :
    arrowOperation ℚ (Sum.inl (DiagramOp.discUnzip (End.cap 0)))
        [Finsupp.single (cappedArrowsRev [Mark.over 0, Mark.under 0] [] 1) 1] =
      Finsupp.single (discUnzippedRev [] [Mark.over 0, Mark.under 0] [] 1) 1 +
        Finsupp.single (discUnzippedRev [Mark.over 0] [Mark.under 0] [] 1) 1 +
        Finsupp.single (discUnzippedRev [Mark.under 0] [Mark.over 0] [] 1) 1 +
        Finsupp.single (discUnzippedRev [Mark.over 0, Mark.under 0] [] [] 1) 1 := by
  conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
  exact arrowOperation_terms ℚ _ [cappedArrowsRev [Mark.over 0, Mark.under 0] [] 1]
    _ (by decide)

/-- The deletion of a long strand sends a diagram with an arrow end on the strand to zero. -/
theorem delete_values :
    arrowOperation ℚ (Sum.inl (DiagramOp.delete (End.tangle 0))) [Finsupp.single chain 1] =
      0 ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.delete (End.tangle 4)))
        [Finsupp.single (stemArrows true false [Mark.over 0] [Mark.under 0] 1) 1] =
      0 := by
  refine ⟨?_, ?_⟩
  · exact arrowOperation_terms ℚ _ [chain] [] (by decide)
  · exact arrowOperation_terms ℚ _ [stemArrows true false [Mark.over 0] [Mark.under 0] 1]
      [] (by decide)

/-- The deletion of a long strand without arrow ends gives the diagram without the strand, also
when the strand carries a wen. -/
theorem delete_strand :
    arrowOperation ℚ (Sum.inl (DiagramOp.delete (End.tangle 4)))
        [Finsupp.single (stemArrows true false [Mark.over 0, Mark.under 0] [] 1) 1] =
      Finsupp.single (Diagram.mk 4 [true, false] 0 [(End.tangle 0, [], End.leg 0 2),
        (End.tangle 1, [], End.leg 0 1),
        (End.leg 0 0, [Mark.over 0, Mark.under 0], End.leg 1 0),
        (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3)] [] [()]) 1 ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.delete (End.tangle 5)))
        [Finsupp.single (stemArrows true false [Mark.over 0, Mark.under 0] [Mark.wen] 1) 1] =
      arrowOperation ℚ (Sum.inl (DiagramOp.delete (End.tangle 4)))
          [Finsupp.single (stemArrows true false [Mark.over 0, Mark.under 0] [] 1) 1] := by
  refine ⟨?_, ?_⟩
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [stemArrows true false [Mark.over 0, Mark.under 0] [] 1]
      _ (by decide)
  · exact (arrowOperation_terms ℚ _
      [stemArrows true false [Mark.over 0, Mark.under 0] [Mark.wen] 1] _ (by decide)).trans
      (arrowOperation_terms ℚ _ [stemArrows true false [Mark.over 0, Mark.under 0] [] 1]
        ((arrowTerms (DiagramOp.delete (End.tangle 5))
        [stemArrows true false [Mark.over 0, Mark.under 0] [Mark.wen] 1]).getD [])
        (by decide)).symm

/-- Wenjugation of a diagram without vertices keeps it, with the sign `-1` for each of its arrow
tails, on whichever edge they lie: `-1` for one arrow between two strands and for the kink, `1` for
the chain with its two arrows and for a strand with a wen and no arrow. -/
theorem wenjugate_values :
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single arrow 1] =
      Finsupp.single arrow (-1) ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single kink 1] =
      Finsupp.single kink (-1) ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single chain 1] =
      Finsupp.single chain 1 ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single wen 1] =
      Finsupp.single wen 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [arrow] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [kink] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [chain] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [wen] _ (by decide)

/-- Wenjugation changes the type of every vertex, as a wen on each of its three edges does: two
vertices joined by a stem with the tail of an arrow, and a vertex with a capped stem with the
tail of an arrow. -/
theorem wenjugate_vertex_values :
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate)
        [Finsupp.single (stemArrows true false [Mark.over 0] [Mark.under 0] 1) 1] =
      Finsupp.single (stemArrows false true [Mark.over 0] [Mark.under 0] 1) (-1) ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate)
        [Finsupp.single (cappedArrows [Mark.over 0] [Mark.under 0] 1) 1] =
      Finsupp.single (Diagram.mk 4 [false] 1 [(End.tangle 0, [], End.leg 0 2),
        (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [Mark.over 0], End.cap 0),
        (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()]) (-1) := by
  refine ⟨?_, ?_⟩
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [stemArrows true false [Mark.over 0] [Mark.under 0] 1] _
      (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [cappedArrows [Mark.over 0] [Mark.under 0] 1] _ (by decide)

/-- Where a wiring diagram is not defined, and the value is zero: on diagrams with other ends
than its inputs, as when two inputs are exchanged, or on a wrong number of diagrams. -/
theorem undefined_wire :
    (arrowTerms (DiagramOp.wire capWen) [arrow, cap, wen] = none ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.wire capWen))
          [Finsupp.single arrow 1, Finsupp.single cap 1, Finsupp.single wen 1] = 0) ∧
    (arrowTerms (DiagramOp.wire stack) [arrow] = none ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.wire stack)) [Finsupp.single arrow 1] = 0) := by
  refine ⟨?_, ?_⟩
  · exact ⟨by decide, arrowOperation_none ℚ _ [arrow, cap, wen] (by decide)⟩
  · exact ⟨by decide, arrowOperation_none ℚ _ [arrow] (by decide)⟩

/-- An operation on one edge is not defined, and the value is zero, at an end that the diagram
does not have, on two diagrams, or on a tuple that is not a valid diagram; wenjugation is not
defined on two diagrams. -/
theorem undefined_edge :
    (arrowTerms (DiagramOp.switch (End.cap 0)) [chain] = none ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.cap 0))) [Finsupp.single chain 1] = 0) ∧
    (arrowTerms (DiagramOp.switch (End.tangle 0)) [kink, kink] = none ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 0)))
          [Finsupp.single kink 1, Finsupp.single kink 1] = 0) ∧
    (arrowTerms DiagramOp.wenjugate [chain, kink] = none ∧
      arrowOperation ℚ (Sum.inl DiagramOp.wenjugate)
          [Finsupp.single chain 1, Finsupp.single kink 1] = 0) ∧
    (arrowTerms (DiagramOp.switch (End.tangle 4))
        [stemArrows true false [Mark.over 0] [Mark.over 0] 1] = none ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 4)))
          [Finsupp.single (stemArrows true false [Mark.over 0] [Mark.over 0] 1) 1] = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, arrowOperation_none ℚ _ [chain] (by decide)⟩
  · exact ⟨by decide, arrowOperation_none ℚ _ [kink, kink] (by decide)⟩
  · exact ⟨by decide, arrowOperation_none ℚ _ [chain, kink] (by decide)⟩
  · exact ⟨by decide, arrowOperation_none ℚ _
      [stemArrows true false [Mark.over 0] [Mark.over 0] 1] (by decide)⟩

/-- The unzip is not defined, and the value is zero, on a stem between two vertices of one
type and on a stem with a wen. -/
theorem undefined_unzip :
    (arrowTerms (DiagramOp.unzip (End.leg 0 0))
        [stemArrows true true [Mark.over 0] [Mark.under 0] 1] = none ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.unzip (End.leg 0 0)))
          [Finsupp.single (stemArrows true true [Mark.over 0] [Mark.under 0] 1) 1] = 0) ∧
    (arrowTerms (DiagramOp.unzip (End.leg 0 0))
        [stemArrows true false [Mark.over 0, Mark.wen] [Mark.under 0] 1] = none ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.unzip (End.leg 0 0)))
          [Finsupp.single (stemArrows true false [Mark.over 0, Mark.wen] [Mark.under 0] 1) 1] =
        0) := by
  refine ⟨?_, ?_⟩
  · exact ⟨by decide, arrowOperation_none ℚ _
      [stemArrows true true [Mark.over 0] [Mark.under 0] 1] (by decide)⟩
  · exact ⟨by decide, arrowOperation_none ℚ _
      [stemArrows true false [Mark.over 0, Mark.wen] [Mark.under 0] 1] (by decide)⟩

/-- The unzip is not defined, and the value is zero, on a capped stem; the unzip of a capped
edge is not defined, and the value is zero, on a stem between two vertices and on a capped
stem with a wen. -/
theorem undefined_discUnzip :
    (arrowTerms (DiagramOp.unzip (End.leg 0 0)) [cappedArrows [Mark.over 0] [Mark.under 0] 1]
        = none ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.unzip (End.leg 0 0)))
          [Finsupp.single (cappedArrows [Mark.over 0] [Mark.under 0] 1) 1] = 0) ∧
    (arrowTerms (DiagramOp.discUnzip (End.leg 0 0))
        [stemArrows true false [Mark.over 0] [Mark.under 0] 1] = none ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.discUnzip (End.leg 0 0)))
          [Finsupp.single (stemArrows true false [Mark.over 0] [Mark.under 0] 1) 1] = 0) ∧
    (arrowTerms (DiagramOp.discUnzip (End.cap 0)) [cappedArrows [Mark.wen] [] 0] = none ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.discUnzip (End.cap 0)))
          [Finsupp.single (cappedArrows [Mark.wen] [] 0) 1] = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, arrowOperation_none ℚ _ [cappedArrows [Mark.over 0] [Mark.under 0] 1]
      (by decide)⟩
  · exact ⟨by decide, arrowOperation_none ℚ _
      [stemArrows true false [Mark.over 0] [Mark.under 0] 1] (by decide)⟩
  · exact ⟨by decide, arrowOperation_none ℚ _ [cappedArrows [Mark.wen] [] 0] (by decide)⟩

/-- The deletion is not defined, and the value is zero, for an edge that ends at a vertex or at
a cap. -/
theorem undefined_delete :
    (arrowTerms (DiagramOp.delete (End.tangle 0))
        [stemArrows true false [Mark.over 0] [Mark.under 0] 1] = none ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.delete (End.tangle 0)))
          [Finsupp.single (stemArrows true false [Mark.over 0] [Mark.under 0] 1) 1] = 0) ∧
    (arrowTerms (DiagramOp.delete (End.tangle 0)) [cap] = none ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.delete (End.tangle 0))) [Finsupp.single cap 1] =
        0) := by
  refine ⟨?_, ?_⟩
  · exact ⟨by decide, arrowOperation_none ℚ _
      [stemArrows true false [Mark.over 0] [Mark.under 0] 1] (by decide)⟩
  · exact ⟨by decide, arrowOperation_none ℚ _ [cap] (by decide)⟩

/-- The chain with the numbers of its two arrows exchanged. -/
def chainRenumbered : Diagram Unit :=
  Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 1], End.tangle 3),
    (End.tangle 1, [Mark.under 1, Mark.over 0], End.tangle 4),
    (End.tangle 2, [Mark.under 0], End.tangle 5)] [] [(), ()]

/-- The operations do not look at the numbers of the arrows. On the chain with the numbers of
its two arrows exchanged, a valid arrow diagram, the orientation switch of the middle strand
gives the value of `switch_chain` with the two numbers exchanged, and wenjugation gives the
diagram, as for the chain. -/
theorem renumbered_values :
    chainRenumbered.Valid ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 1)))
        [Finsupp.single chainRenumbered 1] =
      Finsupp.single (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 1], End.tangle 3),
        (End.tangle 4, [Mark.over 0, Mark.under 1], End.tangle 1),
        (End.tangle 2, [Mark.under 0], End.tangle 5)] [] [(), ()]) 1 ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single chainRenumbered 1] =
      Finsupp.single chainRenumbered 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [chainRenumbered] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [chainRenumbered] _ (by decide)

/-! ### The operations on a closed component -/

/-- A strand with the head of an arrow whose tail lies on a closed component, before a wen of
that component. -/
def ring : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0], End.tangle 1)] [[Mark.over 0, Mark.wen]]
    [()]

/-- A strand with the tail of an arrow whose head lies on a closed component. -/
def ringHead : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 1)] [[Mark.under 0]] [()]

/-- The kink beside two closed components without arrow ends, the second with a wen. -/
def kinkCircles : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.tangle 1)]
    [[], [Mark.wen]] [()]

/-- The kink closed up: one closed component with the tail and the head of one arrow. -/
def closedKink : Diagram Unit :=
  Diagram.mk 0 [] 0 [] [[Mark.over 0, Mark.under 0]] [()]

/-- The wiring diagram that closes a strand up: its start is joined to its end. -/
def closeUp : WiringDiagram [[false, true]] [] :=
  WiringDiagram.ofList [1, 0] 0 (by decide)

/-- The wiring diagram that closes a strand up, for a strand in the other direction. -/
def closeUpRev : WiringDiagram [[true, false]] [] :=
  WiringDiagram.ofList [1, 0] 0 (by decide)

/-- The diagrams with closed components are valid arrow diagrams. -/
theorem valid_closed : ring.Valid ∧ ringHead.Valid ∧ kinkCircles.Valid ∧ closedKink.Valid := by
  decide

/-- On arrow diagrams an operation on a closed component takes the signed sum of its terms. -/
theorem arrowOperation_loop_terms (K : Type*) [Field K] (o : ArrowOp.LoopOp)
    (l : List (Diagram Unit)) (ts : List (ℤ × Diagram Unit))
    (h : ArrowOp.loopTerms o l = some ts) :
    arrowOperation K (Sum.inr o) (l.map fun d => Finsupp.single d 1) =
      ArrowRel.formalSum K ts := by
  have h1 : arrowOperation K (Sum.inr o) (l.map fun d => Finsupp.single d 1) =
      ((ArrowOp.loopTerms o l).map (ArrowRel.formalSum K)).getD 0 :=
    extend_single K _ l
  rw [h1, h]
  rfl

/-- On arrow diagrams on which an operation on a closed component is not defined, its value
is zero. -/
theorem arrowOperation_loop_none (K : Type*) [Field K] (o : ArrowOp.LoopOp)
    (l : List (Diagram Unit)) (h : ArrowOp.loopTerms o l = none) :
    arrowOperation K (Sum.inr o) (l.map fun d => Finsupp.single d 1) = 0 := by
  have h1 : arrowOperation K (Sum.inr o) (l.map fun d => Finsupp.single d 1) =
      ((ArrowOp.loopTerms o l).map (ArrowRel.formalSum K)).getD 0 :=
    extend_single K _ l
  rw [h1, h]
  rfl

/-- A wiring diagram that joins the two ends of a strand gives a closed component with the
arrow ends of the strand. -/
theorem wire_closes :
    arrowOperation ℚ (Sum.inl (DiagramOp.wire closeUp)) [Finsupp.single kink 1] =
      Finsupp.single closedKink 1 := by
  conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
  exact arrowOperation_terms ℚ _ [kink] _ (by decide)

/-- The orientation switch of a closed component reads its word backwards, with the sign `-1`
for each arrow end on the component: `-1` for the component with one tail and a wen and for
the component with one head, `1` for the closed kink with its two arrow ends. -/
theorem loop_switch_values :
    arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.switch 0)) [Finsupp.single ring 1] =
      Finsupp.single (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0], End.tangle 1)]
        [[Mark.wen, Mark.over 0]] [()]) (-1) ∧
    arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.switch 0)) [Finsupp.single ringHead 1] =
      Finsupp.single ringHead (-1) ∧
    arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.switch 0)) [Finsupp.single closedKink 1] =
      Finsupp.single (Diagram.mk 0 [] 0 [] [[Mark.under 0, Mark.over 0]] [()]) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_loop_terms ℚ _ [ring] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_loop_terms ℚ _ [ringHead] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_loop_terms ℚ _ [closedKink] _ (by decide)

/-- Wenjugation counts the arrow tails on closed components like those on edges with ends: the
sign is `-1` for one arrow whose tail, or whose head, lies on a closed component, and for the
closed kink and for the kink beside closed components. -/
theorem loop_wenjugate_values :
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single ring 1] =
      Finsupp.single ring (-1) ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single ringHead 1] =
      Finsupp.single ringHead (-1) ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single closedKink 1] =
      Finsupp.single closedKink (-1) ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single kinkCircles 1] =
      Finsupp.single kinkCircles (-1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [ring] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [ringHead] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [closedKink] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [kinkCircles] _ (by decide)

/-- The deletion of a closed component sends a diagram with an arrow end on the component to
zero, and removes a component without arrow ends, also when it carries a wen. -/
theorem loop_delete_values :
    arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.delete 0)) [Finsupp.single ring 1] = 0 ∧
    arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.delete 0)) [Finsupp.single kinkCircles 1] =
      Finsupp.single (Diagram.mk 2 [] 0
        [(End.tangle 0, [Mark.over 0, Mark.under 0], End.tangle 1)] [[Mark.wen]] [()]) 1 ∧
    arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.delete 1)) [Finsupp.single kinkCircles 1] =
      Finsupp.single (Diagram.mk 2 [] 0
        [(End.tangle 0, [Mark.over 0, Mark.under 0], End.tangle 1)] [[]] [()]) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact arrowOperation_loop_terms ℚ _ [ring] [] (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_loop_terms ℚ _ [kinkCircles] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_loop_terms ℚ _ [kinkCircles] _ (by decide)

/-- An operation on a closed component is not defined, and the value is zero, on a diagram
without the component of this number and on two diagrams. -/
theorem undefined_loop :
    (ArrowOp.loopTerms (ArrowOp.LoopOp.switch 1) [ring] = none ∧
      arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.switch 1)) [Finsupp.single ring 1] = 0) ∧
    (ArrowOp.loopTerms (ArrowOp.LoopOp.delete 0) [kink] = none ∧
      arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.delete 0)) [Finsupp.single kink 1] = 0) ∧
    (ArrowOp.loopTerms (ArrowOp.LoopOp.delete 0) [kinkCircles, kinkCircles] = none ∧
      arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.delete 0))
          [Finsupp.single kinkCircles 1, Finsupp.single kinkCircles 1] = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, arrowOperation_loop_none ℚ _ [ring] (by decide)⟩
  · exact ⟨by decide, arrowOperation_loop_none ℚ _ [kink] (by decide)⟩
  · exact ⟨by decide, arrowOperation_loop_none ℚ _ [kinkCircles, kinkCircles] (by decide)⟩

/-- Closing a strand up and switching the closed component gives what switching the strand
and closing it up gives; closing a strand up commutes with wenjugation, where both orders give
minus the closed kink. -/
theorem closeUp_switch :
    arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.switch 0))
        [arrowOperation ℚ (Sum.inl (DiagramOp.wire closeUp)) [Finsupp.single kink 1]] =
      arrowOperation ℚ (Sum.inl (DiagramOp.wire closeUpRev))
        [arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 0)))
          [Finsupp.single kink 1]] ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate)
        [arrowOperation ℚ (Sum.inl (DiagramOp.wire closeUp)) [Finsupp.single kink 1]] =
      arrowOperation ℚ (Sum.inl (DiagramOp.wire closeUp))
        [arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single kink 1]] := by
  have hs : arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 0)))
      [Finsupp.single kink 1] = Finsupp.single (Diagram.mk 2 [] 0
        [(End.tangle 1, [Mark.under 0, Mark.over 0], End.tangle 0)] [] [()]) 1 := by
    conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [kink] _ (by decide)
  have hc : arrowOperation ℚ (Sum.inl (DiagramOp.wire closeUpRev))
      [Finsupp.single (Diagram.mk 2 [] 0
        [(End.tangle 1, [Mark.under 0, Mark.over 0], End.tangle 0)] [] [()]) 1] =
      Finsupp.single (Diagram.mk 0 [] 0 [] [[Mark.under 0, Mark.over 0]] [()]) 1 := by
    conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_terms ℚ _ [Diagram.mk 2 [] 0
      [(End.tangle 1, [Mark.under 0, Mark.over 0], End.tangle 0)] [] [()]] _ (by decide)
  refine ⟨?_, ?_⟩
  · rw [wire_closes, loop_switch_values.2.2, hs, hc]
  · rw [wire_closes, loop_wenjugate_values.2.2.1, wenjugate_values.2.1,
      arrowOperation_single_smul, wire_closes]
    simp

/-- The orientation switch of a closed component, done twice, gives the diagram back, and the
diagram in between is a valid arrow diagram. -/
theorem loop_switch_twice :
    arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.switch 0))
        [arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.switch 0)) [Finsupp.single ring 1]] =
      Finsupp.single ring 1 ∧
    (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0], End.tangle 1)]
      [[Mark.wen, Mark.over 0]] [()] : Diagram Unit).Valid := by
  refine ⟨?_, by decide⟩
  have h : arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.switch 0))
      [Finsupp.single (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0], End.tangle 1)]
        [[Mark.wen, Mark.over 0]] [()]) 1] = Finsupp.single ring (-1) := by
    conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_loop_terms ℚ _ [Diagram.mk 2 [] 0
      [(End.tangle 0, [Mark.under 0], End.tangle 1)] [[Mark.wen, Mark.over 0]] [()]] _
      (by decide)
  rw [loop_switch_values.1, arrowOperation_single_smul, h]
  simp

/-! ### Properties of the values -/

/-- Values on rational combinations. The orientation switch of the first strand sends the
kink to the reversed kink and the arrow to minus the arrow on the reversed strand.
Wenjugation sends twice the kink to minus twice the kink. The deletion of the
first strand of the chain, which carries an arrow tail, sends the chain to zero. The unzip on
two vertices of one type, where it is not defined, gives zero. -/
theorem rational_values :
    arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 0)))
        [Finsupp.single kink 2 + Finsupp.single arrow 3] =
      Finsupp.single (Diagram.mk 2 [] 0
          [(End.tangle 1, [Mark.under 0, Mark.over 0], End.tangle 0)] [] [()]) 2 -
        Finsupp.single (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
          (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()]) 3 ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single kink 2] =
      Finsupp.single kink (-2) ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.delete (End.tangle 0))) [Finsupp.single chain 5] = 0 ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.unzip (End.leg 0 0)))
      [Finsupp.single (stemArrows true true [Mark.over 0] [Mark.under 0] 1) 1] = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := arrowOperation_add ℚ (Sum.inl (DiagramOp.switch (End.tangle 0))) [] []
      (Finsupp.single kink 2) (Finsupp.single arrow 3)
    simp only [List.nil_append] at h
    rw [h, arrowOperation_single_smul, arrowOperation_single_smul ℚ _ 3, switch_values.2.2,
      switch_values.1]
    simp [sub_eq_add_neg]
  · rw [arrowOperation_single_smul, wenjugate_values.2.1]
    simp
  · rw [arrowOperation_single_smul, delete_values.1, smul_zero]
  · exact undefined_unzip.1.2

/-- The orientation switch of an edge, done twice, gives the diagram back: on the strand with
the tail of the one arrow, and on the middle strand of the chain. -/
theorem switch_switch :
    arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 0)))
      [arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 0))) [Finsupp.single arrow 1]] =
        Finsupp.single arrow 1 ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 1)))
      [arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 1))) [Finsupp.single chain 1]] =
        Finsupp.single chain 1 := by
  have h1 : arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 0))) [Finsupp.single arrow 1] =
      Finsupp.single (arrow.switch id (End.tangle 0)) (-1) :=
    (arrowOperation_terms ℚ _ [arrow] [(-1, arrow.switch id (End.tangle 0))] (by decide)).trans
      (by simp [ArrowRel.formalSum])
  have h2 : arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 0)))
      [Finsupp.single (arrow.switch id (End.tangle 0)) 1] = Finsupp.single arrow (-1) :=
    (arrowOperation_terms ℚ _ [arrow.switch id (End.tangle 0)] [(-1, arrow)] (by decide)).trans
      (by simp [ArrowRel.formalSum])
  have h3 : arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 1))) [Finsupp.single chain 1] =
      Finsupp.single (chain.switch id (End.tangle 1)) 1 :=
    (arrowOperation_terms ℚ _ [chain] [(1, chain.switch id (End.tangle 1))] (by decide)).trans
      (by simp [ArrowRel.formalSum])
  have h4 : arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 1)))
      [Finsupp.single (chain.switch id (End.tangle 1)) 1] = Finsupp.single chain 1 :=
    (arrowOperation_terms ℚ _ [chain.switch id (End.tangle 1)] [(1, chain)] (by decide)).trans
      (by simp [ArrowRel.formalSum])
  refine ⟨?_, ?_⟩
  · rw [h1, arrowOperation_single_smul, h2]
    simp
  · rw [h3, h4]

/-- **Wenjugation is that of the spaces of arrow diagrams**: on every formal combination it has the
value of wenjugation among the auxiliary operations `WFoamB.ArrowOp.aux`, extended linearly, from
which the operation on the spaces of arrow diagrams is made. -/
theorem wenjugate_eq_auxLin (K : Type*) [Field K] (x : Diagram Unit →₀ K) :
    arrowOperation K (Sum.inl DiagramOp.wenjugate) [x] = ArrowSpace.auxLin K (Sum.inr ()) x := by
  have h : ∀ d : Diagram Unit,
      ((arrowTerms DiagramOp.wenjugate [d]).map (ArrowRel.formalSum K)).getD 0 =
        ArrowSpace.auxLin K (Sum.inr ()) (Finsupp.single d 1) := by
    intro d
    rw [arrowTerms_wenjugate, ArrowSpace.auxLin, Finsupp.linearCombination_single, one_smul,
      ArrowSpace.guard]
    by_cases hd : d.Valid
    · have hv : ∀ t ∈ ArrowOp.aux (Sum.inr ()) d, t.2.Valid :=
        List.forall_mem_singleton.2 (ArrowSpace.valid_map_not hd)
      rw [if_pos hd, if_pos hd, if_pos hv]
      rfl
    · rw [if_neg hd, if_neg hd]
      rfl
  have e : arrowOperation K (Sum.inl DiagramOp.wenjugate) [x] = x.sum fun d c =>
      c • ((arrowTerms DiagramOp.wenjugate [d]).map (ArrowRel.formalSum K)).getD 0 := rfl
  rw [e]
  conv_rhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  show x d • ((arrowTerms DiagramOp.wenjugate [d]).map (ArrowRel.formalSum K)).getD 0 = _
  rw [h d, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **Wenjugation is an operation on the spaces of arrow diagrams**: it sends every combination
of relations, with wens and without, to a combination of relations. -/
theorem wenjugate_mem_span_arrowRel (K : Type*) [Field K] (o : Bool) {x : Diagram Unit →₀ K}
    (hx : x ∈ Submodule.span K (ArrowRel K o)) :
    arrowOperation K (Sum.inl DiagramOp.wenjugate) [x] ∈ Submodule.span K (ArrowRel K o) := by
  rw [wenjugate_eq_auxLin]
  exact (ArrowSpace.stable_span_arrowRel K o).2.2.2 (Sum.inr ()) x hx

/-- A vertex of type `t` with a capped stem, and a strand with the head of the one arrow of the
diagram: the words `x`, `y` and `z` on the stem, on the inner and on the outer edge. -/
def vertexArrow (t : Bool) (x y z : List Mark) : Diagram Unit :=
  Diagram.mk 4 [t] 1 [(End.tangle 0, z, End.leg 0 2), (End.tangle 1, y, End.leg 0 1),
    (End.leg 0 0, x, End.cap 0), (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()]

/-- **Wenjugation and the relation VI at a vertex.** With the tail of an arrow on the inner edge,
on the outer edge and on the stem of a vertex, the sum of the first two diagrams minus the third is
a relation. Wenjugation sends it to minus the same relation at a vertex of the other type. The rule
that gives a sign to the third diagram only, for the one arrow tail on the stem, sends the relation
to the sum of the three diagrams, which is no combination of relations: counting the arrow tails on
one edge is no operation on the spaces of arrow diagrams. -/
theorem wenjugate_vi (o : Bool) :
    Finsupp.single (vertexArrow true [] [Mark.over 0] []) (1 : ℚ) +
        Finsupp.single (vertexArrow true [] [] [Mark.over 0]) 1 +
        Finsupp.single (vertexArrow true [Mark.over 0] [] []) (-1) ∈ ArrowRel ℚ o ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate)
        [Finsupp.single (vertexArrow true [] [Mark.over 0] []) 1 +
          Finsupp.single (vertexArrow true [] [] [Mark.over 0]) 1 +
          Finsupp.single (vertexArrow true [Mark.over 0] [] []) (-1)] =
      -(Finsupp.single (vertexArrow false [] [Mark.over 0] []) 1 +
        Finsupp.single (vertexArrow false [] [] [Mark.over 0]) 1 +
        Finsupp.single (vertexArrow false [Mark.over 0] [] []) (-1)) ∧
    Finsupp.single (vertexArrow true [] [Mark.over 0] []) (1 : ℚ) +
        Finsupp.single (vertexArrow true [] [] [Mark.over 0]) 1 +
        Finsupp.single (vertexArrow true [Mark.over 0] [] []) 1 ∉
      Submodule.span ℚ (ArrowRel ℚ o) := by
  have hvi : Finsupp.single (vertexArrow true [] [Mark.over 0] []) (1 : ℚ) +
      Finsupp.single (vertexArrow true [] [] [Mark.over 0]) 1 +
      Finsupp.single (vertexArrow true [Mark.over 0] [] []) (-1) ∈ ArrowRel ℚ o := by
    refine Or.inl (Or.inl (Or.inl (Or.inr
      ⟨vertexArrow true [Mark.over 0] [] [], 0, Mark.over 0, by decide, by decide, by decide,
        by decide, ?_⟩)))
    rw [show ArrowRel.viTerms (vertexArrow true [Mark.over 0] [] []) 0 (Mark.over 0) =
      [(-1, vertexArrow true [Mark.over 0] [] []), (1, vertexArrow true [] [Mark.over 0] []),
        (1, vertexArrow true [] [] [Mark.over 0])] by decide]
    simp only [ArrowRel.formalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_neg, Int.cast_one, add_zero]
    abel
  refine ⟨hvi, ?_, fun h => ?_⟩
  · have hv : ∀ x y z : List Mark, arrowTerms DiagramOp.wenjugate [vertexArrow true x y z] =
        some [(-1, vertexArrow false x y z)] →
        arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single (vertexArrow true x y z) 1] =
          -Finsupp.single (vertexArrow false x y z) 1 := fun x y z h =>
      (arrowOperation_terms ℚ _ [vertexArrow true x y z] _ h).trans
        (by simp [ArrowRel.formalSum])
    have h1 := hv [] [Mark.over 0] [] (by decide)
    have h2 := hv [] [] [Mark.over 0] (by decide)
    have h3 := hv [Mark.over 0] [] [] (by decide)
    have ha := fun x y => arrowOperation_add ℚ (Sum.inl DiagramOp.wenjugate) [] [] x y
    simp only [List.nil_append] at ha
    rw [ha, ha, arrowOperation_single_smul ℚ _ (-1), h1, h2, h3, neg_one_smul, Finsupp.single_neg]
    abel
  · have h1 := Submodule.sub_mem _ h (Submodule.subset_span hvi)
    rw [add_sub_add_left_eq_sub, Finsupp.single_neg, sub_neg_eq_add, ← two_smul ℚ] at h1
    have h2 := (Submodule.smul_mem_iff _ (two_ne_zero (α := ℚ))).1 h1
    have h3 := (ArrowSpace.stable_span_arrowRel ℚ o).2.2.2
      (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) _ h2
    rw [← ArrowSpace.ideal_eq_span] at h3
    have h4 : ArrowSpace.auxLin ℚ (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (Finsupp.single (vertexArrow true [Mark.over 0] [] []) 1) =
        (1 : ℚ) • Finsupp.single (Diagram.mk 4 [] 2 [(End.tangle 0, [], End.cap 1),
            (End.tangle 1, [Mark.over 0], End.cap 0),
            (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()]) 1 +
          (1 : ℚ) • Finsupp.single (Diagram.mk 4 [] 2 [(End.tangle 0, [Mark.over 0], End.cap 1),
            (End.tangle 1, [], End.cap 0),
            (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()]) 1 := by
      rw [ArrowSpace.auxLin, Finsupp.linearCombination_single, one_smul,
        show ArrowSpace.guard (vertexArrow true [Mark.over 0] [] [])
            (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
              (vertexArrow true [Mark.over 0] [] [])) =
          [(1, Diagram.mk 4 [] 2 [(End.tangle 0, [], End.cap 1),
              (End.tangle 1, [Mark.over 0], End.cap 0),
              (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()]),
            (1, Diagram.mk 4 [] 2 [(End.tangle 0, [Mark.over 0], End.cap 1),
              (End.tangle 1, [], End.cap 0),
              (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()])] by decide]
      simp [ArrowRel.formalSum]
    rw [h4] at h3
    exact one_ne_zero (ArrowSpace.two_caps_tail_independent ℚ o 1 1
      ((Submodule.Quotient.mk_eq_zero _).2 h3)).1

/-- Wenjugation, done twice, gives a valid arrow diagram back: it is an involution. -/
theorem wenjugate_wenjugate (K : Type*) [Field K] (d : Diagram Unit) (hd : d.Valid) :
    arrowOperation K (Sum.inl DiagramOp.wenjugate)
        [arrowOperation K (Sum.inl DiagramOp.wenjugate) [Finsupp.single d 1]] =
      Finsupp.single d 1 := by
  have hv : ∀ D : Diagram Unit, D.Valid →
      arrowOperation K (Sum.inl DiagramOp.wenjugate) [Finsupp.single D 1] =
        Finsupp.single (D.setVertices (D.vertices.map not)) ((-1) ^ D.chords.length) := by
    intro D hD
    have ht : arrowTerms DiagramOp.wenjugate [D] =
        some [((-1) ^ D.chords.length, D.setVertices (D.vertices.map not))] := by
      rw [arrowTerms_wenjugate, if_pos hD]
      exact congrArg some (ArrowSpace.aux_wenjugate hD rfl)
    exact (arrowOperation_terms K _ [D] _ ht).trans (by simp [ArrowRel.formalSum])
  have e : (d.setVertices (d.vertices.map not)).setVertices
      ((d.setVertices (d.vertices.map not)).vertices.map not) = d := by
    have e1 : (d.setVertices (d.vertices.map not)).vertices.map not = d.vertices := by
      show (d.vertices.map not).map not = d.vertices
      rw [List.map_map]
      simp [Function.comp_def]
    rw [e1]
    rfl
  rw [hv d hd, arrowOperation_single_smul, hv _ (ArrowSpace.valid_map_not hd), e,
    Finsupp.smul_single, smul_eq_mul]
  show Finsupp.single d ((-1 : K) ^ d.chords.length * (-1) ^ d.chords.length) = _
  rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

/-- Three arrow ends on the stem: the value of the unzip is the sum of `2 ^ 3` different
diagrams. -/
theorem unzip_three_ends :
    ∃ l : List (Diagram Unit), l.Nodup ∧ l.length = 8 ∧
      arrowOperation ℚ (Sum.inl (DiagramOp.unzip (End.leg 0 0)))
          [Finsupp.single
            (stemArrows true false [Mark.over 0, Mark.under 1, Mark.under 0] [Mark.over 1] 2) 1] =
        (l.map fun D => Finsupp.single D 1).sum := by
  refine ⟨((arrowTerms (DiagramOp.unzip (End.leg 0 0))
    [stemArrows true false [Mark.over 0, Mark.under 1, Mark.under 0] [Mark.over 1] 2]).getD
      []).map Prod.snd, by decide, by decide, ?_⟩
  refine (arrowOperation_terms ℚ _
    [stemArrows true false [Mark.over 0, Mark.under 1, Mark.under 0] [Mark.over 1] 2]
    ((arrowTerms (DiagramOp.unzip (End.leg 0 0))
      [stemArrows true false [Mark.over 0, Mark.under 1, Mark.under 0] [Mark.over 1] 2]).getD [])
    (by decide)).trans ?_
  rw [ArrowRel.formalSum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have h1 : t.1 = 1 := (by decide : ∀ t ∈ (arrowTerms (DiagramOp.unzip (End.leg 0 0))
    [stemArrows true false [Mark.over 0, Mark.under 1, Mark.under 0] [Mark.over 1] 2]).getD [],
      t.1 = 1) t ht
  simp [h1]

/-- A diagram with a non-zero coefficient in the value of an operation on arrow diagrams is
one of the terms of the operation. -/
theorem mem_support_arrowOperation (K : Type*) [Field K] (o : DiagramOp)
    (l : List (Diagram Unit)) (D : Diagram Unit)
    (hD : D ∈ (arrowOperation K (Sum.inl o) (l.map fun d => Finsupp.single d 1)).support) :
    ∃ t ∈ (arrowTerms o l).getD [], t.2 = D := by
  have key : ∀ ts : List (ℤ × Diagram Unit), D ∈ (ArrowRel.formalSum K ts).support →
      ∃ t ∈ ts, t.2 = D := by
    intro ts
    induction ts with
    | nil => intro h; simp [ArrowRel.formalSum] at h
    | cons t ts ih =>
      intro h
      have h' : D ∈ (Finsupp.single t.2 (t.1 : K) + ArrowRel.formalSum K ts).support := by
        simpa [ArrowRel.formalSum] using h
      rcases Finset.mem_union.mp (Finsupp.support_add h') with h1 | h1
      · exact ⟨t, List.mem_cons_self, (Finsupp.mem_support_single _ _ _ |>.mp h1).1.symm⟩
      · obtain ⟨u, hu, hu'⟩ := ih h1
        exact ⟨u, List.mem_cons_of_mem _ hu, hu'⟩
  rw [arrowOperation_single] at hD
  cases h : arrowTerms o l with
  | none => rw [h] at hD; simp at hD
  | some ts => rw [h] at hD; exact key ts hD

/-- On skeleta the operations are the operations on skeleta of the same name: every diagram
of the value lies on the skeleton that the operation on skeleta gives; wenjugation changes the
type of every vertex of the skeleton. -/
theorem skeleton_values :
    (∀ D ∈ (arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 1)))
        [Finsupp.single chain 1]).support,
      some D.skeleton = skeletonOperation (SkeletonOp.switch (End.tangle 1)) [chain.skeleton]) ∧
    (∀ D ∈ (arrowOperation ℚ (Sum.inl (DiagramOp.unzip (End.leg 0 0)))
        [Finsupp.single (stemArrows true false [Mark.over 0, Mark.under 0] [] 1) 1]).support,
      some D.skeleton = skeletonOperation (SkeletonOp.unzip (End.leg 0 0))
        [(stemArrows true false [Mark.over 0, Mark.under 0] [] 1).skeleton]) ∧
    (∀ D ∈ (arrowOperation ℚ (Sum.inl (DiagramOp.discUnzip (End.cap 0)))
        [Finsupp.single (cappedArrowsRev [Mark.over 0] [Mark.under 0] 1) 1]).support,
      some D.skeleton = skeletonOperation (SkeletonOp.discUnzip (End.cap 0))
        [(cappedArrowsRev [Mark.over 0] [Mark.under 0] 1).skeleton]) ∧
    (∀ D ∈ (arrowOperation ℚ (Sum.inl (DiagramOp.delete (End.tangle 4)))
        [Finsupp.single (stemArrows true false [Mark.over 0, Mark.under 0] [] 1) 1]).support,
      some D.skeleton = skeletonOperation (SkeletonOp.delete (End.tangle 4))
        [(stemArrows true false [Mark.over 0, Mark.under 0] [] 1).skeleton]) ∧
    (∀ D ∈ (arrowOperation ℚ (Sum.inl DiagramOp.wenjugate)
        [Finsupp.single (stemArrows true false [Mark.over 0, Mark.under 0] [] 1) 1]).support,
      (D.skeleton : Diagram Empty) = (stemArrows false true [] [] 0).skeleton) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨t, ht, rfl⟩ := mem_support_arrowOperation ℚ _ [chain] D hD
    exact (by decide : ∀ t ∈ (arrowTerms (DiagramOp.switch (End.tangle 1)) [chain]).getD [],
      some t.2.skeleton =
        skeletonOperation (SkeletonOp.switch (End.tangle 1)) [chain.skeleton]) t ht
  · intro D hD
    obtain ⟨t, ht, rfl⟩ := mem_support_arrowOperation ℚ _
      [stemArrows true false [Mark.over 0, Mark.under 0] [] 1] D hD
    exact (by decide : ∀ t ∈ (arrowTerms (DiagramOp.unzip (End.leg 0 0))
        [stemArrows true false [Mark.over 0, Mark.under 0] [] 1]).getD [],
      some t.2.skeleton = skeletonOperation (SkeletonOp.unzip (End.leg 0 0))
        [(stemArrows true false [Mark.over 0, Mark.under 0] [] 1).skeleton]) t ht
  · intro D hD
    obtain ⟨t, ht, rfl⟩ := mem_support_arrowOperation ℚ _
      [cappedArrowsRev [Mark.over 0] [Mark.under 0] 1] D hD
    exact (by decide : ∀ t ∈ (arrowTerms (DiagramOp.discUnzip (End.cap 0))
        [cappedArrowsRev [Mark.over 0] [Mark.under 0] 1]).getD [],
      some t.2.skeleton = skeletonOperation (SkeletonOp.discUnzip (End.cap 0))
        [(cappedArrowsRev [Mark.over 0] [Mark.under 0] 1).skeleton]) t ht
  · intro D hD
    obtain ⟨t, ht, rfl⟩ := mem_support_arrowOperation ℚ _
      [stemArrows true false [Mark.over 0, Mark.under 0] [] 1] D hD
    exact (by decide : ∀ t ∈ (arrowTerms (DiagramOp.delete (End.tangle 4))
        [stemArrows true false [Mark.over 0, Mark.under 0] [] 1]).getD [],
      some t.2.skeleton = skeletonOperation (SkeletonOp.delete (End.tangle 4))
        [(stemArrows true false [Mark.over 0, Mark.under 0] [] 1).skeleton]) t ht
  · intro D hD
    obtain ⟨t, ht, rfl⟩ := mem_support_arrowOperation ℚ _
      [stemArrows true false [Mark.over 0, Mark.under 0] [] 1] D hD
    exact (by decide : ∀ t ∈ (arrowTerms DiagramOp.wenjugate
        [stemArrows true false [Mark.over 0, Mark.under 0] [] 1]).getD [],
      (t.2.skeleton : Diagram Empty) = (stemArrows false true [] [] 0).skeleton) t ht

/-- The values are those of the operations of the same names among the auxiliary operations
on arrow diagrams, `WFoamB.ArrowOp.aux`, where these are defined. -/
theorem agrees_with_aux :
    arrowOperation ℚ (Sum.inl (DiagramOp.switch (End.tangle 3))) [Finsupp.single arrow 1] =
      ArrowRel.formalSum ℚ (ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 3))) arrow) ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.unzip (End.leg 0 0)))
        [Finsupp.single (stemArrows true false [Mark.over 0, Mark.under 0] [] 1) 1] =
      ArrowRel.formalSum ℚ (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (stemArrows true false [Mark.over 0, Mark.under 0] [] 1)) ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.discUnzip (End.cap 0)))
        [Finsupp.single (cappedArrowsRev [Mark.over 0] [Mark.under 0] 1) 1] =
      ArrowRel.formalSum ℚ (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (cappedArrowsRev [Mark.over 0] [Mark.under 0] 1)) ∧
    arrowOperation ℚ (Sum.inl (DiagramOp.delete (End.tangle 0))) [Finsupp.single chain 1] =
      ArrowRel.formalSum ℚ (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 0)))) chain) ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single chain 1] =
      ArrowRel.formalSum ℚ (ArrowOp.aux (Sum.inr ()) chain) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact arrowOperation_terms ℚ _ [arrow] _ (by decide)
  · exact arrowOperation_terms ℚ _ [stemArrows true false [Mark.over 0, Mark.under 0] [] 1] _
      (by decide)
  · exact arrowOperation_terms ℚ _ [cappedArrowsRev [Mark.over 0] [Mark.under 0] 1] _ (by decide)
  · exact arrowOperation_terms ℚ _ [chain] _ (by decide)
  · exact arrowOperation_terms ℚ _ [chain] _ (by decide)

/-! ### The encoding of an arrow diagram -/

/-- Two valid diagrams are **encodings of one arrow diagram** when they agree up to the numbers
of the arrows, the order in which the edges and the closed components are listed and the
points from which the closed components are read: for some renumbering `τ` of the arrows, the
second diagram has the tangle ends, the vertices, the caps and the arrows of the first, its
edges are the edges of the first with the arrow `c` renumbered `τ c`, in some order, and its
closed components are those of the first, renumbered likewise, as cyclic words and in some
order. -/
def SameArrowDiagram (d d' : Diagram Unit) : Prop :=
  d.Valid ∧ d'.Valid ∧ ∃ τ : ℕ → ℕ,
    d'.ends = d.ends ∧ d'.vertices = d.vertices ∧ d'.caps = d.caps ∧ d'.chords = d.chords ∧
    d'.strands.Perm (d.mapMarks (Mark.map τ)).strands ∧
    (d'.loops.map fun w => (w : Cycle Mark)).Perm
      ((d.mapMarks (Mark.map τ)).loops.map fun w => (w : Cycle Mark))

/-- The formal combinations that vanish when the encodings of one arrow diagram are
identified: the span of the differences of two encodings of one arrow diagram. -/
noncomputable def encodingSpan (K : Type*) [Field K] : Submodule K (Diagram Unit →₀ K) :=
  Submodule.span K {r | ∃ d d' : Diagram Unit, SameArrowDiagram d d' ∧
    r = Finsupp.single d 1 - Finsupp.single d' 1}

/-- Two diagrams are encodings of one arrow diagram exactly when they are related by
`Diagram.Recoded` for some renumbering of the arrows. -/
theorem sameArrowDiagram_iff {d d' : Diagram Unit} :
    SameArrowDiagram d d' ↔ ∃ τ, Recoded τ d d' :=
  ⟨fun ⟨hd, hd', τ, h⟩ => ⟨τ, hd, hd', h⟩, fun ⟨τ, hd, hd', h⟩ => ⟨hd, hd', τ, h⟩⟩

/-- A valid diagram is an encoding of itself, so is every diagram equal to it as a diagram on
a skeleton, and so is every valid renumbering of it; two encodings of an encoding are
encodings of one arrow diagram. -/
theorem sameArrowDiagram_spec :
    (∀ d : Diagram Unit, d.Valid → SameArrowDiagram d d) ∧
    (∀ d d' : Diagram Unit, d.Valid → Same d d' → SameArrowDiagram d d') ∧
    (∀ (τ : ℕ → ℕ) (d : Diagram Unit), d.Valid → (d.mapMarks (Mark.map τ)).Valid →
      SameArrowDiagram d (d.mapMarks (Mark.map τ))) ∧
    ∀ d d' d'' : Diagram Unit, SameArrowDiagram d d' → SameArrowDiagram d' d'' →
      SameArrowDiagram d d'' :=
  ⟨fun _ hd => sameArrowDiagram_iff.2 ⟨id, Recoded.refl hd⟩,
    fun _ _ hd h => sameArrowDiagram_iff.2 ⟨id, Recoded.of_same hd h⟩,
    fun τ _ hd hd' => sameArrowDiagram_iff.2 ⟨τ, Recoded.of_mapMarks hd τ hd'⟩,
    fun _ _ _ h h' => by
      obtain ⟨τ, h⟩ := sameArrowDiagram_iff.1 h
      obtain ⟨τ', h'⟩ := sameArrowDiagram_iff.1 h'
      exact sameArrowDiagram_iff.2 ⟨τ' ∘ τ, h.trans h'⟩⟩

/-- The combinations that vanish when the encodings are identified are those of the lemmas,
which are spanned by the differences of two valid diagrams that are equal as diagrams on a
skeleton or differ by the numbers of their arrows. They are combinations of relations of arrow
diagrams, with or without RI and with or without wens: two encodings of one arrow diagram have
the same class in every space of arrow diagrams. -/
theorem encodingSpan_spec (K : Type*) [Field K] (o ri : Bool) :
    encodingSpan K = ArrowOp.recodeSpan K ∧
    encodingSpan K ≤ Submodule.span K (ArrowRel K o ri) := by
  have e : encodingSpan K = ArrowOp.recodeSpan K := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro r ⟨d, d', h, rfl⟩
      obtain ⟨τ, h⟩ := sameArrowDiagram_iff.1 h
      exact ArrowOp.single_sub_single_mem_recodeSpan K h
    · rintro r ⟨d, d', hd, hd', h | ⟨τ, rfl⟩, rfl⟩
      · exact Submodule.subset_span ⟨d, d', sameArrowDiagram_spec.2.1 d d' hd h, rfl⟩
      · exact Submodule.subset_span ⟨d, _, sameArrowDiagram_spec.2.2.1 τ d hd hd', rfl⟩
  exact ⟨e, e ▸ ArrowOp.recodeSpan_le_span_arrowRel K o ri⟩

/-- Two signed sums that agree up to the encoding, with the terms related as in the lemmas. -/
theorem forall₂_of_sameTerms {ts ts' : List (ℤ × Diagram Unit)}
    (h : ArrowOp.SameTerms ts ts') :
    List.Forall₂ (fun t t' => t.1 = t'.1 ∧ SameArrowDiagram t.2 t'.2) ts ts' :=
  h.imp fun _ _ ht => ⟨ht.1, sameArrowDiagram_iff.2 ht.2⟩

/-- **The operations do not depend on the encoding of the arrow diagrams.** Let a wiring
diagram, an operation on an edge with ends or wenjugation be applied to a list of arrow diagrams
and to a list of other encodings of the same arrow diagrams, entry by entry. The two values are
signed sums with the same number of terms, and term by term the signs are equal and the diagrams
are two encodings of one arrow diagram; in particular the operation is defined on both lists or
on neither. -/
theorem arrowOperation_sameArrowDiagram (K : Type*) [Field K] (o : DiagramOp)
    {l l' : List (Diagram Unit)} (h : List.Forall₂ SameArrowDiagram l l') :
    ∃ ts ts' : List (ℤ × Diagram Unit),
      arrowOperation K (Sum.inl o) (l.map fun d => Finsupp.single d 1) =
        ArrowRel.formalSum K ts ∧
      arrowOperation K (Sum.inl o) (l'.map fun d => Finsupp.single d 1) =
        ArrowRel.formalSum K ts' ∧
      List.Forall₂ (fun t t' => t.1 = t'.1 ∧ SameArrowDiagram t.2 t'.2) ts ts' ∧
      ((arrowTerms o l).isSome ↔ (arrowTerms o l').isSome) := by
  have key := arrowTerms_recoded o (h.imp fun _ _ hd => sameArrowDiagram_iff.1 hd)
  cases hts : arrowTerms o l with
  | none =>
    cases hts' : arrowTerms o l' with
    | none =>
      exact ⟨[], [], arrowOperation_none K o l hts, arrowOperation_none K o l' hts',
        List.Forall₂.nil, by simp⟩
    | some ts' =>
      rw [hts, hts'] at key
      cases key
  | some ts =>
    cases hts' : arrowTerms o l' with
    | none =>
      rw [hts, hts'] at key
      cases key
    | some ts' =>
      rw [hts, hts'] at key
      cases key with
      | some hk =>
        exact ⟨ts, ts', arrowOperation_terms K o l ts hts, arrowOperation_terms K o l' ts' hts',
          forall₂_of_sameTerms hk, by simp⟩

/-- **The operations on a closed component do not depend on the encoding**, although the
number that names the component does. The closed component number `i` of an arrow diagram is
the closed component of some number `j` of any other encoding of it, and the orientation
switch and the deletion of the one and of the other give signed sums with the same number of
terms, equal signs and, term by term, two encodings of one arrow diagram. -/
theorem arrowOperation_loop_sameArrowDiagram (K : Type*) [Field K] {d d' : Diagram Unit}
    (h : SameArrowDiagram d d') {i : ℕ} (hi : i < d.loops.length) :
    ∃ j, j < d'.loops.length ∧
      ∀ f ∈ [ArrowOp.LoopOp.switch, ArrowOp.LoopOp.delete],
        ∃ ts ts' : List (ℤ × Diagram Unit),
          arrowOperation K (Sum.inr (f i)) [Finsupp.single d 1] = ArrowRel.formalSum K ts ∧
          arrowOperation K (Sum.inr (f j)) [Finsupp.single d' 1] = ArrowRel.formalSum K ts' ∧
          List.Forall₂ (fun t t' => t.1 = t'.1 ∧ SameArrowDiagram t.2 t'.2) ts ts' := by
  obtain ⟨τ, h⟩ := sameArrowDiagram_iff.1 h
  obtain ⟨j, hj, h1, h2⟩ := ArrowOp.loopTerms_recoded h hi
  have key : ∀ o o' : ArrowOp.LoopOp,
      Option.Rel ArrowOp.SameTerms (ArrowOp.loopTerms o [d]) (ArrowOp.loopTerms o' [d']) →
      ∃ ts ts' : List (ℤ × Diagram Unit),
        arrowOperation K (Sum.inr o) [Finsupp.single d 1] = ArrowRel.formalSum K ts ∧
        arrowOperation K (Sum.inr o') [Finsupp.single d' 1] = ArrowRel.formalSum K ts' ∧
        List.Forall₂ (fun t t' => t.1 = t'.1 ∧ SameArrowDiagram t.2 t'.2) ts ts' := by
    intro o o' hr
    cases hts : ArrowOp.loopTerms o [d] with
    | none =>
      cases hts' : ArrowOp.loopTerms o' [d'] with
      | none =>
        exact ⟨[], [], arrowOperation_loop_none K o [d] hts,
          arrowOperation_loop_none K o' [d'] hts', List.Forall₂.nil⟩
      | some ts' =>
        rw [hts, hts'] at hr
        cases hr
    | some ts =>
      cases hts' : ArrowOp.loopTerms o' [d'] with
      | none =>
        rw [hts, hts'] at hr
        cases hr
      | some ts' =>
        rw [hts, hts'] at hr
        cases hr with
        | some hk =>
          exact ⟨ts, ts', arrowOperation_loop_terms K o [d] ts hts,
            arrowOperation_loop_terms K o' [d'] ts' hts', forall₂_of_sameTerms hk⟩
  refine ⟨j, hj, fun f hf => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact key _ _ h1
  · exact key _ _ h2

/-- **The operations on formal combinations do not depend on the encoding of the arrow
diagrams**: when the entries of two lists of formal combinations differ by combinations that
vanish once the encodings of one arrow diagram are identified, so do the values of a wiring
diagram, of an operation on an edge with ends or of wenjugation. So these operations are
operations on the free module on the arrow diagrams themselves. -/
theorem arrowOperation_sub_mem_encodingSpan (K : Type*) [Field K] (o : DiagramOp)
    {l l' : List (Diagram Unit →₀ K)}
    (h : List.Forall₂ (fun x x' => x - x' ∈ encodingSpan K) l l') :
    arrowOperation K (Sum.inl o) l - arrowOperation K (Sum.inl o) l' ∈ encodingSpan K := by
  rw [(encodingSpan_spec K true true).1] at h ⊢
  exact arrowOperation_sub_mem_recodeSpan K o h

/-- The same for the operations on a closed component: the component number `i` of an arrow
diagram is the component of some number `j` of another encoding of it, and the values of the
orientation switch and of the deletion of the one and of the other differ by combinations that
vanish once the encodings are identified. -/
theorem arrowOperation_loop_sub_mem_encodingSpan (K : Type*) [Field K] {d d' : Diagram Unit}
    (h : SameArrowDiagram d d') {i : ℕ} (hi : i < d.loops.length) :
    ∃ j, j < d'.loops.length ∧
      ∀ f ∈ [ArrowOp.LoopOp.switch, ArrowOp.LoopOp.delete],
        arrowOperation K (Sum.inr (f i)) [Finsupp.single d 1] -
          arrowOperation K (Sum.inr (f j)) [Finsupp.single d' 1] ∈ encodingSpan K := by
  obtain ⟨τ, h⟩ := sameArrowDiagram_iff.1 h
  obtain ⟨j, hj, h1, h2⟩ := arrowOperation_loop_sub_mem_recodeSpan K h hi
  refine ⟨j, hj, fun f hf => ?_⟩
  rw [(encodingSpan_spec K true true).1]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact h1
  · exact h2

/-- The diagram `ring` beside a closed component without marks, listed second. -/
def ringCircle : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0], End.tangle 1)] [[Mark.over 0, Mark.wen], []]
    [()]

/-- The same arrow diagram in another encoding: the closed component without marks is listed
first, and the other one is read from its wen. -/
def ringCircleRecoded : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0], End.tangle 1)] [[], [Mark.wen, Mark.over 0]]
    [()]

/-- A strand with one arrow whose head comes before its tail: the diagram `kink` with its
arrow reversed. -/
def kinkReversed : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0, Mark.over 0], End.tangle 1)] [] [()]

/-- Encodings of one arrow diagram, and of two. The chain with its two arrows exchanged is
the chain in another encoding, and another diagram; so is the ring beside a circle when the
closed components are listed in the other order and read from another point. An arrow on a
strand and the reversed arrow are two arrow diagrams, and wenjugation sends both to their
negatives. Identifying the encodings kills no diagram. -/
theorem encoding_values :
    SameArrowDiagram chain chainRenumbered ∧ chain ≠ chainRenumbered ∧
    SameArrowDiagram ringCircle ringCircleRecoded ∧ ringCircle ≠ ringCircleRecoded ∧
    ¬SameArrowDiagram kink kinkReversed ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single kink 1] =
      Finsupp.single kink (-1) ∧
    arrowOperation ℚ (Sum.inl DiagramOp.wenjugate) [Finsupp.single kinkReversed 1] =
      Finsupp.single kinkReversed (-1) ∧
    ∀ d : Diagram Unit, Finsupp.single d (1 : ℚ) ∉ encodingSpan ℚ := by
  refine ⟨⟨by decide, by decide, fun c => 1 - c, by decide⟩, by decide,
    ⟨by decide, by decide, id, by decide⟩, by decide, ?_, ?_, ?_, fun d h => ?_⟩
  · rintro ⟨-, -, τ, -, -, -, -, hs, -⟩
    have h1 : [(End.tangle 0, [Mark.under 0, Mark.over 0], End.tangle 1)] =
        [(End.tangle 0, [Mark.map τ (Mark.over 0), Mark.map τ (Mark.under 0)], End.tangle 1)] :=
      List.perm_singleton.1 hs
    cases h1
  · conv_rhs => simp only [single_neg_one]
    exact arrowOperation_terms ℚ _ [kink] _ (by decide)
  · conv_rhs => simp only [single_neg_one]
    exact arrowOperation_terms ℚ _ [kinkReversed] _ (by decide)
  · have hle : encodingSpan ℚ ≤
        LinearMap.ker (Finsupp.linearCombination ℚ fun _ : Diagram Unit => (1 : ℚ)) := by
      refine Submodule.span_le.2 ?_
      rintro r ⟨a, b, -, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, sub_self]
    have h0 := hle h
    rw [LinearMap.mem_ker, Finsupp.linearCombination_single] at h0
    norm_num at h0

/-- The number of a closed component depends on the encoding, the operation on the component
does not. The closed component with the tail of the arrow is number `0` in one encoding and
number `1` in the other; its orientation switch gives, in both, minus an encoding of the same
arrow diagram, whereas the orientation switch of the component number `0` of the second
encoding, which has no marks, gives the diagram itself. -/
theorem loop_encoding_values :
    SameArrowDiagram ringCircle ringCircleRecoded ∧
    arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.switch 0)) [Finsupp.single ringCircle 1] =
      Finsupp.single (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0], End.tangle 1)]
        [[Mark.wen, Mark.over 0], []] [()]) (-1) ∧
    arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.switch 1)) [Finsupp.single ringCircleRecoded 1] =
      Finsupp.single (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0], End.tangle 1)]
        [[], [Mark.over 0, Mark.wen]] [()]) (-1) ∧
    SameArrowDiagram (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0], End.tangle 1)]
        [[Mark.wen, Mark.over 0], []] [()])
      (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0], End.tangle 1)]
        [[], [Mark.over 0, Mark.wen]] [()]) ∧
    arrowOperation ℚ (Sum.inr (ArrowOp.LoopOp.switch 0)) [Finsupp.single ringCircleRecoded 1] =
      Finsupp.single ringCircleRecoded 1 := by
  refine ⟨⟨by decide, by decide, id, by decide⟩, ?_, ?_, ⟨by decide, by decide, id, by decide⟩,
    ?_⟩
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_loop_terms ℚ _ [ringCircle] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_loop_terms ℚ _ [ringCircleRecoded] _ (by decide)
  · conv_rhs => simp only [single_one, single_neg_one, formalSum_add]
    exact arrowOperation_loop_terms ℚ _ [ringCircleRecoded] _ (by decide)

end WFoamB.ArrowOperationSanity
