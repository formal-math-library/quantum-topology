import Canon.WFoam.ArrowFoam
import Canon.WFoam.ArrowDiagram.Sanity
import Canon.Lemmas.WFoam.ArrowAugmentation
import Canon.Lemmas.WFoam.ArrowValid
import Canon.Lemmas.WFoam.ArrowFlowRel
import Canon.Lemmas.WFoam.ArrowVertexPush
import Canon.Lemmas.WFoam.ArrowWenjugation
import Canon.Lemmas.WFoam.TailCap
import Canon.Lemmas.WFoam.TailCapUnzip
import Canon.Lemmas.WFoam.VertexPushMap
import Canon.Lemmas.WFoam.RelSpan.Stable
import Canon.Lemmas.WFoam.ArrowOnSkeleton
import Canon.Lemmas.WFoam.SkeletonAugmentation
import Canon.Lemmas.WFoam.VertexOnto
import Canon.Lemmas.WFoam.VertexOntoWen
import Canon.Lemmas.WFoam.VertexPushWen
import Canon.Lemmas.WFoam.CappedWheels
import Canon.Lemmas.WFoam.CappedWen
import Canon.Lemmas.WFoam.PlaceVertexMem
import Canon.Lemmas.WFoam.PlaceWenMem
import Canon.Lemmas.WFoam.WenStrand

/-!
# Tests for the space of arrow diagrams on foam skeleta

The relations of arrow diagrams hold between the classes of diagrams, the operations act on
the classes of valid diagrams as they act on the diagrams, whose results are again valid,
and send the tuples that are not valid diagrams to zero (with the context between such
tuples that would otherwise give a relation that does not hold), the augmentation that sends
a valid diagram without arrows to `1` and every other diagram to `0` is well defined and
vanishes on the arrow diagrams of positive degree, the generators lie in the spaces of arrow
diagrams on their skeleta, and the operations of the structures `WFoamB.Asw` and `WFoamB.Aswo`
are computed on examples. In degree zero the auxiliary operations are those of the skeleta.
The relations kill and change signs as in the source, on elements of the structures: an arrow
with its head next to a cap is zero (`Asw_headCap_eq_zero`, `Aswo_headCap_eq_zero`), and moving
a tail across a wen negates an element that is not zero while moving a head keeps it
(`Asw_fr`); one instance each of TC, 4T and VI is checked in the last section
(`of_tc_three`, `of_fourT_three`, `of_vi_merge`).
An arrow whose tail stands next to a cap is an element of the space of arrow diagrams on its
skeleton that is not zero (`Canon.Lemmas.WFoam.TailCap`), while the arrow with its head next
to the cap is zero. The two terms of the unzip of a capped edge with an arrow tail are
linearly independent (`Canon.Lemmas.WFoam.TailCapUnzip`), so that the unzips and the
wenjugation of the diagrams with such a tail are computed on elements that are not zero.

The subspace that is divided out is the linear span of the relations
(`Canon.Lemmas.WFoam.RelSpan.Stable`: every operation sends a relation to a combination of
relations), so the space of arrow diagrams has the universal property of the quotient by the
relations alone. Placing the arrow diagrams on two strands on the two edges that merge at a
vertex is injective (`Canon.Lemmas.WFoam.VertexPushMap`, `Canon.Lemmas.WFoam.VertexPushWen`),
every arrow diagram on the skeleton of the vertex is the placing of a combination of diagrams
on two strands of the same degree (`Canon.Lemmas.WFoam.VertexOnto`,
`Canon.Lemmas.WFoam.VertexOntoWen`), and every diagram on two strands, placed on the vertex,
is an arrow diagram on its skeleton (`Canon.Lemmas.WFoam.PlaceVertexMem`): Lemma 4.6 of the
source, for orientable foams and for foams with wens. Likewise the arrow diagrams on the strand
with a wen are the diagrams on one strand placed after the wen
(`Canon.Lemmas.WFoam.WenStrand`, `Canon.Lemmas.WFoam.PlaceWenMem`). The arrow diagrams on the
capped strand
are the polynomials in the wheels with at least two spokes, and they are the diagrams on one
strand placed on it (Lemma 4.5, `Canon.Lemmas.WFoam.CappedWheels` and, with wens,
`Canon.Lemmas.WFoam.CappedWen`): there is none of degree one but zero, and those of degree two
form a space of dimension one. A wen passes a diagram with `n` arrows on a strand with the
sign `(-1)ⁿ`, and wenjugation multiplies a diagram with `n` arrows by `(-1)ⁿ`, in every
degree. The spaces of
arrow diagrams on different skeleta are told apart: by the numbers of ends, of vertices and of
caps in every degree
(`Canon.Lemmas.WFoam.ArrowOnSkeleton`), and in degree zero for any two skeleta
(`Canon.Lemmas.WFoam.SkeletonAugmentation`). The diagrams on which the unzips and
wenjugation are computed are shown to be elements of the spaces of arrow diagrams on their
skeleta, built from the generators by wiring diagrams, and the operations are evaluated on
these elements, with values that are not zero.
-/

namespace WFoamB

namespace ArrowFoamSanity

open Diagram ArrowSanity

variable (K : Type*) [Field K] (o : Bool)

/-! ### Classes of diagrams -/

/-- The class of a diagram is the image of the diagram with coefficient one. -/
theorem mk_single (d : Diagram Unit) :
    ArrowSpace.mk K o (Finsupp.single d 1) = ArrowSpace.of K o d :=
  rfl

/-- Every element of the space of arrow diagrams is the class of a combination of diagrams. -/
theorem mk_surjective : Function.Surjective (ArrowSpace.mk K o) :=
  Submodule.mkQ_surjective _

/-- The classes of the diagrams span the space of arrow diagrams. -/
theorem span_range_of : Submodule.span K (Set.range (ArrowSpace.of K o)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := mk_surjective K o x
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add]
    exact Submodule.add_mem _ hf hg
  | single d c =>
    have h : ArrowSpace.mk K o (Finsupp.single d c) = c • ArrowSpace.of K o d := by
      rw [← mk_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨d, rfl⟩)

/-- A relation is zero in the space of arrow diagrams. -/
theorem mk_eq_zero_of_mem (r : Diagram Unit →₀ K) (h : r ∈ ArrowRel K o) :
    ArrowSpace.mk K o r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (ArrowSpace.subset_ideal K o h)

/-! ### The relations hold between classes -/

/-- TC: two neighbouring tails may be exchanged. -/
theorem of_tc :
    ArrowSpace.of K o (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) =
      ArrowSpace.of K o
        (twoStrands [Mark.over 1, Mark.over 0] [Mark.under 0, Mark.under 1] 2) := by
  have h := mk_eq_zero_of_mem K o _ (tc_mem K o).2
  rwa [map_sub, mk_single, mk_single, sub_eq_zero] at h

/-- 4T: the commutator of a head with the tail of a second arrow is minus its commutator
with the head of that arrow. -/
theorem of_fourT :
    ArrowSpace.of K o
          (twoStrands [Mark.over 0, Mark.under 0, Mark.over 1] [Mark.under 1] 2) -
        ArrowSpace.of K o
          (twoStrands [Mark.over 0, Mark.over 1, Mark.under 0] [Mark.under 1] 2) +
      (ArrowSpace.of K o
          (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) -
        ArrowSpace.of K o
          (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 1, Mark.under 0] 2)) = 0 := by
  have h := mk_eq_zero_of_mem K o _ (fourT_mem K o).2
  rwa [map_add, map_sub, map_sub, mk_single, mk_single, mk_single, mk_single] at h

/-- RI: a short arrow equals its reverse. -/
theorem of_ri :
    ArrowSpace.of K o (strandWith [Mark.under 0, Mark.over 0] 1) =
      ArrowSpace.of K o (strandWith [Mark.over 0, Mark.under 0] 1) := by
  have h := mk_eq_zero_of_mem K o _ (ri_mem K o).2
  rwa [map_sub, mk_single, mk_single, sub_eq_zero] at h

/-- VI: an arrow tail on the stem of a vertex at which two edges merge is the sum of the same
tail on the inner edge and on the outer edge. -/
theorem of_vi :
    ArrowSpace.of K o (cappedVertex true [] [] [Mark.over 0, Mark.under 0] [] 1) =
      ArrowSpace.of K o (cappedVertex true [] [Mark.over 0] [Mark.under 0] [] 1) +
        ArrowSpace.of K o (cappedVertex true [Mark.over 0] [] [Mark.under 0] [] 1) := by
  have h := mk_eq_zero_of_mem K o _ (vi_mem K o).2
  rw [map_sub, map_add, mk_single, mk_single, mk_single, sub_eq_zero] at h
  exact h.symm

/-- VI with the head of the arrow on a further strand: an arrow tail on the stem of a vertex
at which two edges merge, next to the cap, is the sum of the same tail on the inner edge and
on the outer edge. Here no term is an instance of CP. -/
theorem of_vi_free :
    ArrowSpace.of K o (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1) =
      ArrowSpace.of K o (cappedVertex true [] [Mark.over 0] [] [Mark.under 0] 1) +
        ArrowSpace.of K o (cappedVertex true [Mark.over 0] [] [] [Mark.under 0] 1) := by
  have t : ArrowRel.viTerms (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1) 0
      (Mark.over 0) =
      [(-1, cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1),
        (1, cappedVertex true [] [Mark.over 0] [] [Mark.under 0] 1),
        (1, cappedVertex true [Mark.over 0] [] [] [Mark.under 0] 1)] := by
    decide
  have h : ArrowRel.formalSum K (ArrowRel.viTerms
      (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1) 0 (Mark.over 0)) ∈
      ArrowRel K o :=
    Or.inl (Or.inl (Or.inl (Or.inr ⟨_, 0, Mark.over 0, by decide, by decide, by decide,
      by decide, rfl⟩)))
  rw [t] at h
  have h0 := mk_eq_zero_of_mem K o _ h
  simp only [ArrowRel.formalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_neg, Int.cast_one, Finsupp.single_neg, add_zero, map_add, map_neg, mk_single] at h0
  rw [neg_add_eq_zero] at h0
  exact h0

/-- CP: a diagram with an arrow head next to a cap is zero. -/
theorem of_cp :
    ArrowSpace.of K o (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1) = 0 :=
  mk_eq_zero_of_mem K o _ (cp_mem K o)

/-- The class of a diagram does not depend on the numbering of its arrows. -/
theorem of_renumber :
    ArrowSpace.of K o (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) =
      ArrowSpace.of K o
        (twoStrands [Mark.over 1, Mark.over 0] [Mark.under 1, Mark.under 0] 2) := by
  have h := mk_eq_zero_of_mem K o _ (renumber_mem K o)
  rwa [map_sub, mk_single, mk_single, sub_eq_zero] at h

/-- FR: a wen and a neighbouring arrow tail anticommute, on skeleta with wens. -/
theorem of_fr_tail :
    ArrowSpace.of K false (strandWith [Mark.wen, Mark.over 0, Mark.under 0] 1) =
      -ArrowSpace.of K false (strandWith [Mark.over 0, Mark.wen, Mark.under 0] 1) := by
  have h := mk_eq_zero_of_mem K false _ (fr_tail_mem K)
  rwa [map_add, mk_single, mk_single, add_eq_zero_iff_eq_neg] at h

/-- FR: a wen and a neighbouring arrow head commute, on skeleta with wens. -/
theorem of_fr_head :
    ArrowSpace.of K false (strandWith [Mark.over 0, Mark.wen, Mark.under 0] 1) =
      ArrowSpace.of K false (strandWith [Mark.over 0, Mark.under 0, Mark.wen] 1) := by
  have h := mk_eq_zero_of_mem K false _ (fr_head_mem K)
  rwa [map_sub, mk_single, mk_single, sub_eq_zero] at h

/-- W²: two neighbouring wens cancel, on skeleta with wens. -/
theorem of_w2 :
    ArrowSpace.of K false (strandWith [Mark.wen, Mark.wen] 0) =
      ArrowSpace.of K false (strandWith [] 0) := by
  have h := mk_eq_zero_of_mem K false _ (w2_mem K)
  rwa [map_sub, mk_single, mk_single, sub_eq_zero] at h

/-- CW: a wen next to a cap is removed, on skeleta with wens. -/
theorem of_cw :
    ArrowSpace.of K false (cappedVertex true [] [] [Mark.wen] [] 0) =
      ArrowSpace.of K false (cappedVertex true [] [] [] [] 0) := by
  have h := mk_eq_zero_of_mem K false _ (cw_mem K)
  rwa [map_sub, mk_single, mk_single, sub_eq_zero] at h

/-- TV: three wens around a vertex are removed and the vertex changes type, on skeleta with
wens. -/
theorem of_tv :
    ArrowSpace.of K false (vertexWith true [Mark.wen] [Mark.wen] [Mark.wen]) =
      ArrowSpace.of K false (vertexWith false [] [] []) := by
  have h := mk_eq_zero_of_mem K false _ (tv_mem K).2
  rwa [map_sub, mk_single, mk_single, sub_eq_zero] at h

/-- The relation W², stated for the rational numbers on explicit diagrams: the class of a
strand with two wens is the class of the strand. -/
theorem of_w2_rat :
    ArrowSpace.of ℚ false
        (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.wen, Mark.wen], End.tangle 1)] [] []) =
      ArrowSpace.of ℚ false
        (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] []) :=
  of_w2 ℚ

/-! ### Arrow ends are pushed off the stem of a vertex -/

/-- The arrow diagrams on the skeleton of a generating vertex, shown for the vertex of the
first type at which two edges merge: the outer edge comes from the tangle end `0` with the
word `wo`, the inner edge from the tangle end `1` with the word `wi`, and the stem leaves to
the tangle end `2` with the word `ws`; the diagram has `n` arrows. -/
theorem vertexArrows_merge (ws wi wo : List Mark) (n : ℕ) :
    VertexArrows.diagram true true false false ws wi wo n =
      Diagram.mk 3 [true] 0 [(End.tangle 0, wo, End.leg 0 2), (End.tangle 1, wi, End.leg 0 1),
        (End.leg 0 0, ws, End.tangle 2)] [] (List.replicate n ()) :=
  rfl

/-- The same for the vertex of the second type at which an edge splits: the stem comes from
the tangle end `0`, the inner edge leaves to the tangle end `1` and the outer edge to the
tangle end `2`. -/
theorem vertexArrows_split (ws wi wo : List Mark) (n : ℕ) :
    VertexArrows.diagram false false true true ws wi wo n =
      Diagram.mk 3 [false] 0 [(End.tangle 0, ws, End.leg 0 0), (End.leg 0 1, wi, End.tangle 1),
        (End.leg 0 2, wo, End.tangle 2)] [] (List.replicate n ()) :=
  rfl

/-- Without marks and without arrows these diagrams are the generating vertices, of either
type and with every direction of the three edges. -/
theorem vertexArrows_nil (t a b c : Bool) :
    VertexArrows.diagram t a b c [] [] [] 0 =
      (foamGen (Sum.inl (Sum.inr (Sum.inl (t, a, b, c))))).mapChords fun _ => () := by
  cases t <;> cases a <;> cases b <;> cases c <;> rfl

/-- A short arrow on the stem of a vertex at which an edge splits is the sum of the four
arrows with their ends on the inner and the outer edge: VI moves the head, then the tail,
from the stem to the two other edges. -/
theorem of_vertex_short_arrow :
    ArrowSpace.of K o
        (VertexArrows.diagram false false true true [Mark.over 0, Mark.under 0] [] [] 1) =
      ArrowSpace.of K o
          (VertexArrows.diagram false false true true [] [Mark.over 0, Mark.under 0] [] 1) +
        ArrowSpace.of K o
          (VertexArrows.diagram false false true true [] [Mark.under 0] [Mark.over 0] 1) +
        (ArrowSpace.of K o
          (VertexArrows.diagram false false true true [] [Mark.over 0] [Mark.under 0] 1) +
        ArrowSpace.of K o
          (VertexArrows.diagram false false true true [] [] [Mark.over 0, Mark.under 0] 1)) := by
  have h1 := (VertexArrows.vi_stem (K := K) o false false true true 1 (Mark.under 0)
    [Mark.over 0] [] [] (by decide) (by decide)).2.2
  have h2 := (VertexArrows.vi_stem (K := K) o false false true true 1 (Mark.over 0)
    [] [Mark.under 0] [] (by decide) (by decide)).2.2
  have h3 := (VertexArrows.vi_stem (K := K) o false false true true 1 (Mark.over 0)
    [] [] [Mark.under 0] (by decide) (by decide)).2.2
  simp only [Bool.false_eq_true, if_false, if_true, Int.cast_one, Int.cast_neg, one_smul,
    neg_smul] at h1 h2 h3
  have key : ∀ x y z : ArrowSpace.Raw K o, x + (-y + -z) = 0 → x = y + z := fun x y z h => by
    rw [← sub_eq_zero, ← h]
    abel
  exact (key _ _ _ h1).trans (congrArg₂ (· + ·) (key _ _ _ h2) (key _ _ _ h3))

/-- The argument for Lemma 4.6 of the source: on the skeleton of a generating vertex, of
either type and with any directions of the edges, the class of an arrow diagram whose stem
carries no wen is a combination of the classes of the arrow diagrams with no arrow end on
the stem, all their arrow ends being on the inner and the outer edge. -/
theorem of_vertexArrows_mem_span (t a b c : Bool) (ws wi wo : List Mark) (n : ℕ)
    (hw : Mark.wen ∉ ws) (hd : (VertexArrows.diagram t a b c ws wi wo n).Valid) :
    ArrowSpace.of K o (VertexArrows.diagram t a b c ws wi wo n) ∈ Submodule.span K
      {x | ∃ wi' wo' : List Mark, (VertexArrows.diagram t a b c [] wi' wo' n).Valid ∧
        x = ArrowSpace.of K o (VertexArrows.diagram t a b c [] wi' wo' n)} :=
  VertexArrows.of_diagram_mem_span o t a b c n ws wi wo hw hd

/-! ### The augmentation -/

/-- The subspace that is divided out lies in the kernel of the augmentation of formal
combinations, which sends a valid diagram without arrow ends to `1` and the others to `0`. -/
theorem ideal_le_ker_augmentation :
    ArrowSpace.ideal K o ≤ LinearMap.ker (ArrowSpace.augmentation K) :=
  sInf_le ⟨ArrowSpace.rel_subset_ker_augmentation K o, ArrowSpace.stable_ker_augmentation K⟩

/-- The augmentation is well defined on the space of arrow diagrams: there is a linear
functional that takes the value `1` on the class of every valid diagram all of whose marks
are wens, and the value `0` on the class of every diagram that is not valid or has an arrow
end. -/
theorem exists_augmentation :
    ∃ φ : ArrowSpace.Raw K o →ₗ[K] K, ∀ d : Diagram Unit,
      (d.Valid → (∀ m ∈ d.marks, m = Mark.wen) → φ (ArrowSpace.of K o d) = 1) ∧
        ((¬d.Valid ∨ ∃ m ∈ d.marks, m ≠ Mark.wen) → φ (ArrowSpace.of K o d) = 0) := by
  refine ⟨(ArrowSpace.ideal K o).liftQ (ArrowSpace.augmentation K)
    (ideal_le_ker_augmentation K o), fun d => ⟨fun hv h => ?_, fun h => ?_⟩⟩
  · change ArrowSpace.augmentation K (Finsupp.single d 1) = 1
    rw [ArrowSpace.augmentation_single, if_pos ⟨hv, h⟩]
  · change ArrowSpace.augmentation K (Finsupp.single d 1) = 0
    rw [ArrowSpace.augmentation_single, if_neg]
    rcases h with h | ⟨m, hm, hne⟩
    · exact fun hb => h hb.1
    · exact fun hb => hne (hb.2 m hm)

/-- The class of a valid diagram without arrows is not a multiple of the class of a diagram
with an arrow; in particular it is not zero, and the space of arrow diagrams is not trivial. -/
theorem of_ne_smul_of (d d' : Diagram Unit) (hv : d.Valid) (h : ∀ m ∈ d.marks, m = Mark.wen)
    (h' : ∃ m ∈ d'.marks, m ≠ Mark.wen) (c : K) :
    ArrowSpace.of K o d ≠ c • ArrowSpace.of K o d' := by
  obtain ⟨φ, hφ⟩ := exists_augmentation K o
  intro he
  have h1 := congrArg φ he
  rw [map_smul, (hφ d).1 hv h, (hφ d').2 (Or.inr h'), smul_zero] at h1
  exact one_ne_zero h1

/-- The class of the empty diagram is not zero. -/
theorem of_empty_ne_zero : ArrowSpace.of K o Diagram.empty ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_augmentation K o
  intro he
  have h1 := congrArg φ he
  rw [(hφ Diagram.empty).1 (by decide) (by decide), map_zero] at h1
  exact one_ne_zero h1

/-- A strand with a short arrow is not equivalent to the strand without it. -/
theorem of_strand_ne_of_arrow :
    ArrowSpace.of K o (strandWith [] 0) ≠
      ArrowSpace.of K o (strandWith [Mark.over 0, Mark.under 0] 1) := by
  have h := of_ne_smul_of K o (strandWith [] 0) (strandWith [Mark.over 0, Mark.under 0] 1)
    (by decide) (by decide) ⟨Mark.over 0, by decide, by decide⟩ 1
  rwa [one_smul] at h

/-- The class of a valid diagram without arrows has no torsion: a multiple of it vanishes
only when the coefficient does. -/
theorem smul_of_eq_zero (d : Diagram Unit) (hv : d.Valid) (h : ∀ m ∈ d.marks, m = Mark.wen)
    (c : K) (hc : c • ArrowSpace.of K o d = 0) : c = 0 := by
  obtain ⟨φ, hφ⟩ := exists_augmentation K o
  have h1 := congrArg φ hc
  rwa [map_smul, (hφ d).1 hv h, map_zero, smul_eq_mul, mul_one] at h1

/-! ### The operations on formal combinations are taken on valid diagrams -/

/-- A tuple that is not a valid diagram: its strand runs into the stem of a vertex that is
not there. -/
def strayLeg : Diagram Unit :=
  Diagram.mk 1 [] 0 [(End.tangle 0, [], End.leg 0 0)] [] []

/-- The terms of an operation are kept to valid diagrams: no term on a tuple that is not a
valid diagram; the diagram itself when one of the terms is not valid; the terms otherwise. -/
theorem guard_values :
    ArrowSpace.guard strayLeg [(1, strandWith [] 0)] = [] ∧
      ArrowSpace.guard (strandWith [] 0) [(1, strandWith [Mark.wen] 0), (1, strayLeg)] =
        [(1, strandWith [] 0)] ∧
      ArrowSpace.guard (strandWith [] 0) [(1, strandWith [Mark.wen] 0), (-1, strandWith [] 0)] =
        [(1, strandWith [Mark.wen] 0), (-1, strandWith [] 0)] := by
  decide

/-- The disjoint union is taken of valid diagrams only: no term when one of the two is not a
valid diagram, and otherwise the disjoint union, the second diagram numbered after the
first. -/
theorem juxtTerms_values :
    ArrowSpace.juxtTerms strayLeg (strandWith [] 0) = [] ∧
      ArrowSpace.juxtTerms (strandWith [] 0) strayLeg = [] ∧
      ArrowSpace.juxtTerms (strandWith [Mark.over 0, Mark.under 0] 1) (strandWith [] 0) =
        [(1, Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.tangle 1),
          (End.tangle 2, [], End.tangle 3)] [] [()])] := by
  decide

/-- The combination with no term is zero. -/
theorem formalSum_nil : ArrowRel.formalSum K [] = 0 :=
  rfl

/-- The operations on formal combinations send a tuple that is not a valid diagram to zero:
the auxiliary operations, the action of a wiring diagram, and the disjoint union with any
combination on either side. -/
theorem lin_of_not_valid {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) (i : (End ⊕ End ⊕ End) ⊕ Unit) (d : Diagram Unit)
    (hd : ¬d.Valid) (x : Diagram Unit →₀ K) :
    ArrowSpace.auxLin K i (Finsupp.single d 1) = 0 ∧
      ArrowSpace.rewireLin K W (Finsupp.single d 1) = 0 ∧
      ArrowSpace.juxtLin K (Finsupp.single d 1) x = 0 ∧
      ArrowSpace.juxtLin K x (Finsupp.single d 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ArrowSpace.auxLin
    rw [Finsupp.linearCombination_single, one_smul, ArrowSpace.guard, if_neg hd,
      formalSum_nil K]
  · unfold ArrowSpace.rewireLin
    rw [Finsupp.linearCombination_single, one_smul, ArrowSpace.guard, if_neg hd,
      formalSum_nil K]
  · unfold ArrowSpace.juxtLin
    rw [Finsupp.linearCombination_single, one_smul]
    induction x using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add f g hf hg => rw [map_add, hf, hg, add_zero]
    | single b r =>
      rw [Finsupp.linearCombination_single, ArrowSpace.juxtTerms, if_neg fun h => hd h.1,
        formalSum_nil K, smul_zero]
  · unfold ArrowSpace.juxtLin
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
    | single b r =>
      rw [Finsupp.linearCombination_single, LinearMap.smul_apply,
        Finsupp.linearCombination_single, one_smul, ArrowSpace.juxtTerms,
        if_neg fun h => hd h.2, formalSum_nil K, smul_zero]

/-- A valid diagram is sent by an auxiliary operation to the signed sum of the diagrams that
the operation gives on diagrams: here the two lifts of an arrow head on an unzipped capped
edge. -/
theorem auxLin_unzip_disc :
    ArrowSpace.auxLin K (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (Finsupp.single (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1) 1) =
      Finsupp.single (twoCaps [] [Mark.under 0] [Mark.over 0] 1) 1 +
        Finsupp.single (twoCaps [Mark.under 0] [] [Mark.over 0] 1) 1 := by
  have h : ArrowSpace.guard (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1)
      (ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1)) =
      [(1, twoCaps [] [Mark.under 0] [Mark.over 0] 1),
        (1, twoCaps [Mark.under 0] [] [Mark.over 0] 1)] := by
    decide
  unfold ArrowSpace.auxLin
  rw [Finsupp.linearCombination_single, one_smul, h]
  simp [ArrowRel.formalSum]

/-- A tuple that is not a valid diagram: a strand from the stem of a second vertex, which is
not there, into the stem of a vertex whose two other edges run to the boundary. -/
def hookLeft : Diagram Unit :=
  Diagram.mk 2 [false] 0 [(End.leg 1 0, [], End.leg 0 0), (End.leg 0 1, [], End.tangle 0),
    (End.leg 0 2, [], End.tangle 1)] [] []

/-- A tuple that is not a valid diagram: a vertex with two edges from the boundary and no
stem. -/
def hookRight : Diagram Unit :=
  Diagram.mk 2 [true] 0 [(End.tangle 0, [], End.leg 0 1), (End.tangle 1, [], End.leg 0 2)] [] []

/-- A vertex with its three edges to the boundary, the outer edge with the word `wo`, the
inner edge with the word `wi` and the stem with the word `ws`, and a strand with the tail of
the only arrow. -/
def vertexTail (wo wi ws : List Mark) : Diagram Unit :=
  Diagram.mk 5 [true] 0 [(End.tangle 0, wo, End.leg 0 2), (End.tangle 1, wi, End.leg 0 1),
    (End.leg 0 0, ws, End.tangle 2), (End.tangle 3, [Mark.over 0], End.tangle 4)] [] [()]

/-- Two long strands with the words `wo` and `wi`, a vertex with its three edges to the
boundary, the stem with the word `ws`, and a strand with the tail of the only arrow. -/
def strandsVertexTail (wo wi ws : List Mark) : Diagram Unit :=
  Diagram.mk 9 [true] 0 [(End.tangle 2, wo, End.tangle 1), (End.tangle 3, wi, End.tangle 0),
    (End.leg 0 0, ws, End.tangle 4), (End.tangle 5, [Mark.over 0], End.tangle 6),
    (End.tangle 7, [], End.leg 0 1), (End.tangle 8, [], End.leg 0 2)] [] [()]

/-- Why the operations are taken on valid diagrams only. Between two tuples that are not
valid diagrams, the unzip on raw tuples sends the three terms of a VI relation, the head of
an arrow on the three edges at a vertex, to three valid diagrams with the head on the stem of
a vertex and on two long strands that do not meet it: their signed sum is not a relation of
arrow diagrams. The operations on formal combinations send such a context to zero. -/
theorem invalid_context :
    ¬hookLeft.Valid ∧ ¬hookRight.Valid ∧
      (∀ p ∈ [(([] : List Mark), ([] : List Mark), [Mark.under 0]),
          ([], [Mark.under 0], []), ([Mark.under 0], [], [])],
        (vertexTail p.1 p.2.1 p.2.2).Valid ∧ (strandsVertexTail p.1 p.2.1 p.2.2).Valid ∧
          ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 1 0))))
              (Diagram.juxt hookLeft (Diagram.juxt (vertexTail p.1 p.2.1 p.2.2) hookRight)) =
            [(1, strandsVertexTail p.1 p.2.1 p.2.2)]) ∧
      ∀ x : Diagram Unit →₀ K,
        ArrowSpace.juxtLin K (Finsupp.single hookLeft 1) x = 0 ∧
          ArrowSpace.juxtLin K x (Finsupp.single hookRight 1) = 0 := by
  refine ⟨by decide, by decide, by decide, fun x => ⟨?_, ?_⟩⟩
  · exact (lin_of_not_valid K (WiringDiagram.ofList [1, 0] 0 (by decide) :
      WiringDiagram [[false, true]] []) (Sum.inr ()) hookLeft (by decide) x).2.2.1
  · exact (lin_of_not_valid K (WiringDiagram.ofList [1, 0] 0 (by decide) :
      WiringDiagram [[false, true]] []) (Sum.inr ()) hookRight (by decide) x).2.2.2

/-! ### The operations on classes -/

/-- The combination with the single term `d`, with the sign `1`, is the diagram `d`. -/
theorem formalSum_singleton (d : Diagram Unit) :
    ArrowRel.formalSum K [(1, d)] = Finsupp.single d 1 := by
  simp [ArrowRel.formalSum]

/-- An auxiliary operation on the class of a diagram: the signed sum of the diagrams that
the operation gives, kept to valid diagrams. -/
theorem aux_of_guard (i : (End ⊕ End ⊕ End) ⊕ Unit) (d : Diagram Unit) :
    ArrowSpace.aux K o i (ArrowSpace.of K o d) =
      ArrowSpace.mk K o (ArrowRel.formalSum K (ArrowSpace.guard d (ArrowOp.aux i d))) := by
  change ArrowSpace.mk K o (ArrowSpace.auxLin K i (Finsupp.single d 1)) = _
  unfold ArrowSpace.auxLin
  rw [Finsupp.linearCombination_single, one_smul]

/-- The action of a wiring diagram on the class of a diagram: the diagram that the wiring
diagram gives, kept to valid diagrams. -/
theorem rewire_of_guard {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    (d : Diagram Unit) :
    ArrowSpace.rewire K o W (ArrowSpace.of K o d) = ArrowSpace.mk K o
      (ArrowRel.formalSum K (ArrowSpace.guard d [(1, Diagram.rewire W d)])) := by
  change ArrowSpace.mk K o (ArrowSpace.rewireLin K W (Finsupp.single d 1)) = _
  unfold ArrowSpace.rewireLin
  rw [Finsupp.linearCombination_single, one_smul]

/-- The disjoint union of the classes of two diagrams is the class of their disjoint union
when both are valid, and zero otherwise. -/
theorem juxt_of_ite (a b : Diagram Unit) :
    ArrowSpace.juxt K o (ArrowSpace.of K o a) (ArrowSpace.of K o b) =
      if a.Valid ∧ b.Valid then ArrowSpace.of K o (Diagram.juxt a b) else 0 := by
  change ArrowSpace.mk K o
    (ArrowSpace.juxtLin K (Finsupp.single a 1) (Finsupp.single b 1)) = _
  unfold ArrowSpace.juxtLin
  rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul,
    ArrowSpace.juxtTerms]
  split_ifs
  · rw [formalSum_singleton]
    rfl
  · exact map_zero _

/-- Every term of an auxiliary operation on a valid diagram is a valid diagram, so the case
in which the diagram itself would be returned does not occur: on a valid diagram the terms
kept are the terms of the operation. -/
theorem guard_aux_of_valid (i : (End ⊕ End ⊕ End) ⊕ Unit) (d : Diagram Unit) (hd : d.Valid) :
    ArrowSpace.guard d (ArrowOp.aux i d) = ArrowOp.aux i d := by
  rw [ArrowSpace.guard, if_pos hd, if_pos fun t ht => ArrowOp.valid_of_mem_aux hd i ht]

/-- The diagram that a wiring diagram gives from a valid diagram is valid, so here too the
case in which the diagram itself would be returned does not occur. -/
theorem guard_rewire_of_valid {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) (d : Diagram Unit) (hd : d.Valid) :
    ArrowSpace.guard d [(1, Diagram.rewire W d)] = [(1, Diagram.rewire W d)] := by
  have h' : ∀ t ∈ [((1 : ℤ), Diagram.rewire W d)], t.2.Valid := fun t ht => by
    rw [List.mem_singleton.1 ht]
    exact hd.rewire W
  rw [ArrowSpace.guard, if_pos hd, if_pos h']

/-- An auxiliary operation acts on the class of a valid diagram as it acts on the diagram. -/
theorem aux_of (i : (End ⊕ End ⊕ End) ⊕ Unit) (d : Diagram Unit) (hd : d.Valid) :
    ArrowSpace.aux K o i (ArrowSpace.of K o d) =
      ArrowSpace.mk K o (ArrowRel.formalSum K (ArrowOp.aux i d)) := by
  rw [aux_of_guard, guard_aux_of_valid i d hd]

/-- A wiring diagram acts on the class of a valid diagram as it acts on the diagram. -/
theorem rewire_of {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    (d : Diagram Unit) (hd : d.Valid) :
    ArrowSpace.rewire K o W (ArrowSpace.of K o d) = ArrowSpace.of K o (Diagram.rewire W d) := by
  rw [rewire_of_guard, guard_rewire_of_valid W d hd, formalSum_singleton]
  rfl

/-- The disjoint union of the classes of two valid diagrams is the class of their disjoint
union. -/
theorem juxt_of (a b : Diagram Unit) (ha : a.Valid) (hb : b.Valid) :
    ArrowSpace.juxt K o (ArrowSpace.of K o a) (ArrowSpace.of K o b) =
      ArrowSpace.of K o (Diagram.juxt a b) := by
  rw [juxt_of_ite, if_pos ⟨ha, hb⟩]

/-- The operations send the class of a diagram that is not valid to zero: such a diagram is
never the context of a relation. -/
theorem op_of_not_valid {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    (i : (End ⊕ End ⊕ End) ⊕ Unit) (d : Diagram Unit) (hd : ¬d.Valid) (x : ArrowSpace.Raw K o) :
    ArrowSpace.aux K o i (ArrowSpace.of K o d) = 0 ∧
      ArrowSpace.rewire K o W (ArrowSpace.of K o d) = 0 ∧
      ArrowSpace.juxt K o (ArrowSpace.of K o d) x = 0 ∧
      ArrowSpace.juxt K o x (ArrowSpace.of K o d) = 0 := by
  have h0 : ArrowSpace.mk K o (ArrowRel.formalSum K []) = 0 := map_zero _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [aux_of_guard, ArrowSpace.guard, if_neg hd, h0]
  · rw [rewire_of_guard, ArrowSpace.guard, if_neg hd, h0]
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    induction y using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add f g hf hg =>
      rw [map_add, map_add, hf, hg, add_zero]
    | single b r =>
      have hb : (ArrowSpace.ideal K o).mkQ (Finsupp.single b r) = r • ArrowSpace.of K o b := by
        change _ = r • (ArrowSpace.ideal K o).mkQ (Finsupp.single b 1)
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hb, map_smul, juxt_of_ite, if_neg fun hh => hd hh.1, smul_zero]
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
    | add f g hf hg =>
      rw [map_add, map_add, LinearMap.add_apply, hf, hg, add_zero]
    | single b r =>
      have hb : (ArrowSpace.ideal K o).mkQ (Finsupp.single b r) = r • ArrowSpace.of K o b := by
        change _ = r • (ArrowSpace.ideal K o).mkQ (Finsupp.single b 1)
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hb, map_smul, LinearMap.smul_apply, juxt_of_ite, if_neg fun hh => hd hh.2, smul_zero]

/-- The disjoint union of two single arrows has two arrows, those of the second diagram
renumbered after those of the first. -/
theorem juxt_of_arrows :
    ArrowSpace.juxt K o (ArrowSpace.of K o (strandWith [Mark.over 0, Mark.under 0] 1))
        (ArrowSpace.of K o (strandWith [Mark.under 0, Mark.over 0] 1)) =
      ArrowSpace.of K o
        (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.tangle 1),
          (End.tangle 2, [Mark.under 1, Mark.over 1], End.tangle 3)] [] [(), ()]) := by
  rw [juxt_of K o _ _ (by decide) (by decide)]
  exact congrArg _ (by decide)

/-- The disjoint union of no classes is the class of the empty diagram, and the disjoint
union of a list is that of its head with the disjoint union of its tail. -/
theorem juxtAll_nil_cons (x : ArrowSpace.Raw K o) (l : List (ArrowSpace.Raw K o)) :
    ArrowSpace.juxtAll K o [] = ArrowSpace.of K o Diagram.empty ∧
      ArrowSpace.juxtAll K o (x :: l) = ArrowSpace.juxt K o x (ArrowSpace.juxtAll K o l) :=
  ⟨rfl, rfl⟩

/-- The closure of a strand with a short arrow is a circle with a short arrow. -/
theorem rewire_closure :
    ArrowSpace.rewire K o
        (WiringDiagram.ofList [1, 0] 0 (by decide) : WiringDiagram [[false, true]] [])
        (ArrowSpace.of K o (strandWith [Mark.over 0, Mark.under 0] 1)) =
      ArrowSpace.of K o
        (Diagram.mk 0 [] 0 [] [[Mark.over 0, Mark.under 0]] [()]) := by
  rw [rewire_of _ _ _ _ (by decide)]
  exact congrArg _ (by decide)

/-! ### The operations of the structures -/

/-- A wiring diagram without inputs gives the sequence whose only term, in degree `0`, is
its action on the empty diagram. -/
theorem wire_nil {out : List Bool} (W : WiringDiagram [] out)
    (x : Fin 0 → ℕ → ArrowSpace.Raw K o) :
    ArrowSpace.wire K o W x =
      Pi.single 0 (ArrowSpace.rewire K o W (ArrowSpace.of K o Diagram.empty)) := by
  funext m
  unfold ArrowSpace.wire
  cases m with
  | zero =>
    rw [Finset.Nat.antidiagonalTuple_zero_zero, Finset.sum_singleton, Pi.single_eq_same]
    rfl
  | succ m =>
    rw [Finset.Nat.antidiagonalTuple_zero_succ, Finset.sum_empty,
      Pi.single_eq_of_ne (Nat.succ_ne_zero m)]

/-- A wiring diagram with one input acts degree by degree. -/
theorem wire_one {i : List Bool} {out : List Bool} (W : WiringDiagram [i] out)
    (x : Fin 1 → ℕ → ArrowSpace.Raw K o) (m : ℕ) :
    ArrowSpace.wire K o W x m =
      ArrowSpace.rewire K o W
        (ArrowSpace.juxt K o (x 0 m) (ArrowSpace.of K o Diagram.empty)) := by
  unfold ArrowSpace.wire
  rw [Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton]
  rfl

/-- A wiring diagram with two inputs: the term of degree `m` is the sum, over the ways to
write `m` as a sum of two degrees, of its action on the disjoint union of the terms of
these degrees. -/
theorem wire_two {i j : List Bool} {out : List Bool} (W : WiringDiagram [i, j] out)
    (x : Fin 2 → ℕ → ArrowSpace.Raw K o) (m : ℕ) :
    ArrowSpace.wire K o W x m =
      ∑ p ∈ Finset.antidiagonal m,
        ArrowSpace.rewire K o W (ArrowSpace.juxt K o (x 0 p.1)
          (ArrowSpace.juxt K o (x 1 p.2) (ArrowSpace.of K o Diagram.empty))) := by
  unfold ArrowSpace.wire
  rw [Finset.Nat.antidiagonalTuple_two, Finset.sum_map]
  rfl

/-! ### The spaces of arrow diagrams on a skeleton -/

/-- The single arrow is an arrow diagram with one arrow on the skeleton of a crossing, of
either sign: its class lies in the space of degree one on that skeleton. -/
theorem arrow_mem (s : Bool) :
    ArrowSpace.of K false (twoStrands [Mark.over 0] [Mark.under 0] 1) ∈
      ArrowSpace.part K false (wTF.gen (Sum.inl (Sum.inl s))).1 1 :=
  Submodule.mem_map_of_mem
    (ArrowSpace.gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen _ _ Sum.inl
      (Sum.inl (Sum.inl s)))

/-- The vertex of either type, without arrows, is an arrow diagram of degree zero on its own
skeleton. -/
theorem vertex_mem (t : Bool) :
    ArrowSpace.of K false (vertex t) ∈
      ArrowSpace.part K false (wTF.gen (Sum.inl (Sum.inr (Sum.inl (t, t, !t, !t))))).1 0 :=
  Submodule.mem_map_of_mem
    (ArrowSpace.gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen _ _ Sum.inl
      (Sum.inl (Sum.inr (Sum.inl (t, t, !t, !t)))))

/-- The single arrow on the skeleton of the crossing of sign `s`, as an element of degree one
of the space of arrow diagrams on that skeleton. -/
noncomputable def arrow (s : Bool) : ArrowSpace K false (wTF.gen (Sum.inl (Sum.inl s))).1 1 :=
  ⟨ArrowSpace.of K false (twoStrands [Mark.over 0] [Mark.under 0] 1), arrow_mem K s⟩

/-- The vertex of type `t`, as an element of degree zero of the space of arrow diagrams on
its skeleton. -/
noncomputable def vertexElt (t : Bool) :
    ArrowSpace K false (wTF.gen (Sum.inl (Sum.inr (Sum.inl (t, t, !t, !t))))).1 0 :=
  ⟨ArrowSpace.of K false (vertex t), vertex_mem K t⟩

/-- The augmentation of a disjoint union of a list of combinations is the product of their
augmentations. -/
theorem augmentation_foldr_juxtLin (l : List (Diagram Unit →₀ K)) (e : Diagram Unit →₀ K) :
    ArrowSpace.augmentation K (l.foldr (fun x z => ArrowSpace.juxtLin K x z) e) =
      (l.map (ArrowSpace.augmentation K)).prod * ArrowSpace.augmentation K e := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.foldr_cons, ArrowSpace.augmentation_juxtLin, ih, List.map_cons, List.prod_cons,
      mul_assoc]

/-- The combinations of arrow diagrams with at least one arrow on a skeleton are killed by
the augmentation, whenever the generators with a crossing have an arrow end. -/
theorem augmentation_combOn_succ {S γ κ : Type} (k : γ → S) (G : γ → Diagram Bool)
    (W : (Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) → List S → S)
    (U : κ → S → S) (a : κ → (End ⊕ End ⊕ End) ⊕ Unit)
    (hG : ∀ g, (G g).chords.length ≠ 0 → ¬((G g).mapChords fun _ => ()).Bare) (s : S) (m : ℕ)
    (x : Diagram Unit →₀ K) (hx : x ∈ ArrowSpace.combOn K k G W U a s (m + 1)) :
    ArrowSpace.augmentation K x = 0 := by
  have h := ArrowSpace.mem_combOn_iff.1 hx
    (fun _ n => if n = 0 then ⊤ else LinearMap.ker (ArrowSpace.augmentation K)) ?_ ?_ ?_
  · rw [if_neg (Nat.succ_ne_zero m)] at h
    exact LinearMap.mem_ker.1 h
  · intro g
    by_cases hg : (G g).chords.length = 0
    · rw [if_pos hg]
      exact Submodule.mem_top
    · rw [if_neg hg, LinearMap.mem_ker, ArrowSpace.augmentation_single,
        if_neg fun hh => hG g hg hh.2]
  · intro D l t y hy
    by_cases ht : ∑ i, t i = 0
    · rw [if_pos ht]
      exact Submodule.mem_top
    · rw [if_neg ht, LinearMap.mem_ker, ArrowSpace.augmentation_rewireLin,
        augmentation_foldr_juxtLin]
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
      have hyi := hy i
      rw [if_neg hi, LinearMap.mem_ker] at hyi
      rw [List.prod_eq_zero, zero_mul]
      rw [List.map_ofFn]
      exact (List.mem_ofFn' _ _).2 ⟨i, hyi⟩
  · intro i s n y hy
    by_cases hn : n = 0
    · rw [if_pos hn]
      exact Submodule.mem_top
    · rw [if_neg hn, LinearMap.mem_ker] at hy ⊢
      rw [ArrowSpace.augmentation_auxLin, hy]

/-- The augmentation vanishes on the arrow diagrams of positive degree on every skeleton: the
linear functional on the classes of all diagrams that is `1` on the valid diagrams without
arrows and `0` on the others is zero on every element of positive degree of the spaces of
arrow diagrams. -/
theorem exists_augmentation_part :
    ∃ φ : ArrowSpace.Raw K o →ₗ[K] K,
      (∀ d : Diagram Unit,
        (d.Valid → (∀ m ∈ d.marks, m = Mark.wen) → φ (ArrowSpace.of K o d) = 1) ∧
        ((¬d.Valid ∨ ∃ m ∈ d.marks, m ≠ Mark.wen) → φ (ArrowSpace.of K o d) = 0)) ∧
      ∀ (s : (foamSig o).Kind) (m : ℕ) (y : ArrowSpace K o s (m + 1)), φ y.1 = 0 := by
  refine ⟨(ArrowSpace.ideal K o).liftQ (ArrowSpace.augmentation K)
    (ideal_le_ker_augmentation K o), fun d => ⟨fun hv h => ?_, fun h => ?_⟩, fun s m y => ?_⟩
  · change ArrowSpace.augmentation K (Finsupp.single d 1) = 1
    rw [ArrowSpace.augmentation_single, if_pos ⟨hv, h⟩]
  · change ArrowSpace.augmentation K (Finsupp.single d 1) = 0
    rw [ArrowSpace.augmentation_single, if_neg]
    rcases h with h | ⟨m, hm, hne⟩
    · exact fun hb => h hb.1
    · exact fun hb => hne (hb.2 m hm)
  · have hy := y.2
    cases o with
    | false =>
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.1 hy
      rw [← hxy]
      change ArrowSpace.augmentation K x = 0
      refine augmentation_combOn_succ K _ foamGen _ _ _ (fun g hg => ?_) s m x hx
      rcases g with ((b | b | _) | _)
      · cases b <;> decide
      · exact absurd rfl hg
      · exact absurd rfl hg
      · exact absurd rfl hg
    | true =>
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.1 hy
      rw [← hxy]
      change ArrowSpace.augmentation K x = 0
      refine augmentation_combOn_succ K _ (fun g => foamGen (Sum.inl g)) _ _ _
        (fun g hg => ?_) s m x hx
      rcases g with (b | b | _)
      · cases b <;> decide
      · exact absurd rfl hg
      · exact absurd rfl hg

/-- A diagram without arrows is not an arrow diagram of positive degree, on any skeleton: the
spaces of different degrees are told apart. -/
theorem of_not_mem_part_succ (d : Diagram Unit) (hv : d.Valid)
    (h : ∀ m ∈ d.marks, m = Mark.wen) (s : (foamSig o).Kind) (m : ℕ) :
    ArrowSpace.of K o d ∉ ArrowSpace.part K o s (m + 1) := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_augmentation_part K o
  intro hd
  have h1 := hφ' s m ⟨_, hd⟩
  rw [(hφ d).1 hv h] at h1
  exact one_ne_zero h1

/-- The vertex is a nonzero element of degree zero on its skeleton, and its class is not an
element of positive degree on any skeleton. -/
theorem vertexElt_ne_zero (t : Bool) :
    vertexElt K t ≠ 0 ∧ ∀ (s : skeletonSig.Kind) (m : ℕ),
      (vertexElt K t).1 ∉ ArrowSpace.part K false s (m + 1) := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_augmentation K false
    have h1 : φ (vertexElt K t).1 = 0 := by
      rw [h]
      exact map_zero φ
    have h2 : φ (ArrowSpace.of K false (vertex t)) = 1 :=
      (hφ _).1 (by cases t <;> decide) (by cases t <;> decide)
    exact one_ne_zero (h2.symm.trans h1)
  · intro s m
    exact of_not_mem_part_succ K false (vertex t) (by cases t <;> decide)
      (by cases t <;> decide) s m

/-! ### The structures -/

/-- One sequence as the input of an operation of `𝒜ˢʷ` with one input. -/
def input {α : skeletonSig.Kind} (y : ∀ m, ArrowSpace K false α m) :
    ∀ i : Fin [α].length, ∀ m, ArrowSpace K false ([α].get i) m
  | ⟨0, _⟩ => y

/-- Two sequences as the inputs of an operation of `𝒜ˢʷ` with two inputs. -/
def input₂ {α β : skeletonSig.Kind} (y : ∀ m, ArrowSpace K false α m)
    (z : ∀ m, ArrowSpace K false β m) :
    ∀ i : Fin [α, β].length, ∀ m, ArrowSpace K false ([α, β].get i) m
  | ⟨0, _⟩ => y
  | ⟨1, _⟩ => z

/-- One sequence as the input of an operation with one input of the structure for orientable
foams. -/
def inputO {α : oSkeletonSig.Kind} (y : ∀ m, ArrowSpace K true α m) :
    ∀ i : Fin [α].length, ∀ m, ArrowSpace K true ([α].get i) m
  | ⟨0, _⟩ => y

/-- The objects of `𝒜ˢʷ` on a skeleton are the sequences, by degree, of elements of the spaces
of arrow diagrams with wens on that skeleton. -/
theorem Asw_obj (α : skeletonSig.Kind) : (Asw K).Obj α = ∀ m, ArrowSpace K false α m :=
  rfl

/-- An auxiliary operation of `𝒜ˢʷ` acts on a sequence degree by degree, on the classes. -/
theorem Asw_op_aux (i : End ⊕ End ⊕ End) (α : skeletonSig.Kind)
    (y : ∀ m, ArrowSpace K false α m) (m : ℕ) :
    ((Asw K).op (Sum.inr (i, α)) (input K y) m).1 =
      ArrowSpace.aux K false (Sum.inl i) (y m).1 :=
  rfl

/-- An auxiliary operation of the structure for orientable foams acts on a sequence degree by
degree; the operation symbols include wenjugation. -/
theorem Aswo_op_aux (i : (End ⊕ End ⊕ End) ⊕ Unit) (α : oSkeletonSig.Kind)
    (y : ∀ m, ArrowSpace K true α m) (m : ℕ) :
    ((Aswo K).op (Sum.inr (i, α)) (inputO K y) m).1 = ArrowSpace.aux K true i (y m).1 :=
  rfl

/-- In `𝒜ˢʷ` the orientation switch of the strand that carries the tail of the single arrow
reverses the strand and changes the sign. -/
theorem Asw_op_switch (s : Bool) :
    ((Asw K).op (Sum.inr (Sum.inl (End.tangle 0), (wTF.gen (Sum.inl (Sum.inl s))).1))
        (input K (Pi.single 1 (arrow K s))) 1).1 =
      -ArrowSpace.of K false
        (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
          (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()]) := by
  refine (Asw_op_aux K _ _ _ 1).trans ?_
  rw [Pi.single_eq_same]
  change ArrowSpace.aux K false _ (ArrowSpace.of K false _) = _
  rw [aux_of _ _ _ _ (by decide), aux_switch_one_end]
  simp [ArrowRel.formalSum, ← mk_single]

/-- In `𝒜ˢʷ` the deletion of a strand that carries an end of the single arrow gives zero. -/
theorem Asw_op_delete_arrow (s : Bool) :
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inr (End.tangle 0)), (wTF.gen (Sum.inl (Sum.inl s))).1))
        (input K (Pi.single 1 (arrow K s))) 1).1 = 0 := by
  refine (Asw_op_aux K _ _ _ 1).trans ?_
  rw [Pi.single_eq_same]
  change ArrowSpace.aux K false _ (ArrowSpace.of K false _) = _
  rw [aux_of _ _ _ _ (by decide), aux_delete_arrow]
  simp [ArrowRel.formalSum]

/-- In `𝒜ˢʷ` the unzip of a capped edge with one arrow head is the sum of the two diagrams
with the head on one of the two copies: for every element of degree one whose class is that
of the diagram. -/
theorem Asw_op_unzip (α : skeletonSig.Kind) (y : ArrowSpace K false α 1)
    (hy : y.1 =
      ArrowSpace.of K false (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1)) :
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inl (End.leg 0 0)), α))
        (input K (Pi.single 1 y)) 1).1 =
      ArrowSpace.of K false (twoCaps [] [Mark.under 0] [Mark.over 0] 1) +
        ArrowSpace.of K false (twoCaps [Mark.under 0] [] [Mark.over 0] 1) := by
  rw [Asw_op_aux, Pi.single_eq_same, hy, aux_of _ _ _ _ (by decide), aux_unzip_disc]
  simp [ArrowRel.formalSum, ← mk_single]

/-- In `𝒜ˢʷ` a capped edge with a wen is unzipped with the same value as after the wen is
removed by CW, as the note on wens in Section 4.2.4 of the source says: both copies get the
wen, and this is the class of the two copies without wens. -/
theorem Asw_op_unzip_wen (α : skeletonSig.Kind) (y : ArrowSpace K false α 0)
    (hy : y.1 = ArrowSpace.of K false (cappedVertex true [] [] [Mark.wen] [] 0)) :
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inl (End.leg 0 0)), α))
        (input K (Pi.single 0 y)) 0).1 =
        ArrowSpace.of K false (twoCaps [Mark.wen] [Mark.wen] [] 0) ∧
      ArrowSpace.of K false (twoCaps [Mark.wen] [Mark.wen] [] 0) =
        ArrowSpace.of K false (twoCaps [] [] [] 0) := by
  have h1 : ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
      (cappedVertex true [] [] [Mark.wen] [] 0) = [(1, twoCaps [Mark.wen] [Mark.wen] [] 0)] := by
    decide
  have h0 : ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
      (cappedVertex true [] [] [] [] 0) = [(1, twoCaps [] [] [] 0)] := by
    decide
  have e1 := aux_of K false (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
    (cappedVertex true [] [] [Mark.wen] [] 0) (by decide)
  have e0 := aux_of K false (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
    (cappedVertex true [] [] [] [] 0) (by decide)
  rw [h1] at e1
  rw [h0, ← of_cw K] at e0
  simp only [ArrowRel.formalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, add_zero, mk_single] at e1 e0
  refine ⟨?_, e1.symm.trans e0⟩
  rw [Asw_op_aux, Pi.single_eq_same, hy]
  exact e1

/-- In `𝒜ˢʷ` the unzip of a capped edge with one arrow tail, whose head is on a further
strand, is the sum of the two diagrams with the tail on one of the two copies. Here neither
the diagram nor a term of the sum is an instance of CP. -/
theorem Asw_op_unzip_tail (α : skeletonSig.Kind) (y : ArrowSpace K false α 1)
    (hy : y.1 =
      ArrowSpace.of K false (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1)) :
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inl (End.leg 0 0)), α))
        (input K (Pi.single 1 y)) 1).1 =
      ArrowSpace.of K false (twoCaps [] [Mark.over 0] [Mark.under 0] 1) +
        ArrowSpace.of K false (twoCaps [Mark.over 0] [] [Mark.under 0] 1) := by
  rw [Asw_op_aux, Pi.single_eq_same, hy, aux_of _ _ _ _ (by decide),
    show ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1) =
      [(1, twoCaps [] [Mark.over 0] [Mark.under 0] 1),
        (1, twoCaps [Mark.over 0] [] [Mark.under 0] 1)] by decide]
  simp [ArrowRel.formalSum, ← mk_single]

/-- In `𝒜ˢʷ` the deletion of a strand without arrow ends removes the strand. -/
theorem Asw_op_delete_bare (α : skeletonSig.Kind) (y : ArrowSpace K false α 1)
    (hy : y.1 = ArrowSpace.of K false (twoStrands [Mark.over 0, Mark.under 0] [] 1)) :
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inr (End.tangle 1)), α))
        (input K (Pi.single 1 y)) 1).1 =
      ArrowSpace.of K false (strandWith [Mark.over 0, Mark.under 0] 1) := by
  rw [Asw_op_aux, Pi.single_eq_same, hy, aux_of _ _ _ _ (by decide), aux_delete_bare]
  simp [ArrowRel.formalSum, ← mk_single]

/-- A wiring diagram with one input acts in `𝒜ˢʷ` degree by degree. -/
theorem Asw_op_wire_one {i out : List Bool} (W : WiringDiagram [i] out)
    (α : skeletonSig.Kind) (y : ∀ m, ArrowSpace K false α m) (m : ℕ) :
    ((Asw K).op (Sum.inl (⟨[i], out, W⟩, [α])) (input K y) m).1 =
      ArrowSpace.rewire K false W
        (ArrowSpace.juxt K false (y m).1 (ArrowSpace.of K false Diagram.empty)) :=
  wire_one K false W (fun j m => (input K y j m).1) m

/-- A wiring diagram with two inputs acts in `𝒜ˢʷ` on the disjoint union of the inputs, and
the degrees add: the term of degree `m` is the sum over the ways to write `m` as a sum of two
degrees. -/
theorem Asw_op_wire_two {i j out : List Bool} (W : WiringDiagram [i, j] out)
    (α β : skeletonSig.Kind) (y : ∀ m, ArrowSpace K false α m)
    (z : ∀ m, ArrowSpace K false β m) (m : ℕ) :
    ((Asw K).op (Sum.inl (⟨[i, j], out, W⟩, [α, β])) (input₂ K y z) m).1 =
      ∑ p ∈ Finset.antidiagonal m,
        ArrowSpace.rewire K false W (ArrowSpace.juxt K false (y p.1).1
          (ArrowSpace.juxt K false (z p.2).1 (ArrowSpace.of K false Diagram.empty))) :=
  wire_two K false W (fun j m => (input₂ K y z j m).1) m

/-- A wiring diagram without inputs is a constant of `𝒜ˢʷ`: the through strand with a closed
circle gives the class of this diagram in degree `0`, so that bare strands are arrow diagrams
of degree zero. -/
theorem Asw_op_wire_nil :
    ((Asw ℚ).op
        (Sum.inl (⟨[], [false, true], WiringDiagram.ofList [1, 0] 1 (by decide)⟩, []))
        (fun i => i.elim0) 0).1 =
      ArrowSpace.of ℚ false
        (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] []) := by
  have h := congrFun (wire_nil ℚ false
    (WiringDiagram.ofList [1, 0] 1 (by decide) : WiringDiagram [] [false, true])
    (fun i => i.elim0)) 0
  rw [Pi.single_eq_same, rewire_of _ _ _ _ (by decide)] at h
  exact h.trans (congrArg _ (by decide))

/-- The same constant of the structure `𝒜ˢʷ` for orientable w-tangled foams. -/
theorem Aswo_op_wire_nil :
    ((Aswo ℚ).op
        (Sum.inl (⟨[], [false, true], WiringDiagram.ofList [1, 0] 1 (by decide)⟩, []))
        (fun i => i.elim0) 0).1 =
      ArrowSpace.of ℚ true
        (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] []) := by
  have h := congrFun (wire_nil ℚ true
    (WiringDiagram.ofList [1, 0] 1 (by decide) : WiringDiagram [] [false, true])
    (fun i => i.elim0)) 0
  rw [Pi.single_eq_same, rewire_of _ _ _ _ (by decide)] at h
  exact h.trans (congrArg _ (by decide))

/-- The identity wiring diagram on two strands acts as the identity on the single arrow. -/
theorem Asw_op_wire_id (s : Bool) :
    ((Asw K).op
        (Sum.inl (⟨[[false, false, true, true]], [false, false, true, true],
          WiringDiagram.ofList [4, 5, 6, 7, 0, 1, 2, 3] 0 (by decide)⟩,
          [(wTF.gen (Sum.inl (Sum.inl s))).1]))
        (input K (Pi.single 1 (arrow K s))) 1).1 =
      ArrowSpace.of K false (twoStrands [Mark.over 0] [Mark.under 0] 1) := by
  refine (Asw_op_wire_one K _ _ _ 1).trans ?_
  rw [Pi.single_eq_same]
  change ArrowSpace.rewire K false _ (ArrowSpace.juxt K false (ArrowSpace.of K false _) _) = _
  rw [juxt_of _ _ _ _ (by decide) (by decide), rewire_of _ _ _ _ (by decide)]
  exact congrArg _ (by decide)

/-- The wiring diagram that composes two tangles on two strands stacks the arrows, and the
degrees add: two single arrows of degree one give, in degree two, the two strands with two
arrows. -/
theorem Asw_op_wire_comp (s : Bool) :
    ((Asw K).op
        (Sum.inl (⟨[[false, false, true, true], [false, false, true, true]],
          [false, false, true, true],
          WiringDiagram.ofList [4, 5, 10, 11, 0, 1, 8, 9, 6, 7, 2, 3] 0 (by decide)⟩,
          [(wTF.gen (Sum.inl (Sum.inl s))).1, (wTF.gen (Sum.inl (Sum.inl s))).1]))
        (input₂ K (Pi.single 1 (arrow K s)) (Pi.single 1 (arrow K s))) 2).1 =
      ArrowSpace.of K false
        (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) := by
  refine (Asw_op_wire_two K _ _ _ _ _ 2).trans ?_
  rw [Finset.sum_eq_single (1, 1)]
  · rw [Pi.single_eq_same]
    change ArrowSpace.rewire K false _ (ArrowSpace.juxt K false (ArrowSpace.of K false _)
      (ArrowSpace.juxt K false (ArrowSpace.of K false _) _)) = _
    rw [juxt_of _ _ _ _ (by decide) (by decide), juxt_of _ _ _ _ (by decide) (by decide),
      rewire_of _ _ _ _ (by decide)]
    exact congrArg _ (by decide)
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have ha : a ≠ 1 := by
      rintro rfl
      exact hne (Prod.ext rfl (by omega))
    rw [Pi.single_eq_of_ne ha]
    change ArrowSpace.rewire K false _ (ArrowSpace.juxt K false 0 _) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (rfl : (1, 1).1 + (1, 1).2 = 2)) h

/-- The zero family is not a morphism from the w-tangled foams to `𝒜ˢʷ`: the constants, given
by the wiring diagrams without inputs, are not zero. -/
theorem not_isHom_zero :
    ¬AlgStructure.IsHom wTF (Asw K) (fun α _ => (0 : ∀ m, ArrowSpace K false α m)) := by
  intro h
  have h1 := congrArg Subtype.val (congrFun (h (Sum.inl (⟨[], [false, true],
    WiringDiagram.ofList [1, 0] 1 (by decide)⟩, [])) (fun i => i.elim0)) 0)
  have h2 := congrFun (wire_nil K false
    (WiringDiagram.ofList [1, 0] 1 (by decide) : WiringDiagram [] [false, true])
    (fun i => i.elim0)) 0
  rw [Pi.single_eq_same, rewire_of _ _ _ _ (by decide)] at h2
  have h3 : (0 : ArrowSpace.Raw K false) = _ := h1.trans h2
  obtain ⟨φ, hφ⟩ := exists_augmentation K false
  have h4 := congrArg φ h3
  rw [map_zero, (hφ _).1 (by decide) (by decide)] at h4
  exact zero_ne_one h4

/-- The objects of the structure for orientable foams on a skeleton are the sequences, by
degree, of elements of the spaces of arrow diagrams without the wen relations. -/
theorem Aswo_obj (α : oSkeletonSig.Kind) : (Aswo K).Obj α = ∀ m, ArrowSpace K true α m :=
  rfl

/-- Wenjugation of a diagram with one arrow changes the sign, and the type of the vertex: for
every element of degree one whose class is that of the diagram. -/
theorem Aswo_op_wenjugate (α : oSkeletonSig.Kind) (y : ArrowSpace K true α 1)
    (hy : y.1 =
      ArrowSpace.of K true (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1)) :
    ((Aswo K).op (Sum.inr (Sum.inr (), α)) (inputO K (Pi.single 1 y)) 1).1 =
      -ArrowSpace.of K true (cappedVertex false [] [] [Mark.under 0] [Mark.over 0] 1) := by
  rw [Aswo_op_aux, Pi.single_eq_same, hy, aux_of _ _ _ _ (by decide), aux_wenjugate_one]
  simp [ArrowRel.formalSum, ← mk_single]

/-- Wenjugation of a diagram with one arrow whose tail is on the capped stem of a vertex and
whose head is on a further strand changes the sign and the type of the vertex. Here the
diagram is no instance of CP. -/
theorem Aswo_op_wenjugate_tail (α : oSkeletonSig.Kind) (y : ArrowSpace K true α 1)
    (hy : y.1 =
      ArrowSpace.of K true (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1)) :
    ((Aswo K).op (Sum.inr (Sum.inr (), α)) (inputO K (Pi.single 1 y)) 1).1 =
      -ArrowSpace.of K true (cappedVertex false [] [] [Mark.over 0] [Mark.under 0] 1) := by
  rw [Aswo_op_aux, Pi.single_eq_same, hy, aux_of _ _ _ _ (by decide),
    show ArrowOp.aux (Sum.inr ()) (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1) =
      [(-1, cappedVertex false [] [] [Mark.over 0] [Mark.under 0] 1)] by decide]
  simp [ArrowRel.formalSum, ← mk_single]

/-- In the structure of the arrow diagrams for orientable foams wenjugation is an
involution: applied twice to a sequence of arrow diagrams on a skeleton, it gives back the
element of the sequence in every degree. Wenjugation sends a tuple that is no valid diagram
to zero, so this is a property of the elements of the spaces of arrow diagrams. -/
theorem Aswo_op_wenjugate_wenjugate (α : oSkeletonSig.Kind) (y : ∀ m, ArrowSpace K true α m)
    (m : ℕ) :
    ((Aswo K).op (Sum.inr (Sum.inr (), _))
        (inputO K ((Aswo K).op (Sum.inr (Sum.inr (), α)) (inputO K y))) m).1 = (y m).1 :=
  (Aswo_op_aux K (Sum.inr ()) _ ((Aswo K).op (Sum.inr (Sum.inr (), α)) (inputO K y)) m).trans
    ((congrArg (ArrowSpace.aux K true (Sum.inr ())) (Aswo_op_aux K (Sum.inr ()) α y m)).trans
      (ArrowFlow.aux_wenjugate_wenjugate true α m (y m).2))

/-- For orientable foams too, the orientation switch of a strand with two arrow ends keeps
the sign and reverses the order of the ends. -/
theorem Aswo_op_switch (α : oSkeletonSig.Kind) (y : ArrowSpace K true α 1)
    (hy : y.1 = ArrowSpace.of K true (strandWith [Mark.over 0, Mark.under 0] 1)) :
    ((Aswo K).op (Sum.inr (Sum.inl (Sum.inl (End.tangle 1)), α))
        (inputO K (Pi.single 1 y)) 1).1 =
      ArrowSpace.of K true
        (Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.under 0, Mark.over 0], End.tangle 0)] []
          [()]) := by
  rw [Aswo_op_aux, Pi.single_eq_same, hy, aux_of _ _ _ _ (by decide),
    aux_switch_two_ends]
  simp [ArrowRel.formalSum, ← mk_single]

/-- For orientable foams too, the unzip of a capped edge with one arrow head is the sum of the
two diagrams with the head on one of the two copies. -/
theorem Aswo_op_unzip (α : oSkeletonSig.Kind) (y : ArrowSpace K true α 1)
    (hy : y.1 =
      ArrowSpace.of K true (cappedVertex true [] [] [Mark.under 0] [Mark.over 0] 1)) :
    ((Aswo K).op (Sum.inr (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))), α))
        (inputO K (Pi.single 1 y)) 1).1 =
      ArrowSpace.of K true (twoCaps [] [Mark.under 0] [Mark.over 0] 1) +
        ArrowSpace.of K true (twoCaps [Mark.under 0] [] [Mark.over 0] 1) := by
  rw [Aswo_op_aux, Pi.single_eq_same, hy, aux_of _ _ _ _ (by decide), aux_unzip_disc]
  simp [ArrowRel.formalSum, ← mk_single]

/-- For orientable foams too, the unzip of a capped edge with one arrow tail, whose head is
on a further strand, is the sum of the two diagrams with the tail on one of the two copies;
no diagram here is an instance of CP. -/
theorem Aswo_op_unzip_tail (α : oSkeletonSig.Kind) (y : ArrowSpace K true α 1)
    (hy : y.1 =
      ArrowSpace.of K true (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1)) :
    ((Aswo K).op (Sum.inr (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))), α))
        (inputO K (Pi.single 1 y)) 1).1 =
      ArrowSpace.of K true (twoCaps [] [Mark.over 0] [Mark.under 0] 1) +
        ArrowSpace.of K true (twoCaps [Mark.over 0] [] [Mark.under 0] 1) := by
  rw [Aswo_op_aux, Pi.single_eq_same, hy, aux_of _ _ _ _ (by decide),
    show ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1) =
      [(1, twoCaps [] [Mark.over 0] [Mark.under 0] 1),
        (1, twoCaps [Mark.over 0] [] [Mark.under 0] 1)] by decide]
  simp [ArrowRel.formalSum, ← mk_single]

/-- For orientable foams too, the deletion of a strand without arrow ends removes the
strand. -/
theorem Aswo_op_delete_bare (α : oSkeletonSig.Kind) (y : ArrowSpace K true α 1)
    (hy : y.1 = ArrowSpace.of K true (twoStrands [Mark.over 0, Mark.under 0] [] 1)) :
    ((Aswo K).op (Sum.inr (Sum.inl (Sum.inr (Sum.inr (End.tangle 1))), α))
        (inputO K (Pi.single 1 y)) 1).1 =
      ArrowSpace.of K true (strandWith [Mark.over 0, Mark.under 0] 1) := by
  rw [Aswo_op_aux, Pi.single_eq_same, hy, aux_of _ _ _ _ (by decide), aux_delete_bare]
  simp [ArrowRel.formalSum, ← mk_single]

/-- A wiring diagram with one input acts in the structure for orientable foams degree by
degree. -/
theorem Aswo_op_wire_one {i out : List Bool} (W : WiringDiagram [i] out)
    (α : oSkeletonSig.Kind) (y : ∀ m, ArrowSpace K true α m) (m : ℕ) :
    ((Aswo K).op (Sum.inl (⟨[i], out, W⟩, [α])) (inputO K y) m).1 =
      ArrowSpace.rewire K true W
        (ArrowSpace.juxt K true (y m).1 (ArrowSpace.of K true Diagram.empty)) :=
  wire_one K true W (fun j m => (inputO K y j m).1) m

/-- The zero family is not a morphism from the orientable w-tangled foams to the structure of
arrow diagrams: the constants, given by the wiring diagrams without inputs, are not zero. -/
theorem not_isHom_zero_o :
    ¬AlgStructure.IsHom wTFo (Aswo K) (fun α _ => (0 : ∀ m, ArrowSpace K true α m)) := by
  intro h
  have h1 := congrArg Subtype.val (congrFun (h (Sum.inl (⟨[], [false, true],
    WiringDiagram.ofList [1, 0] 1 (by decide)⟩, [])) (fun i => i.elim0)) 0)
  have h2 := congrFun (wire_nil K true
    (WiringDiagram.ofList [1, 0] 1 (by decide) : WiringDiagram [] [false, true])
    (fun i => i.elim0)) 0
  rw [Pi.single_eq_same, rewire_of _ _ _ _ (by decide)] at h2
  have h3 : (0 : ArrowSpace.Raw K true) = _ := h1.trans h2
  obtain ⟨φ, hφ⟩ := exists_augmentation K true
  have h4 := congrArg φ h3
  rw [map_zero, (hφ _).1 (by decide) (by decide)] at h4
  exact zero_ne_one h4

/-! ### Elements of the spaces of arrow diagrams -/

/-- The skeleton of a generator of the w-tangled foams (`o = false`) or of the orientable
w-tangled foams (`o = true`) other than the wen: of the crossing of a given sign, of the
vertex of a given type, or of the cap. -/
def genKind : ∀ o : Bool, Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit → (foamSig o).Kind
  | false, g => (wTF.gen (Sum.inl g)).1
  | true, g => (wTFo.gen g).1

/-- Two arrow diagrams joined by a wiring diagram with two inputs give an arrow diagram on
the skeleton of the output, and the numbers of arrows add up. -/
theorem wire_two_mem_combOn (K : Type*) [Field K] {S γ κ : Type} (k : γ → S)
    (G : γ → Diagram Bool)
    (W : (Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) → List S → S)
    (U : κ → S → S) (a : κ → (End ⊕ End ⊕ End) ⊕ Unit) {i j out : List Bool}
    (D : WiringDiagram [i, j] out) (s t : S) (p q : ℕ) (x y : Diagram Unit)
    (hx : Finsupp.single x (1 : K) ∈ ArrowSpace.combOn K k G W U a s p)
    (hy : Finsupp.single y (1 : K) ∈ ArrowSpace.combOn K k G W U a t q) (r : S)
    (hr : W ⟨_, _, D⟩ [s, t] = r) (hxv : x.Valid) (hyv : y.Valid)
    (hv : (Diagram.rewire D (Diagram.juxt x (Diagram.juxt y Diagram.empty))).Valid) :
    Finsupp.single (Diagram.rewire D (Diagram.juxt x (Diagram.juxt y Diagram.empty))) (1 : K) ∈
      ArrowSpace.combOn K k G W U a r (p + q) := by
  subst hr
  have h := ArrowSpace.rewireLin_mem_combOn K k G W U a ⟨_, _, D⟩ [s, t] ![p, q]
    ![Finsupp.single x (1 : K), Finsupp.single y (1 : K)] (by
      intro l
      match l with
      | ⟨0, _⟩ => exact hx
      | ⟨1, _⟩ => exact hy)
  have h1 : (∑ l : Fin [s, t].length, (![p, q] : Fin 2 → ℕ) l) = p + q := Fin.sum_univ_two _
  have hj : ∀ c d : Diagram Unit, c.Valid → d.Valid →
      ArrowSpace.juxtLin K (Finsupp.single c 1) (Finsupp.single d 1) =
        Finsupp.single (Diagram.juxt c d) (1 : K) := by
    intro c d hc hd
    unfold ArrowSpace.juxtLin
    rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul,
      ArrowSpace.juxtTerms, if_pos ⟨hc, hd⟩, formalSum_singleton]
  have hye : (Diagram.juxt y Diagram.empty).Valid := hyv.juxt (by decide)
  have h2 : (List.ofFn (![Finsupp.single x (1 : K), Finsupp.single y (1 : K)] :
      Fin [s, t].length → _)).foldr (fun x z => ArrowSpace.juxtLin K x z)
        (Finsupp.single Diagram.empty 1) =
      Finsupp.single (Diagram.juxt x (Diagram.juxt y Diagram.empty)) (1 : K) := by
    change ArrowSpace.juxtLin K (Finsupp.single x 1)
      (ArrowSpace.juxtLin K (Finsupp.single y 1) (Finsupp.single Diagram.empty 1)) = _
    rw [hj y _ hyv (by decide), hj x _ hxv hye]
  have hall : ∀ t ∈ [((1 : ℤ), Diagram.rewire D (Diagram.juxt x (Diagram.juxt y Diagram.empty)))],
      t.2.Valid := fun t ht => by
    rw [List.mem_singleton.1 ht]
    exact hv
  rw [h1, h2] at h
  unfold ArrowSpace.rewireLin at h
  rw [Finsupp.linearCombination_single, one_smul, ArrowSpace.guard, if_pos (hxv.juxt hye),
    if_pos hall, formalSum_singleton] at h
  exact h

/-- The single arrow wired to a generator without crossings is an arrow diagram with one
arrow on the skeleton of the generator, when the wiring diagram does not change this
skeleton. -/
theorem arrow_wire_mem_combOn (K : Type*) [Field K] {κ γ : Type}
    (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (G : γ → Diagram Bool)
    (a : κ → (End ⊕ End ⊕ End) ⊕ Unit) (g₀ g : γ) (hg₀ : G g₀ = crossing true)
    (hg : (G g).chords.length = 0) (hgv : (G g).Valid) {j out : List Bool}
    (D : WiringDiagram [[false, false, true, true], j] out)
    (hv : (Diagram.rewire D (Diagram.juxt (crossing true)
      (Diagram.juxt (G g) Diagram.empty))).Valid)
    (hs : G g = (Diagram.rewire D (Diagram.juxt (crossing true)
      (Diagram.juxt (G g) Diagram.empty))).skeleton)
    (hgu : ((G g).mapChords fun _ => ()).Valid)
    (hv' : (Diagram.rewire D (Diagram.juxt (crossing ())
      (Diagram.juxt ((G g).mapChords fun _ => ()) Diagram.empty))).Valid) :
    Finsupp.single (Diagram.rewire D (Diagram.juxt (crossing ())
        (Diagram.juxt ((G g).mapChords fun _ => ()) Diagram.empty))) (1 : K) ∈
      ArrowSpace.combOn K (fun g => (presentedGen M u G g).1) G
        (fun D l => (presentedSig M u G).cod (Sum.inl (D, l)))
        (fun i s => (presentedSig M u G).cod (Sum.inr (i, s))) a (presentedGen M u G g).1 1 := by
  have h0 := ArrowSpace.gen_mem_combOn K (fun g => (presentedGen M u G g).1) G
    (fun D l => (presentedSig M u G).cod (Sum.inl (D, l)))
    (fun i s => (presentedSig M u G).cod (Sum.inr (i, s))) a g₀
  have h1 := ArrowSpace.gen_mem_combOn K (fun g => (presentedGen M u G g).1) G
    (fun D l => (presentedSig M u G).cod (Sum.inl (D, l)))
    (fun i s => (presentedSig M u G).cod (Sum.inr (i, s))) a g
  rw [hg₀] at h0
  rw [hg] at h1
  have hk : (presentedSig M u G).cod (Sum.inl (⟨_, _, D⟩,
      [(presentedGen M u G g₀).1, (presentedGen M u G g).1])) = (presentedGen M u G g).1 := by
    apply Subtype.ext
    change Quot.mk _ (Diagram.properOp (Diagram.rewire D)
      (Diagram.properJuxt (G g₀) (Diagram.properJuxt (G g) Diagram.empty))) = Quot.mk _ (G g)
    have hc : (crossing true : Diagram Bool).Valid := by decide
    rw [hg₀, Diagram.properJuxt_of_valid hgv Diagram.valid_empty,
      Diagram.properJuxt_of_valid hc (hgv.juxt Diagram.valid_empty),
      Diagram.properOp_of_valid (hc.juxt (hgv.juxt Diagram.valid_empty)) hv]
    exact Quot.sound (Cong.of _ _ (Or.inr ⟨hv, hs⟩))
  exact wire_two_mem_combOn K _ _ _ _ _ D _ _ 1 0 _ _ h0 h1 _ hk (by decide) hgu hv'

/-- The skeleton of the vertex at which two edges merge is an element of degree `0` of the
space of arrow diagrams on it: the vertex is a generator. -/
theorem of_vertex_mem (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.of K o (vertex true) ∈
      ArrowSpace.part K o (genKind o (Sum.inr (Sum.inl (true, true, false, false)))) 0 := by
  cases o
  · exact Submodule.mem_map_of_mem (ArrowSpace.gen_mem_combOn K _ foamGen _ _ _
      (Sum.inl (Sum.inr (Sum.inl (true, true, false, false)))))
  · exact Submodule.mem_map_of_mem (ArrowSpace.gen_mem_combOn K _ (fun g => foamGen (Sum.inl g))
      _ _ _ (Sum.inr (Sum.inl (true, true, false, false))))

/-- The skeleton of the cap is an element of degree `0` of the space of arrow diagrams on
it: the cap is a generator. -/
theorem of_cap_mem (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.of K o cap ∈ ArrowSpace.part K o (genKind o (Sum.inr (Sum.inr ()))) 0 := by
  cases o
  · exact Submodule.mem_map_of_mem (ArrowSpace.gen_mem_combOn K _ foamGen _ _ _
      (Sum.inl (Sum.inr (Sum.inr ()))))
  · exact Submodule.mem_map_of_mem (ArrowSpace.gen_mem_combOn K _ (fun g => foamGen (Sum.inl g))
      _ _ _ (Sum.inr (Sum.inr ())))

/-- The skeleton of the wen is an element of degree `0` of the space of arrow diagrams on
it: the wen is a generator. -/
theorem of_wen_mem (K : Type*) [Field K] :
    ArrowSpace.of K false wen ∈ ArrowSpace.part K false (wTF.gen (Sum.inr ())).1 0 :=
  Submodule.mem_map_of_mem (ArrowSpace.gen_mem_combOn K _ foamGen _ _ _ (Sum.inr ()))

/-- The single arrow between two strands is an element of degree `1` of the space of arrow
diagrams on the skeleton of the crossing: it is the generator of degree `1`. -/
theorem of_arrow_mem (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.of K o (crossing ()) ∈ ArrowSpace.part K o (genKind o (Sum.inl true)) 1 := by
  cases o
  · exact Submodule.mem_map_of_mem (ArrowSpace.gen_mem_combOn K _ foamGen _ _ _
      (Sum.inl (Sum.inl true)))
  · exact Submodule.mem_map_of_mem (ArrowSpace.gen_mem_combOn K _ (fun g => foamGen (Sum.inl g))
      _ _ _ (Sum.inl true))

/-- The wiring diagram that attaches the two strands of the single arrow to the two edges
that merge at a vertex: the tail goes to the outer edge and the head to the inner edge. -/
def wireVertex :
    WiringDiagram [[false, false, true, true], [false, false, true]] [false, false, true] :=
  WiringDiagram.ofList [3, 4, 9, 0, 1, 7, 8, 5, 6, 2] 0 (by decide)

/-- The wiring diagram that joins the two strands of the single arrow into one strand, the
tail before the head, and attaches it to the capped strand. -/
def wireCap : WiringDiagram [[false, false, true, true], [false]] [false] :=
  WiringDiagram.ofList [1, 0, 3, 2, 5, 4] 0 (by decide)

/-- The wiring diagram that joins the two strands of the single arrow into one strand, the
tail before the head, and attaches it after a strand with a wen. -/
def wireWen : WiringDiagram [[false, false, true, true], [false, true]] [false, true] :=
  WiringDiagram.ofList [6, 5, 7, 4, 3, 1, 0, 2] 0 (by decide)

/-- The arrow from the outer edge to the inner edge of the vertex at which two edges merge
is an element of degree `1` of the space of arrow diagrams on the skeleton of the vertex: it
is the single arrow wired to the two edges. -/
theorem of_vertexArrow_mem (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.of K o (Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
        (End.tangle 1, [Mark.under 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()]) ∈
      ArrowSpace.part K o (genKind o (Sum.inr (Sum.inl (true, true, false, false)))) 1 := by
  have hd : Diagram.rewire wireVertex
      (Diagram.juxt (crossing ()) (Diagram.juxt (vertex true) Diagram.empty)) =
      Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
        (End.tangle 1, [Mark.under 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()] := by
    decide
  rw [← hd]
  cases o
  · have h := arrow_wire_mem_combOn K WRel foamAux foamGen Sum.inl (Sum.inl (Sum.inl true))
      (Sum.inl (Sum.inr (Sum.inl (true, true, false, false)))) rfl rfl (by decide) wireVertex
      (by decide) (by decide) (by decide) (by decide)
    exact Submodule.mem_map_of_mem h
  · have h := arrow_wire_mem_combOn K ORel ofoamAux (fun g => foamGen (Sum.inl g)) id
      (Sum.inl true) (Sum.inr (Sum.inl (true, true, false, false))) rfl rfl (by decide)
      wireVertex (by decide) (by decide) (by decide) (by decide)
    exact Submodule.mem_map_of_mem h

/-- The short arrow on the capped strand, its tail before its head, is an element of degree
`1` of the space of arrow diagrams on the skeleton of the cap. -/
theorem of_capArrow_mem (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.of K o
        (Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.cap 0)] [] [()]) ∈
      ArrowSpace.part K o (genKind o (Sum.inr (Sum.inr ()))) 1 := by
  have hd : Diagram.rewire wireCap
      (Diagram.juxt (crossing ()) (Diagram.juxt cap Diagram.empty)) =
      Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.cap 0)] [] [()] := by
    decide
  rw [← hd]
  cases o
  · have h := arrow_wire_mem_combOn K WRel foamAux foamGen Sum.inl (Sum.inl (Sum.inl true))
      (Sum.inl (Sum.inr (Sum.inr ()))) rfl rfl (by decide) wireCap (by decide) (by decide)
      (by decide) (by decide)
    exact Submodule.mem_map_of_mem h
  · have h := arrow_wire_mem_combOn K ORel ofoamAux (fun g => foamGen (Sum.inl g)) id
      (Sum.inl true) (Sum.inr (Sum.inr ())) rfl rfl (by decide) wireCap (by decide)
      (by decide) (by decide) (by decide)
    exact Submodule.mem_map_of_mem h

/-- The short arrow after the wen is an element of degree `1` of the space of arrow diagrams
on the skeleton of the wen. -/
theorem of_wenArrow_mem (K : Type*) [Field K] :
    ArrowSpace.of K false (Diagram.mk 2 [] 0
        [(End.tangle 0, [Mark.wen, Mark.over 0, Mark.under 0], End.tangle 1)] [] [()]) ∈
      ArrowSpace.part K false (wTF.gen (Sum.inr ())).1 1 := by
  have hd : Diagram.rewire wireWen
      (Diagram.juxt (crossing ()) (Diagram.juxt wen Diagram.empty)) =
      Diagram.mk 2 [] 0
        [(End.tangle 0, [Mark.wen, Mark.over 0, Mark.under 0], End.tangle 1)] [] [()] := by
    decide
  rw [← hd]
  have h := arrow_wire_mem_combOn K WRel foamAux foamGen Sum.inl (Sum.inl (Sum.inl true))
    (Sum.inr ()) rfl rfl (by decide) wireWen (by decide) (by decide) (by decide) (by decide)
  exact Submodule.mem_map_of_mem h

/-- The sequence of elements of the spaces of arrow diagrams on the skeleton `k` whose only
term is, in degree `d`, the class of the diagram `D`, an arrow diagram with `d` arrows on
`k`. -/
noncomputable def single (K : Type*) [Field K] (o : Bool) {k : (foamSig o).Kind} (d : ℕ)
    (D : Diagram Unit)
    (h : ArrowSpace.of K o D ∈ ArrowSpace.part K o k d) : ∀ m, ArrowSpace K o k m :=
  Pi.single d (⟨ArrowSpace.of K o D, h⟩ : ArrowSpace K o k d)

/-- The term of degree `d` of the sequence with the single term `D` in degree `d`. -/
theorem single_same (K : Type*) [Field K] (o : Bool) {k : (foamSig o).Kind} (d : ℕ)
    (D : Diagram Unit)
    (h : ArrowSpace.of K o D ∈ ArrowSpace.part K o k d) :
    (single K o d D h d).1 = ArrowSpace.of K o D :=
  congrArg Subtype.val
    (Pi.single_eq_same (M := fun m => ArrowSpace K o k m) d ⟨ArrowSpace.of K o D, h⟩)

/-- The other terms of the sequence with a single term vanish. -/
theorem single_ne (K : Type*) [Field K] (o : Bool) {k : (foamSig o).Kind} (d : ℕ)
    (D : Diagram Unit)
    (h : ArrowSpace.of K o D ∈ ArrowSpace.part K o k d) {m : ℕ} (hm : m ≠ d) :
    (single K o d D h m).1 = 0 :=
  congrArg Subtype.val
    (Pi.single_eq_of_ne (M := fun m => ArrowSpace K o k m) hm ⟨ArrowSpace.of K o D, h⟩)

/-- The sequence with a single term depends only on the diagram. -/
theorem single_congr (K : Type*) [Field K] (o : Bool) {k : (foamSig o).Kind} (d : ℕ)
    {D D' : Diagram Unit}
    (hD : D = D') (h : ArrowSpace.of K o D ∈ ArrowSpace.part K o k d)
    (h' : ArrowSpace.of K o D' ∈ ArrowSpace.part K o k d) :
    single K o d D h = single K o d D' h' := by
  subst hD
  rfl

/-! ### The classes of diagrams with arrows are not zero -/

open ArrowFlow in
/-- Over a field in which `2` is not zero, the class of a valid diagram on strands, without
vertices, caps, closed components and wens and with any number of arrows, has no torsion in
the space of arrow diagrams: a multiple of it vanishes only when the coefficient does. In
particular the class is not zero. -/
theorem smul_of_eq_zero_of_strands (K : Type*) [Field K] (o : Bool) (h2 : (2 : K) ≠ 0)
    (d : Diagram Unit) (hv : d.Valid) (h0 : d.vertices = []) (hc : d.caps = 0)
    (hl : d.loops = []) (hw : ∀ m ∈ d.marks, m ≠ Mark.wen) (c : K)
    (h : c • ArrowSpace.of K o d = 0) : c = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_weight h2 o (fun _ => ((1 : K), (1 : K))) (cls K d)
  have h1 := congrArg φ h
  have hw' : ∀ s ∈ d.strands, wenCount s.2.1 = 0 := by
    intro s hs
    unfold wenCount
    rw [List.count_eq_zero]
    intro hm
    exact hw Mark.wen (List.mem_flatten.2 ⟨s.2.1,
      List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩), hm⟩) rfl
  rwa [map_smul, hφ, if_pos rfl, V_const_one hv h0 hc hl hw', map_zero, smul_eq_mul,
    mul_one] at h1

/-- Over a field in which `2` is not zero, the class of the short arrow on one strand is not
zero. -/
theorem of_short_arrow_ne_zero (K : Type*) [Field K] (o : Bool) (h2 : (2 : K) ≠ 0) :
    ArrowSpace.of K o (strandWith [Mark.over 0, Mark.under 0] 1) ≠ 0 := fun h =>
  one_ne_zero (smul_of_eq_zero_of_strands K o h2 (strandWith [Mark.over 0, Mark.under 0] 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) 1 (by rw [one_smul]; exact h))

/-- Over a field in which `2` is not zero, the single arrow is a nonzero element of degree
one of the space of arrow diagrams on the skeleton of a crossing, for the w-tangled foams
and for the orientable ones. -/
theorem single_arrow_ne_zero (K : Type*) [Field K] (o : Bool) (h2 : (2 : K) ≠ 0) :
    single K o 1 (crossing ()) (of_arrow_mem K o) 1 ≠ 0 := by
  intro h
  have h1 : ArrowSpace.of K o (crossing ()) = 0 :=
    (single_same K o 1 (crossing ()) (of_arrow_mem K o)).symm.trans (congrArg Subtype.val h)
  exact one_ne_zero (smul_of_eq_zero_of_strands K o h2 (crossing ()) (by decide) (by decide)
    (by decide) (by decide) (by decide) 1 (by rw [one_smul]; exact h1))

/-- Over a field in which `2` is not zero, the single arrow on the skeleton of a crossing
of either sign is not zero. -/
theorem arrow_ne_zero (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (s : Bool) : arrow K s ≠ 0 := by
  intro h
  have h1 : ArrowSpace.of K false (twoStrands [Mark.over 0] [Mark.under 0] 1) = 0 :=
    congrArg Subtype.val h
  exact one_ne_zero (smul_of_eq_zero_of_strands K false h2
    (twoStrands [Mark.over 0] [Mark.under 0] 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) 1 (by rw [one_smul]; exact h1))

open ArrowFlow in
/-- Over a field in which `2` is not zero, the class of the arrow from the first of two
strands to the second and the class of the arrow from the second to the first are linearly
independent: the direction of an arrow is seen in the space of arrow diagrams. -/
theorem arrow_reverse_independent (K : Type*) [Field K] (o : Bool) (h2 : (2 : K) ≠ 0) (a b : K)
    (h : a • ArrowSpace.of K o (twoStrands [Mark.over 0] [Mark.under 0] 1) +
      b • ArrowSpace.of K o (twoStrands [Mark.under 0] [Mark.over 0] 1) = 0) :
    a = 0 ∧ b = 0 := by
  classical
  have hcls : cls K (twoStrands [Mark.under 0] [Mark.over 0] 1) =
      cls K (twoStrands [Mark.over 0] [Mark.under 0] 1) := rfl
  have key : ∀ θ : End → K × K, θ (End.tangle 2) = θ (End.tangle 0) →
      θ (End.tangle 3) = θ (End.tangle 1) →
      V θ (twoStrands [Mark.over 0] [Mark.under 0] 1) =
          (θ (End.tangle 0)).1 * (θ (End.tangle 1)).2 ∧
        V θ (twoStrands [Mark.under 0] [Mark.over 0] 1) =
          (θ (End.tangle 0)).2 * (θ (End.tangle 1)).1 := by
    intro θ e0 e1
    have hfl : ∀ w₀ w₁ : List Mark, wenCount w₀ = 0 → wenCount w₁ = 0 →
        SFlow θ (twoStrands w₀ w₁ 1).vertices (twoStrands w₀ w₁ 1).strands := by
      intro w₀ w₁ h0 h1 s hs
      have hs' : s = (End.tangle 0, w₀, End.tangle 2) ∨
          s = (End.tangle 1, w₁, End.tangle 3) := by
        simpa [twoStrands] using hs
      rcases hs' with rfl | rfl
      · unfold chi
        simp only [tau_tangle, h0, pow_zero, mul_one, one_mul]
        exact ⟨congrArg Prod.fst e0, congrArg Prod.snd e0⟩
      · unfold chi
        simp only [tau_tangle, h1, pow_zero, mul_one, one_mul]
        exact ⟨congrArg Prod.fst e1, congrArg Prod.snd e1⟩
    have hk : ∀ w₀ w₁ : List Mark, KirL θ (twoStrands w₀ w₁ 1).vertices.length
        (twoStrands w₀ w₁ 1).strands := fun w₀ w₁ v hv => absurd hv (Nat.not_lt_zero _)
    constructor
    · unfold V
      rw [if_pos ⟨by decide, rfl, rfl, hk _ _, hfl _ _ rfl rfl⟩]
      simp [SWt, twoStrands, Diagram.strands, Diagram.vertices, Diagram.mk]
    · unfold V
      rw [if_pos ⟨by decide, rfl, rfl, hk _ _, hfl _ _ rfl rfl⟩]
      simp [SWt, twoStrands, Diagram.strands, Diagram.vertices, Diagram.mk]
  obtain ⟨φ, hφ⟩ := exists_weight h2 o
    (fun e => if e = End.tangle 0 ∨ e = End.tangle 2 then ((1 : K), (0 : K)) else (0, 1))
    (cls K (twoStrands [Mark.over 0] [Mark.under 0] 1))
  obtain ⟨ψ, hψ⟩ := exists_weight h2 o
    (fun e => if e = End.tangle 0 ∨ e = End.tangle 2 then ((0 : K), (1 : K)) else (1, 0))
    (cls K (twoStrands [Mark.over 0] [Mark.under 0] 1))
  have h1 := congrArg φ h
  have h3 := congrArg ψ h
  rw [map_add, map_smul, map_smul, hφ, hφ, if_pos rfl, if_pos hcls, map_zero] at h1
  rw [map_add, map_smul, map_smul, hψ, hψ, if_pos rfl, if_pos hcls, map_zero] at h3
  have ne1 : ¬ (End.tangle 1 = End.tangle 0 ∨ End.tangle 1 = End.tangle 2) := by decide
  have ne3 : ¬ (End.tangle 3 = End.tangle 0 ∨ End.tangle 3 = End.tangle 2) := by decide
  obtain ⟨k1, k2⟩ := key (fun e => if e = End.tangle 0 ∨ e = End.tangle 2 then
    ((1 : K), (0 : K)) else (0, 1)) (by simp) (by rw [if_neg ne3, if_neg ne1])
  obtain ⟨k3, k4⟩ := key (fun e => if e = End.tangle 0 ∨ e = End.tangle 2 then
    ((0 : K), (1 : K)) else (1, 0)) (by simp) (by rw [if_neg ne3, if_neg ne1])
  rw [k1, k2] at h1
  rw [k3, k4] at h3
  exact ⟨by simpa [if_neg ne1] using h1, by simpa [if_neg ne1] using h3⟩

/-- In `𝒜ˢʷ`, over a field in which `2` is not zero, the orientation switch of the strand
that carries the tail of the single arrow gives minus the arrow on the reversed strand, and this
is not zero. -/
theorem Asw_op_switch_ne_zero (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (s : Bool) :
    ((Asw K).op (Sum.inr (Sum.inl (End.tangle 0), (wTF.gen (Sum.inl (Sum.inl s))).1))
        (input K (Pi.single 1 (arrow K s))) 1).1 =
      -ArrowSpace.of K false
        (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
          (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()]) ∧
    ((Asw K).op (Sum.inr (Sum.inl (End.tangle 0), (wTF.gen (Sum.inl (Sum.inl s))).1))
        (input K (Pi.single 1 (arrow K s))) 1).1 ≠ 0 := by
  refine ⟨Asw_op_switch K s, ?_⟩
  rw [Asw_op_switch, neg_ne_zero]
  intro h
  exact one_ne_zero (smul_of_eq_zero_of_strands K false h2
    (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
      (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()]) (by decide) (by decide)
    (by decide) (by decide) (by decide) 1 (by rw [one_smul]; exact h))

/-- In the structure of the arrow diagrams for orientable foams, over a field in which `2` is
not zero, the orientation switch of the strand that carries one end of the single arrow gives
minus the arrow on the reversed strand, and this is not zero. -/
theorem Aswo_op_switch_arrow (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ((Aswo K).op (Sum.inr (Sum.inl (Sum.inl (End.tangle 0)), genKind true (Sum.inl true)))
        (inputO K (single K true 1 (crossing ()) (of_arrow_mem K true))) 1).1 =
      -ArrowSpace.of K true (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()]) ∧
    ((Aswo K).op (Sum.inr (Sum.inl (Sum.inl (End.tangle 0)), genKind true (Sum.inl true)))
        (inputO K (single K true 1 (crossing ()) (of_arrow_mem K true))) 1).1 ≠ 0 := by
  have h : ((Aswo K).op (Sum.inr (Sum.inl (Sum.inl (End.tangle 0)), genKind true (Sum.inl true)))
      (inputO K (single K true 1 (crossing ()) (of_arrow_mem K true))) 1).1 =
      -ArrowSpace.of K true (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()]) := by
    rw [Aswo_op_aux, single_same, aux_of _ _ _ _ (by decide),
      show ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 0))) (crossing ()) =
        [(-1, Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
          (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()])] by decide]
    simp [ArrowRel.formalSum, ← mk_single]
  refine ⟨h, ?_⟩
  rw [h, neg_ne_zero]
  intro h'
  exact one_ne_zero (smul_of_eq_zero_of_strands K true h2
    (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
      (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()]) (by decide) (by decide)
    (by decide) (by decide) (by decide) 1 (by rw [one_smul]; exact h'))

/-- In the structure of the arrow diagrams for orientable foams, over a field in which `2`
is not zero, wenjugation sends the single arrow on the skeleton of a crossing to its
negative, which is not zero and is not the arrow itself. -/
theorem Aswo_op_wenjugate_arrow (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ((Aswo K).op (Sum.inr (Sum.inr (), genKind true (Sum.inl true)))
        (inputO K (single K true 1 (crossing ()) (of_arrow_mem K true))) 1).1 =
      -ArrowSpace.of K true (crossing ()) ∧
    ((Aswo K).op (Sum.inr (Sum.inr (), genKind true (Sum.inl true)))
        (inputO K (single K true 1 (crossing ()) (of_arrow_mem K true))) 1).1 ≠ 0 ∧
    ((Aswo K).op (Sum.inr (Sum.inr (), genKind true (Sum.inl true)))
        (inputO K (single K true 1 (crossing ()) (of_arrow_mem K true))) 1).1 ≠
      ArrowSpace.of K true (crossing ()) := by
  have h : ((Aswo K).op (Sum.inr (Sum.inr (), genKind true (Sum.inl true)))
      (inputO K (single K true 1 (crossing ()) (of_arrow_mem K true))) 1).1 =
      -ArrowSpace.of K true (crossing ()) := by
    rw [Aswo_op_aux, single_same, aux_of _ _ _ _ (by decide),
      show ArrowOp.aux (Sum.inr ()) (crossing ()) = [(-1, crossing ())] by decide]
    simp [ArrowRel.formalSum, ← mk_single]
  refine ⟨h, ?_, ?_⟩
  · rw [h, neg_ne_zero]
    intro h0
    exact one_ne_zero (smul_of_eq_zero_of_strands K true h2 (crossing ()) (by decide)
      (by decide) (by decide) (by decide) (by decide) 1 (by rw [one_smul]; exact h0))
  · rw [h]
    intro h3
    refine h2 (smul_of_eq_zero_of_strands K true h2 (crossing ()) (by decide) (by decide)
      (by decide) (by decide) (by decide) 2 ?_)
    rw [two_smul]
    nth_rewrite 1 [← h3]
    exact neg_add_cancel _

/-- In `𝒜ˢʷ` the unzip of an edge between two vertices that carries both ends of an arrow is
the sum of the four diagrams with each of the two ends on one of the two copies of the
edge: for every element of degree one whose class is that of the diagram. -/
theorem Asw_op_unzip_edge (α : skeletonSig.Kind) (y : ArrowSpace K false α 1)
    (hy : y.1 = ArrowSpace.of K false (zipEdge [Mark.under 0, Mark.over 0] 1)) :
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inl (End.leg 0 0)), α))
        (input K (Pi.single 1 y)) 1).1 =
      ArrowSpace.of K false (outerInner [] [Mark.under 0, Mark.over 0] 1) +
        ArrowSpace.of K false (outerInner [Mark.under 0] [Mark.over 0] 1) +
        ArrowSpace.of K false (outerInner [Mark.over 0] [Mark.under 0] 1) +
        ArrowSpace.of K false (outerInner [Mark.under 0, Mark.over 0] [] 1) := by
  rw [Asw_op_aux, Pi.single_eq_same, hy, aux_of _ _ _ _ (by decide), aux_unzip_edge]
  simp [ArrowRel.formalSum, ← mk_single, add_assoc]

open ArrowFlow in
/-- Over a field in which `2` is not zero, the four diagrams of the unzip of an edge that
carries both ends of an arrow are linearly independent in the space of arrow diagrams: the
unzip is not zero, and no term of it can change its sign or be left out. -/
theorem outerInner_independent (K : Type*) [Field K] (o : Bool) (h2 : (2 : K) ≠ 0)
    (a b c d : K)
    (h : a • ArrowSpace.of K o (outerInner [] [Mark.under 0, Mark.over 0] 1) +
      b • ArrowSpace.of K o (outerInner [Mark.under 0] [Mark.over 0] 1) +
      c • ArrowSpace.of K o (outerInner [Mark.over 0] [Mark.under 0] 1) +
      d • ArrowSpace.of K o (outerInner [Mark.under 0, Mark.over 0] [] 1) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  classical
  have ne1 : ¬ (End.tangle 1 = End.tangle 0 ∨ End.tangle 1 = End.tangle 3) := by decide
  have ne2 : ¬ (End.tangle 2 = End.tangle 0 ∨ End.tangle 2 = End.tangle 3) := by decide
  have hV : ∀ p q r s : K, ∀ w₀ w₁ : List Mark, (outerInner w₀ w₁ 1).Valid →
      wenCount w₀ = 0 → wenCount w₁ = 0 →
      V (fun e => if e = End.tangle 0 ∨ e = End.tangle 3 then (p, q) else (r, s))
        (outerInner w₀ w₁ 1) = wordWt p q w₀ * wordWt r s w₁ := by
    intro p q r s w₀ w₁ hv h0 h1
    have hfl : SFlow (fun e => if e = End.tangle 0 ∨ e = End.tangle 3 then (p, q) else (r, s))
        (outerInner w₀ w₁ 1).vertices (outerInner w₀ w₁ 1).strands := by
      intro x hx
      have hx' : x = (End.tangle 0, w₀, End.tangle 3) ∨
          x = (End.tangle 1, w₁, End.tangle 2) := by
        simpa [outerInner] using hx
      rcases hx' with rfl | rfl
      · unfold chi
        simp [tau_tangle, h0]
      · unfold chi
        simp only [tau_tangle, h1, pow_zero, mul_one, one_mul, if_neg ne1, if_neg ne2, and_self]
    have hk : KirL (fun e => if e = End.tangle 0 ∨ e = End.tangle 3 then (p, q) else (r, s))
        (outerInner w₀ w₁ 1).vertices.length (outerInner w₀ w₁ 1).strands :=
      fun v hv' => absurd hv' (Nat.not_lt_zero _)
    unfold V
    rw [if_pos ⟨hv, rfl, rfl, hk, hfl⟩]
    simp [SWt, outerInner, Diagram.strands, Diagram.vertices, Diagram.mk, if_neg ne1]
  have c1 : cls K (outerInner [Mark.under 0] [Mark.over 0] 1) =
      cls K (outerInner [] [Mark.under 0, Mark.over 0] 1) := rfl
  have c2 : cls K (outerInner [Mark.over 0] [Mark.under 0] 1) =
      cls K (outerInner [] [Mark.under 0, Mark.over 0] 1) := rfl
  have c3 : cls K (outerInner [Mark.under 0, Mark.over 0] [] 1) =
      cls K (outerInner [] [Mark.under 0, Mark.over 0] 1) := rfl
  have ev : ∀ p q r s : K,
      a * (s * r) + b * (q * r) + c * (p * s) + d * (q * p) = 0 := by
    intro p q r s
    obtain ⟨φ, hφ⟩ := exists_weight h2 o
      (fun e => if e = End.tangle 0 ∨ e = End.tangle 3 then (p, q) else (r, s))
      (cls K (outerInner [] [Mark.under 0, Mark.over 0] 1))
    have h1 := congrArg φ h
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hφ, hφ, hφ, hφ,
      if_pos rfl, if_pos c1, if_pos c2, if_pos c3, hV _ _ _ _ _ _ (by decide) rfl rfl,
      hV _ _ _ _ _ _ (by decide) rfl rfl, hV _ _ _ _ _ _ (by decide) rfl rfl,
      hV _ _ _ _ _ _ (by decide) rfl rfl, map_zero] at h1
    simpa [wordWt] using h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using ev 0 0 1 1
  · simpa using ev 0 1 1 0
  · simpa using ev 1 0 0 1
  · simpa using ev 1 1 0 0

/-! ### The operations in degree zero -/

/-- The wiring diagram without inputs whose output is two strands. -/
def wireStrands : WiringDiagram [] [false, false, true, true] :=
  WiringDiagram.ofList [2, 3, 0, 1] 0 (by decide)

/-- The skeleton of two strands, for orientable foams: the skeleton of the output of the
wiring diagram `wireStrands`. -/
def strandsKind : oSkeletonSig.Kind :=
  oSkeletonSig.cod (Sum.inl (⟨[], _, wireStrands⟩, []))

/-- Two strands without arrows, as a sequence of arrow diagrams for orientable foams: the
constant given by the wiring diagram `wireStrands`. -/
noncomputable def bareStrands : ∀ m, ArrowSpace K true strandsKind m :=
  (Aswo K).op (Sum.inl (⟨[], _, wireStrands⟩, [])) (fun i => i.elim0)

/-- The term of degree zero of this constant is the class of the two strands. -/
theorem bareStrands_zero : (bareStrands K 0).1 = ArrowSpace.of K true (twoStrands [] [] 0) := by
  have h := congrFun (wire_nil K true wireStrands (fun i => i.elim0)) 0
  rw [Pi.single_eq_same, rewire_of _ _ _ _ (by decide)] at h
  exact h.trans (congrArg _ (by decide))

/-- In degree zero the auxiliary operations are the operations on the skeleta. In the
structure for orientable foams the deletion of the second of two strands without arrows
leaves the first strand, and this is not zero. -/
theorem Aswo_op_delete_zero :
    ((Aswo K).op (Sum.inr (Sum.inl (Sum.inr (Sum.inr (End.tangle 1))), strandsKind))
        (inputO K (bareStrands K)) 0).1 = ArrowSpace.of K true (strandWith [] 0) ∧
      ((Aswo K).op (Sum.inr (Sum.inl (Sum.inr (Sum.inr (End.tangle 1))), strandsKind))
        (inputO K (bareStrands K)) 0).1 ≠ 0 := by
  have h : ((Aswo K).op (Sum.inr (Sum.inl (Sum.inr (Sum.inr (End.tangle 1))), strandsKind))
      (inputO K (bareStrands K)) 0).1 = ArrowSpace.of K true (strandWith [] 0) := by
    rw [Aswo_op_aux, bareStrands_zero, aux_of _ _ _ _ (by decide),
      show ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 1)))) (twoStrands [] [] 0) =
        [(1, strandWith [] 0)] by decide]
    simp [ArrowRel.formalSum, ← mk_single]
  exact ⟨h, fun h0 => one_ne_zero (smul_of_eq_zero K true (strandWith [] 0) (by decide)
    (by decide) 1 (by rw [one_smul, ← h]; exact h0))⟩

/-- In degree zero the orientation switch of the second of two strands without arrows
reverses this strand, without a sign, and this is not zero. -/
theorem Aswo_op_switch_zero :
    ((Aswo K).op (Sum.inr (Sum.inl (Sum.inl (End.tangle 1)), strandsKind))
        (inputO K (bareStrands K)) 0).1 =
      ArrowSpace.of K true
        (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2), (End.tangle 3, [], End.tangle 1)]
          [] []) ∧
      ((Aswo K).op (Sum.inr (Sum.inl (Sum.inl (End.tangle 1)), strandsKind))
        (inputO K (bareStrands K)) 0).1 ≠ 0 := by
  have h : ((Aswo K).op (Sum.inr (Sum.inl (Sum.inl (End.tangle 1)), strandsKind))
      (inputO K (bareStrands K)) 0).1 =
      ArrowSpace.of K true
        (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2), (End.tangle 3, [], End.tangle 1)]
          [] []) := by
    rw [Aswo_op_aux, bareStrands_zero, aux_of _ _ _ _ (by decide),
      show ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 1))) (twoStrands [] [] 0) =
        [(1, Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
          (End.tangle 3, [], End.tangle 1)] [] [])] by decide]
    simp [ArrowRel.formalSum, ← mk_single]
  exact ⟨h, fun h0 => one_ne_zero (smul_of_eq_zero K true
    (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2), (End.tangle 3, [], End.tangle 1)]
      [] []) (by decide) (by decide) 1 (by rw [one_smul, ← h]; exact h0))⟩

/-- The skeleton of two strands, for w-tangled foams: the skeleton of the output of the
wiring diagram `wireStrands`. -/
def wStrandsKind : skeletonSig.Kind :=
  skeletonSig.cod (Sum.inl (⟨[], _, wireStrands⟩, []))

/-- Two strands without arrows, as a sequence of arrow diagrams for w-tangled foams: the
constant of `𝒜ˢʷ` given by the wiring diagram `wireStrands`. -/
noncomputable def wBareStrands : ∀ m, ArrowSpace K false wStrandsKind m :=
  (Asw K).op (Sum.inl (⟨[], _, wireStrands⟩, [])) (fun i => i.elim0)

/-- The term of degree zero of this constant is the class of the two strands. -/
theorem wBareStrands_zero :
    (wBareStrands K 0).1 = ArrowSpace.of K false (twoStrands [] [] 0) := by
  have h := congrFun (wire_nil K false wireStrands (fun i => i.elim0)) 0
  rw [Pi.single_eq_same, rewire_of _ _ _ _ (by decide)] at h
  exact h.trans (congrArg _ (by decide))

/-- In `𝒜ˢʷ` too the auxiliary operations are in degree zero the operations on the skeleta:
the deletion of the second of two strands without arrows leaves the first strand, and this
is not zero. -/
theorem Asw_op_delete_zero :
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inr (End.tangle 1)), wStrandsKind))
        (input K (wBareStrands K)) 0).1 = ArrowSpace.of K false (strandWith [] 0) ∧
      ((Asw K).op (Sum.inr (Sum.inr (Sum.inr (End.tangle 1)), wStrandsKind))
        (input K (wBareStrands K)) 0).1 ≠ 0 := by
  have h : ((Asw K).op (Sum.inr (Sum.inr (Sum.inr (End.tangle 1)), wStrandsKind))
      (input K (wBareStrands K)) 0).1 = ArrowSpace.of K false (strandWith [] 0) := by
    rw [Asw_op_aux, wBareStrands_zero, aux_of _ _ _ _ (by decide),
      show ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 1)))) (twoStrands [] [] 0) =
        [(1, strandWith [] 0)] by decide]
    simp [ArrowRel.formalSum, ← mk_single]
  exact ⟨h, fun h0 => one_ne_zero (smul_of_eq_zero K false (strandWith [] 0) (by decide)
    (by decide) 1 (by rw [one_smul, ← h]; exact h0))⟩

/-- In `𝒜ˢʷ` the orientation switch of the second of two strands without arrows reverses
this strand, without a sign, and this is not zero: the sign of the switch counts the arrow
ends on the edge, and there is none. -/
theorem Asw_op_switch_zero :
    ((Asw K).op (Sum.inr (Sum.inl (End.tangle 1), wStrandsKind))
        (input K (wBareStrands K)) 0).1 =
      ArrowSpace.of K false
        (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2), (End.tangle 3, [], End.tangle 1)]
          [] []) ∧
      ((Asw K).op (Sum.inr (Sum.inl (End.tangle 1), wStrandsKind))
        (input K (wBareStrands K)) 0).1 ≠ 0 := by
  have h : ((Asw K).op (Sum.inr (Sum.inl (End.tangle 1), wStrandsKind))
      (input K (wBareStrands K)) 0).1 =
      ArrowSpace.of K false
        (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2), (End.tangle 3, [], End.tangle 1)]
          [] []) := by
    rw [Asw_op_aux, wBareStrands_zero, aux_of _ _ _ _ (by decide),
      show ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 1))) (twoStrands [] [] 0) =
        [(1, Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
          (End.tangle 3, [], End.tangle 1)] [] [])] by decide]
    simp [ArrowRel.formalSum, ← mk_single]
  exact ⟨h, fun h0 => one_ne_zero (smul_of_eq_zero K false
    (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2), (End.tangle 3, [], End.tangle 1)]
      [] []) (by decide) (by decide) 1 (by rw [one_smul, ← h]; exact h0))⟩

/-! ### Composition, and deletion beside an arrow -/

/-- Two sequences as the inputs of an operation with two inputs of the structure for orientable
foams. -/
def inputO₂ {α β : oSkeletonSig.Kind} (y : ∀ m, ArrowSpace K true α m)
    (z : ∀ m, ArrowSpace K true β m) :
    ∀ i : Fin [α, β].length, ∀ m, ArrowSpace K true ([α, β].get i) m
  | ⟨0, _⟩ => y
  | ⟨1, _⟩ => z

/-- The wiring diagram that composes two tangles on two strands. -/
def wireStack :
    WiringDiagram [[false, false, true, true], [false, false, true, true]]
      [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 10, 11, 0, 1, 8, 9, 6, 7, 2, 3] 0 (by decide)

/-- In the structure for orientable foams a wiring diagram with two inputs acts on the disjoint
union of the inputs, and the degrees add. -/
theorem Aswo_op_wire_two {i j out : List Bool} (W : WiringDiagram [i, j] out)
    (α β : oSkeletonSig.Kind) (y : ∀ m, ArrowSpace K true α m)
    (z : ∀ m, ArrowSpace K true β m) (m : ℕ) :
    ((Aswo K).op (Sum.inl (⟨[i, j], out, W⟩, [α, β])) (inputO₂ K y z) m).1 =
      ∑ p ∈ Finset.antidiagonal m,
        ArrowSpace.rewire K true W (ArrowSpace.juxt K true (y p.1).1
          (ArrowSpace.juxt K true (z p.2).1 (ArrowSpace.of K true Diagram.empty))) :=
  wire_two K true W (fun j m => (inputO₂ K y z j m).1) m

/-- The bare strands are the unit for the composition: composed with two strands without
arrows, the single arrow is the single arrow, still of degree one and not zero. -/
theorem Asw_op_stack_bare (h2 : (2 : K) ≠ 0) :
    ((Asw K).op (Sum.inl (⟨_, _, wireStack⟩, [genKind false (Sum.inl true), wStrandsKind]))
        (input₂ K (single K false 1 (crossing ()) (of_arrow_mem K false)) (wBareStrands K)) 1).1 =
      ArrowSpace.of K false (crossing ()) ∧
    ((Asw K).op (Sum.inl (⟨_, _, wireStack⟩, [genKind false (Sum.inl true), wStrandsKind]))
        (input₂ K (single K false 1 (crossing ()) (of_arrow_mem K false)) (wBareStrands K)) 1).1 ≠
      0 := by
  have h : ((Asw K).op (Sum.inl (⟨_, _, wireStack⟩, [genKind false (Sum.inl true), wStrandsKind]))
      (input₂ K (single K false 1 (crossing ()) (of_arrow_mem K false)) (wBareStrands K)) 1).1 =
      ArrowSpace.of K false (crossing ()) := by
    refine (Asw_op_wire_two K wireStack _ _ _ _ 1).trans ?_
    rw [Finset.sum_eq_single (1, 0)]
    · rw [single_same, wBareStrands_zero, juxt_of _ _ _ _ (by decide) (by decide),
        juxt_of _ _ _ _ (by decide) (by decide), rewire_of _ _ _ _ (by decide)]
      exact congrArg _ (by decide)
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      have ha : a ≠ 1 := by
        rintro rfl
        exact hne (Prod.ext rfl (by omega))
      rw [single_ne _ _ _ _ _ ha, map_zero, LinearMap.zero_apply, map_zero]
    · intro hn
      exact absurd (Finset.mem_antidiagonal.2 (by norm_num)) hn
  exact ⟨h, fun h0 => one_ne_zero (smul_of_eq_zero_of_strands K false h2 (crossing ())
    (by decide) (by decide) (by decide) (by decide) (by decide) 1
    (by rw [one_smul, ← h]; exact h0))⟩

/-- For orientable foams too the bare strands are the unit for the composition. -/
theorem Aswo_op_stack_bare (h2 : (2 : K) ≠ 0) :
    ((Aswo K).op (Sum.inl (⟨_, _, wireStack⟩, [genKind true (Sum.inl true), strandsKind]))
        (inputO₂ K (single K true 1 (crossing ()) (of_arrow_mem K true)) (bareStrands K)) 1).1 =
      ArrowSpace.of K true (crossing ()) ∧
    ((Aswo K).op (Sum.inl (⟨_, _, wireStack⟩, [genKind true (Sum.inl true), strandsKind]))
        (inputO₂ K (single K true 1 (crossing ()) (of_arrow_mem K true)) (bareStrands K)) 1).1 ≠
      0 := by
  have h : ((Aswo K).op (Sum.inl (⟨_, _, wireStack⟩, [genKind true (Sum.inl true), strandsKind]))
      (inputO₂ K (single K true 1 (crossing ()) (of_arrow_mem K true)) (bareStrands K)) 1).1 =
      ArrowSpace.of K true (crossing ()) := by
    refine (Aswo_op_wire_two K wireStack _ _ _ _ 1).trans ?_
    rw [Finset.sum_eq_single (1, 0)]
    · rw [single_same, bareStrands_zero, juxt_of _ _ _ _ (by decide) (by decide),
        juxt_of _ _ _ _ (by decide) (by decide), rewire_of _ _ _ _ (by decide)]
      exact congrArg _ (by decide)
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      have ha : a ≠ 1 := by
        rintro rfl
        exact hne (Prod.ext rfl (by omega))
      rw [single_ne _ _ _ _ _ ha, map_zero, LinearMap.zero_apply, map_zero]
    · intro hn
      exact absurd (Finset.mem_antidiagonal.2 (by norm_num)) hn
  exact ⟨h, fun h0 => one_ne_zero (smul_of_eq_zero_of_strands K true h2 (crossing ())
    (by decide) (by decide) (by decide) (by decide) (by decide) 1
    (by rw [one_smul, ← h]; exact h0))⟩

/-- The composite of two single arrows is the diagram with two parallel arrows, once, and it
is not zero. -/
theorem Asw_op_stack_arrows (h2 : (2 : K) ≠ 0) :
    ((Asw K).op (Sum.inl (⟨_, _, wireStack⟩,
          [genKind false (Sum.inl true), genKind false (Sum.inl true)]))
        (input₂ K (single K false 1 (crossing ()) (of_arrow_mem K false))
          (single K false 1 (crossing ()) (of_arrow_mem K false))) 2).1 =
      ArrowSpace.of K false
        (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) ∧
    ((Asw K).op (Sum.inl (⟨_, _, wireStack⟩,
          [genKind false (Sum.inl true), genKind false (Sum.inl true)]))
        (input₂ K (single K false 1 (crossing ()) (of_arrow_mem K false))
          (single K false 1 (crossing ()) (of_arrow_mem K false))) 2).1 ≠ 0 := by
  have h : ((Asw K).op (Sum.inl (⟨_, _, wireStack⟩,
        [genKind false (Sum.inl true), genKind false (Sum.inl true)]))
      (input₂ K (single K false 1 (crossing ()) (of_arrow_mem K false))
        (single K false 1 (crossing ()) (of_arrow_mem K false))) 2).1 =
      ArrowSpace.of K false
        (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) := by
    refine (Asw_op_wire_two K wireStack _ _ _ _ 2).trans ?_
    rw [Finset.sum_eq_single (1, 1)]
    · rw [single_same, juxt_of _ _ _ _ (by decide) (by decide),
        juxt_of _ _ _ _ (by decide) (by decide), rewire_of _ _ _ _ (by decide)]
      exact congrArg _ (by decide)
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      have ha : a ≠ 1 := by
        rintro rfl
        exact hne (Prod.ext rfl (by omega))
      rw [single_ne _ _ _ _ _ ha, map_zero, LinearMap.zero_apply, map_zero]
    · intro hn
      exact absurd (Finset.mem_antidiagonal.2 (by norm_num)) hn
  exact ⟨h, fun h0 => one_ne_zero (smul_of_eq_zero_of_strands K false h2
    (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) 1
    (by rw [one_smul, ← h]; exact h0))⟩

/-- For orientable foams too the composite of two single arrows is the diagram with two
parallel arrows, once, and it is not zero. -/
theorem Aswo_op_stack_arrows (h2 : (2 : K) ≠ 0) :
    ((Aswo K).op (Sum.inl (⟨_, _, wireStack⟩,
          [genKind true (Sum.inl true), genKind true (Sum.inl true)]))
        (inputO₂ K (single K true 1 (crossing ()) (of_arrow_mem K true))
          (single K true 1 (crossing ()) (of_arrow_mem K true))) 2).1 =
      ArrowSpace.of K true
        (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) ∧
    ((Aswo K).op (Sum.inl (⟨_, _, wireStack⟩,
          [genKind true (Sum.inl true), genKind true (Sum.inl true)]))
        (inputO₂ K (single K true 1 (crossing ()) (of_arrow_mem K true))
          (single K true 1 (crossing ()) (of_arrow_mem K true))) 2).1 ≠ 0 := by
  have h : ((Aswo K).op (Sum.inl (⟨_, _, wireStack⟩,
        [genKind true (Sum.inl true), genKind true (Sum.inl true)]))
      (inputO₂ K (single K true 1 (crossing ()) (of_arrow_mem K true))
        (single K true 1 (crossing ()) (of_arrow_mem K true))) 2).1 =
      ArrowSpace.of K true
        (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) := by
    refine (Aswo_op_wire_two K wireStack _ _ _ _ 2).trans ?_
    rw [Finset.sum_eq_single (1, 1)]
    · rw [single_same, juxt_of _ _ _ _ (by decide) (by decide),
        juxt_of _ _ _ _ (by decide) (by decide), rewire_of _ _ _ _ (by decide)]
      exact congrArg _ (by decide)
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      have ha : a ≠ 1 := by
        rintro rfl
        exact hne (Prod.ext rfl (by omega))
      rw [single_ne _ _ _ _ _ ha, map_zero, LinearMap.zero_apply, map_zero]
    · intro hn
      exact absurd (Finset.mem_antidiagonal.2 (by norm_num)) hn
  exact ⟨h, fun h0 => one_ne_zero (smul_of_eq_zero_of_strands K true h2
    (twoStrands [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) 1
    (by rw [one_smul, ← h]; exact h0))⟩

/-- For orientable foams too the deletion of a strand that carries an end of the single arrow
gives zero. -/
theorem Aswo_op_delete_arrow :
    ((Aswo K).op (Sum.inr (Sum.inl (Sum.inr (Sum.inr (End.tangle 0))), genKind true (Sum.inl true)))
        (inputO K (single K true 1 (crossing ()) (of_arrow_mem K true))) 1).1 = 0 := by
  rw [Aswo_op_aux, single_same, aux_of _ _ _ _ (by decide),
    show ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 0)))) (crossing ()) = [] by decide]
  simp [ArrowRel.formalSum]

/-- The wiring diagram that puts two tangles on two strands and on one strand side by side. -/
def wireBeside :
    WiringDiagram [[false, false, true, true], [false, true]]
      [false, false, true, true, false, true] :=
  WiringDiagram.ofList [6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5] 0 (by decide)

/-- The wiring diagram without inputs whose output is one strand. -/
def wireStrand : WiringDiagram [] [false, true] :=
  WiringDiagram.ofList [1, 0] 0 (by decide)

/-- The skeleton of three strands, made by putting a strand beside the skeleton of the single
arrow. -/
def besideKind : ∀ o : Bool, (foamSig o).Kind
  | false => skeletonSig.cod (Sum.inl (⟨_, _, wireBeside⟩,
      [genKind false (Sum.inl true), skeletonSig.cod (Sum.inl (⟨_, _, wireStrand⟩, []))]))
  | true => oSkeletonSig.cod (Sum.inl (⟨_, _, wireBeside⟩,
      [genKind true (Sum.inl true), oSkeletonSig.cod (Sum.inl (⟨_, _, wireStrand⟩, []))]))

/-- The single arrow beside a further strand without arrow ends, as a sequence of arrow
diagrams of `𝒜ˢʷ`. -/
noncomputable def arrowBeside : ∀ m, ArrowSpace K false (besideKind false) m :=
  (Asw K).op (Sum.inl (⟨_, _, wireBeside⟩,
      [genKind false (Sum.inl true), skeletonSig.cod (Sum.inl (⟨_, _, wireStrand⟩, []))]))
    (input₂ K (single K false 1 (crossing ()) (of_arrow_mem K false))
      ((Asw K).op (Sum.inl (⟨_, _, wireStrand⟩, [])) (fun i => i.elim0)))

/-- The single arrow beside a further strand without arrow ends, for orientable foams. -/
noncomputable def arrowBesideO : ∀ m, ArrowSpace K true (besideKind true) m :=
  (Aswo K).op (Sum.inl (⟨_, _, wireBeside⟩,
      [genKind true (Sum.inl true), oSkeletonSig.cod (Sum.inl (⟨_, _, wireStrand⟩, []))]))
    (inputO₂ K (single K true 1 (crossing ()) (of_arrow_mem K true))
      ((Aswo K).op (Sum.inl (⟨_, _, wireStrand⟩, [])) (fun i => i.elim0)))

/-- Deleting a strand without arrow ends keeps the arrows on the other strands: from the
single arrow beside a further strand it gives back the single arrow, which is not zero. -/
theorem Asw_op_delete_beside (h2 : (2 : K) ≠ 0) :
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inr (End.tangle 4)), besideKind false))
        (input K (arrowBeside K)) 1).1 = ArrowSpace.of K false (crossing ()) ∧
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inr (End.tangle 4)), besideKind false))
        (input K (arrowBeside K)) 1).1 ≠ 0 := by
  have hy : (arrowBeside K 1).1 = ArrowSpace.of K false
      (Diagram.rewire wireBeside (Diagram.juxt (crossing ())
        (Diagram.juxt (strandWith [] 0) Diagram.empty))) := by
    refine (Asw_op_wire_two K wireBeside _ _ _ _ 1).trans ?_
    rw [Finset.sum_eq_single (1, 0)]
    · have hs : ((Asw K).op (Sum.inl (⟨[], _, wireStrand⟩, [])) (fun i => i.elim0) 0).1 =
          ArrowSpace.of K false (strandWith [] 0) := by
        have h := congrFun (wire_nil K false wireStrand (fun i => i.elim0)) 0
        rw [Pi.single_eq_same, rewire_of _ _ _ _ (by decide)] at h
        exact h.trans (congrArg _ (by decide))
      rw [single_same, hs, juxt_of _ _ _ _ (by decide) (by decide),
        juxt_of _ _ _ _ (by decide) (by decide), rewire_of _ _ _ _ (by decide)]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      have ha : a ≠ 1 := by
        rintro rfl
        exact hne (Prod.ext rfl (by omega))
      rw [single_ne _ _ _ _ _ ha, map_zero, LinearMap.zero_apply, map_zero]
    · intro hn
      exact absurd (Finset.mem_antidiagonal.2 (by norm_num)) hn
  have h : ((Asw K).op (Sum.inr (Sum.inr (Sum.inr (End.tangle 4)), besideKind false))
      (input K (arrowBeside K)) 1).1 = ArrowSpace.of K false (crossing ()) := by
    rw [Asw_op_aux, hy, aux_of _ _ _ _ (by decide),
      show ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 4))))
          (Diagram.rewire wireBeside (Diagram.juxt (crossing ())
            (Diagram.juxt (strandWith [] 0) Diagram.empty))) = [(1, crossing ())] by decide]
    simp [ArrowRel.formalSum, ← mk_single]
  exact ⟨h, fun h0 => one_ne_zero (smul_of_eq_zero_of_strands K false h2 (crossing ())
    (by decide) (by decide) (by decide) (by decide) (by decide) 1
    (by rw [one_smul, ← h]; exact h0))⟩

/-- For orientable foams too deleting a strand without arrow ends keeps the arrows on the
other strands. -/
theorem Aswo_op_delete_beside (h2 : (2 : K) ≠ 0) :
    ((Aswo K).op (Sum.inr (Sum.inl (Sum.inr (Sum.inr (End.tangle 4))), besideKind true))
        (inputO K (arrowBesideO K)) 1).1 = ArrowSpace.of K true (crossing ()) ∧
    ((Aswo K).op (Sum.inr (Sum.inl (Sum.inr (Sum.inr (End.tangle 4))), besideKind true))
        (inputO K (arrowBesideO K)) 1).1 ≠ 0 := by
  have hy : (arrowBesideO K 1).1 = ArrowSpace.of K true
      (Diagram.rewire wireBeside (Diagram.juxt (crossing ())
        (Diagram.juxt (strandWith [] 0) Diagram.empty))) := by
    refine (Aswo_op_wire_two K wireBeside _ _ _ _ 1).trans ?_
    rw [Finset.sum_eq_single (1, 0)]
    · have hs : ((Aswo K).op (Sum.inl (⟨[], _, wireStrand⟩, [])) (fun i => i.elim0) 0).1 =
          ArrowSpace.of K true (strandWith [] 0) := by
        have h := congrFun (wire_nil K true wireStrand (fun i => i.elim0)) 0
        rw [Pi.single_eq_same, rewire_of _ _ _ _ (by decide)] at h
        exact h.trans (congrArg _ (by decide))
      rw [single_same, hs, juxt_of _ _ _ _ (by decide) (by decide),
        juxt_of _ _ _ _ (by decide) (by decide), rewire_of _ _ _ _ (by decide)]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      have ha : a ≠ 1 := by
        rintro rfl
        exact hne (Prod.ext rfl (by omega))
      rw [single_ne _ _ _ _ _ ha, map_zero, LinearMap.zero_apply, map_zero]
    · intro hn
      exact absurd (Finset.mem_antidiagonal.2 (by norm_num)) hn
  have h : ((Aswo K).op (Sum.inr (Sum.inl (Sum.inr (Sum.inr (End.tangle 4))), besideKind true))
      (inputO K (arrowBesideO K)) 1).1 = ArrowSpace.of K true (crossing ()) := by
    rw [Aswo_op_aux, hy, aux_of _ _ _ _ (by decide),
      show ArrowOp.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 4))))
          (Diagram.rewire wireBeside (Diagram.juxt (crossing ())
            (Diagram.juxt (strandWith [] 0) Diagram.empty))) = [(1, crossing ())] by decide]
    simp [ArrowRel.formalSum, ← mk_single]
  exact ⟨h, fun h0 => one_ne_zero (smul_of_eq_zero_of_strands K true h2 (crossing ())
    (by decide) (by decide) (by decide) (by decide) (by decide) 1
    (by rw [one_smul, ← h]; exact h0))⟩

/-! ### An arrow tail next to a cap -/

/-- The wiring diagram that attaches the strand with the tail of the single arrow to a capped
strand and keeps the strand with its head. -/
def wireTailCap : WiringDiagram [[false, false, true, true], [false]] [false, false, true] :=
  WiringDiagram.ofList [3, 4, 6, 0, 1, 7, 2, 5] 0 (by decide)

/-- The skeleton of a capped strand beside a further strand: the skeleton of the output of
the wiring diagram `wireTailCap` on the skeleta of a crossing and of the cap. -/
def capStrandKind : ∀ o : Bool, (foamSig o).Kind
  | false => skeletonSig.cod (Sum.inl (⟨_, _, wireTailCap⟩,
      [genKind false (Sum.inl true), genKind false (Sum.inr (Sum.inr ()))]))
  | true => oSkeletonSig.cod (Sum.inl (⟨_, _, wireTailCap⟩,
      [genKind true (Sum.inl true), genKind true (Sum.inr (Sum.inr ()))]))

/-- The arrow from a capped strand to a further strand, its tail next to the cap, is an
element of degree `1` of the space of arrow diagrams on the skeleton of the two strands: it
is the single arrow wired to the cap. -/
theorem of_tailCap_mem (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.of K o (capAndStrand [Mark.over 0] [Mark.under 0] 1) ∈
      ArrowSpace.part K o (capStrandKind o) 1 := by
  have hd : Diagram.rewire wireTailCap
      (Diagram.juxt (crossing ()) (Diagram.juxt cap Diagram.empty)) =
      capAndStrand [Mark.over 0] [Mark.under 0] 1 := by
    decide
  rw [← hd]
  cases o
  · have h0 := ArrowSpace.gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen
      (fun D l => skeletonSig.cod (Sum.inl (D, l))) (fun i s => skeletonSig.cod (Sum.inr (i, s)))
      Sum.inl (Sum.inl (Sum.inl true))
    have h1 := ArrowSpace.gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen
      (fun D l => skeletonSig.cod (Sum.inl (D, l))) (fun i s => skeletonSig.cod (Sum.inr (i, s)))
      Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))
    exact Submodule.mem_map_of_mem (wire_two_mem_combOn K _ _ _ _ _ wireTailCap _ _ 1 0
      (crossing ()) cap h0 h1 _ rfl (by decide) (by decide) (by decide))
  · have h0 := ArrowSpace.gen_mem_combOn K (fun g => (wTFo.gen g).1)
      (fun g => foamGen (Sum.inl g)) (fun D l => oSkeletonSig.cod (Sum.inl (D, l)))
      (fun i s => oSkeletonSig.cod (Sum.inr (i, s))) id (Sum.inl true)
    have h1 := ArrowSpace.gen_mem_combOn K (fun g => (wTFo.gen g).1)
      (fun g => foamGen (Sum.inl g)) (fun D l => oSkeletonSig.cod (Sum.inl (D, l)))
      (fun i s => oSkeletonSig.cod (Sum.inr (i, s))) id (Sum.inr (Sum.inr ()))
    exact Submodule.mem_map_of_mem (wire_two_mem_combOn K _ _ _ _ _ wireTailCap _ _ 1 0
      (crossing ()) cap h0 h1 _ rfl (by decide) (by decide) (by decide))

/-- The remark of the source after the relation CP: an arrow tail next to a cap need not
vanish. Over a field of characteristic zero the arrow from a capped strand to a further
strand, its tail next to the cap, is an element of degree `1` of the space of arrow diagrams
on its skeleton that is not zero, with wens and without; the arrow in the other direction,
its head next to the cap, is zero by CP. -/
theorem tailCap_ne_zero (K : Type*) [Field K] [CharZero K] (o : Bool) :
    single K o 1 (capAndStrand [Mark.over 0] [Mark.under 0] 1) (of_tailCap_mem K o) 1 ≠ 0 ∧
      ArrowSpace.of K o (capAndStrand [Mark.under 0] [Mark.over 0] 1) = 0 := by
  refine ⟨fun h => ArrowSpace.of_tail_cap_ne_zero K o ?_,
    mk_eq_zero_of_mem K o _ (tail_cap_not_mem_span K o true).2.2⟩
  exact (single_same K o 1 _ (of_tailCap_mem K o)).symm.trans (congrArg Subtype.val h)

/-- CP is a relation on arrow heads only: the class of the arrow whose tail is next to a cap is
not zero, with wens and without. -/
theorem of_tailCap_ne_zero (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ArrowSpace.of K o (capAndStrand [Mark.over 0] [Mark.under 0] 1) ≠ 0 :=
  ArrowSpace.of_tail_cap_ne_zero K o

/-- In the structure of the arrow diagrams for orientable foams, over a field of
characteristic zero, wenjugation sends the arrow whose tail is next to a cap to its negative,
which is not zero and is not the arrow itself. -/
theorem Aswo_op_wenjugate_tailCap (K : Type*) [Field K] [CharZero K] :
    ((Aswo K).op (Sum.inr (Sum.inr (), capStrandKind true))
        (inputO K (single K true 1 (capAndStrand [Mark.over 0] [Mark.under 0] 1)
          (of_tailCap_mem K true))) 1).1 =
      -ArrowSpace.of K true (capAndStrand [Mark.over 0] [Mark.under 0] 1) ∧
    ((Aswo K).op (Sum.inr (Sum.inr (), capStrandKind true))
        (inputO K (single K true 1 (capAndStrand [Mark.over 0] [Mark.under 0] 1)
          (of_tailCap_mem K true))) 1).1 ≠ 0 ∧
    ((Aswo K).op (Sum.inr (Sum.inr (), capStrandKind true))
        (inputO K (single K true 1 (capAndStrand [Mark.over 0] [Mark.under 0] 1)
          (of_tailCap_mem K true))) 1).1 ≠
      ArrowSpace.of K true (capAndStrand [Mark.over 0] [Mark.under 0] 1) := by
  have h : ((Aswo K).op (Sum.inr (Sum.inr (), capStrandKind true))
      (inputO K (single K true 1 (capAndStrand [Mark.over 0] [Mark.under 0] 1)
        (of_tailCap_mem K true))) 1).1 =
      -ArrowSpace.of K true (capAndStrand [Mark.over 0] [Mark.under 0] 1) := by
    rw [Aswo_op_aux, single_same, aux_of _ _ _ _ (by decide),
      show ArrowOp.aux (Sum.inr ()) (capAndStrand [Mark.over 0] [Mark.under 0] 1) =
        [(-1, capAndStrand [Mark.over 0] [Mark.under 0] 1)] by decide]
    simp [ArrowRel.formalSum, ← mk_single]
  have h0 := ArrowSpace.of_tail_cap_ne_zero K true
  refine ⟨h, ?_, ?_⟩
  · rw [h, neg_ne_zero]
    exact h0
  · rw [h]
    intro h3
    have h4 : (2 : K) •
        ArrowSpace.of K true (capAndStrand [Mark.over 0] [Mark.under 0] 1) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h3]
      exact neg_add_cancel _
    rcases smul_eq_zero.1 h4 with h5 | h5
    · exact two_ne_zero h5
    · exact h0 h5

/-! ### The unzip of a capped edge with an arrow tail -/

/-- Over a field of characteristic zero the two diagrams in the unzip of a capped edge with
one arrow tail, which have the tail on one or on the other of the two capped strands, are
linearly independent in the quotient by the relations, with wens and without. So their sum is
not zero, and the two are distinct. -/
theorem unzip_tail_terms (K : Type*) [Field K] [CharZero K] (o : Bool) :
    (∀ a b : K, a • ArrowSpace.of K o (twoCaps [] [Mark.over 0] [Mark.under 0] 1) +
        b • ArrowSpace.of K o (twoCaps [Mark.over 0] [] [Mark.under 0] 1) = 0 →
          a = 0 ∧ b = 0) ∧
      ArrowSpace.of K o (twoCaps [] [Mark.over 0] [Mark.under 0] 1) +
        ArrowSpace.of K o (twoCaps [Mark.over 0] [] [Mark.under 0] 1) ≠ 0 ∧
      ArrowSpace.of K o (twoCaps [] [Mark.over 0] [Mark.under 0] 1) ≠
        ArrowSpace.of K o (twoCaps [Mark.over 0] [] [Mark.under 0] 1) := by
  have hind : ∀ a b : K, a • ArrowSpace.of K o (twoCaps [] [Mark.over 0] [Mark.under 0] 1) +
      b • ArrowSpace.of K o (twoCaps [Mark.over 0] [] [Mark.under 0] 1) = 0 →
        a = 0 ∧ b = 0 :=
    fun a b h => ArrowSpace.two_caps_tail_independent K o a b h
  refine ⟨hind, fun h => one_ne_zero (hind 1 1 (by rw [one_smul, one_smul]; exact h)).1,
    fun h => one_ne_zero (hind 1 (-1) ?_).1⟩
  rw [one_smul, neg_smul, one_smul, h, add_neg_cancel]

/-- Over a field of characteristic zero the diagram with one arrow whose tail is on the capped
stem of a vertex and whose head is on a further strand is not zero in the quotient by the
relations, for either type of the vertex, with wens and without: the unzip of the capped
stem sends it to the sum of two independent diagrams, and wenjugation exchanges the two
types up to sign. These are the diagrams of the tests `Asw_op_unzip_tail`,
`Aswo_op_unzip_tail` and `Aswo_op_wenjugate_tail`, whose two sides are therefore not zero. -/
theorem cappedVertex_tail_ne_zero (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ArrowSpace.of K o (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1) ≠ 0 ∧
      ArrowSpace.of K o (cappedVertex false [] [] [Mark.over 0] [Mark.under 0] 1) ≠ 0 := by
  have h1 : ArrowSpace.of K o (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1) ≠ 0 := by
    intro h
    have h2 := aux_of (K := K) (o := o) (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
      (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1) (by decide)
    rw [h, map_zero,
      show ArrowOp.aux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
          (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1) =
        [(1, twoCaps [] [Mark.over 0] [Mark.under 0] 1),
          (1, twoCaps [Mark.over 0] [] [Mark.under 0] 1)] by decide] at h2
    refine (unzip_tail_terms K o).2.1 ?_
    rw [h2]
    simp [ArrowRel.formalSum, ← mk_single]
  refine ⟨h1, fun h => h1 ?_⟩
  have h2 := aux_of (K := K) (o := o) (Sum.inr ())
    (cappedVertex false [] [] [Mark.over 0] [Mark.under 0] 1) (by decide)
  rw [h, map_zero,
    show ArrowOp.aux (Sum.inr ()) (cappedVertex false [] [] [Mark.over 0] [Mark.under 0] 1) =
      [(-1, cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1)] by decide] at h2
  have h3 : -ArrowSpace.of K o (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1) = 0 := by
    rw [h2]
    simp [ArrowRel.formalSum, ← mk_single]
  exact neg_eq_zero.1 h3

/-! ### The relations span the subspace that is divided out -/

/-- **The subspace that is divided out is the linear span of the relations.** The closure
under the disjoint unions, the wiring diagrams and the auxiliary operations, which enters the
definition of the space of arrow diagrams, adds nothing to the relations 4T, TC, RI, VI and CP
and, with wens, FR, W², CW and TV: every operation sends a relation to a combination of
relations. So the space of arrow diagrams is the space of formal combinations of diagrams
modulo the relations, as in the source, and no operation forces a further identification. -/
theorem ideal_eq_span_arrowRel (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.ideal K o = Submodule.span K (ArrowRel K o) :=
  ArrowSpace.ideal_eq_span K o

/-- A formal combination of diagrams is zero in the space of arrow diagrams exactly when it
is a combination of relations. -/
theorem mk_eq_zero_iff (K : Type*) [Field K] (o : Bool) (x : Diagram Unit →₀ K) :
    ArrowSpace.mk K o x = 0 ↔ x ∈ Submodule.span K (ArrowRel K o) := by
  rw [← ideal_eq_span_arrowRel]
  exact Submodule.Quotient.mk_eq_zero _

/-- Two formal combinations of diagrams have the same class in the space of arrow diagrams
exactly when their difference is a combination of relations. -/
theorem mk_eq_mk_iff (K : Type*) [Field K] (o : Bool) (x y : Diagram Unit →₀ K) :
    ArrowSpace.mk K o x = ArrowSpace.mk K o y ↔ x - y ∈ Submodule.span K (ArrowRel K o) := by
  rw [← ideal_eq_span_arrowRel]
  exact Submodule.Quotient.eq _

/-- Every auxiliary operation (the orientation switch, the unzip and the deletion of a long
strand at an end, and wenjugation) sends a combination of relations to a combination of
relations: the operations respect the relations, and this is what makes them well defined on
the space of arrow diagrams. -/
theorem auxLin_mem_span_arrowRel (K : Type*) [Field K] (o : Bool)
    (i : (End ⊕ End ⊕ End) ⊕ Unit) {x : Diagram Unit →₀ K}
    (hx : x ∈ Submodule.span K (ArrowRel K o)) :
    ArrowSpace.auxLin K i x ∈ Submodule.span K (ArrowRel K o) :=
  (ArrowSpace.stable_span_arrowRel K o).2.2.2 i x hx

/-- The action of every wiring diagram sends a combination of relations to a combination of
relations. -/
theorem rewireLin_mem_span_arrowRel (K : Type*) [Field K] (o : Bool) {ins : List (List Bool)}
    {out : List Bool} (W : WiringDiagram ins out) {x : Diagram Unit →₀ K}
    (hx : x ∈ Submodule.span K (ArrowRel K o)) :
    ArrowSpace.rewireLin K W x ∈ Submodule.span K (ArrowRel K o) :=
  (ArrowSpace.stable_span_arrowRel K o).2.2.1 ins out W x hx

/-- The disjoint union with a diagram, on either side, sends a combination of relations to a
combination of relations. -/
theorem juxtLin_mem_span_arrowRel (K : Type*) [Field K] (o : Bool) (a : Diagram Unit)
    {x : Diagram Unit →₀ K} (hx : x ∈ Submodule.span K (ArrowRel K o)) :
    ArrowSpace.juxtLin K (Finsupp.single a 1) x ∈ Submodule.span K (ArrowRel K o) ∧
      ArrowSpace.juxtLin K x (Finsupp.single a 1) ∈ Submodule.span K (ArrowRel K o) :=
  ⟨(ArrowSpace.stable_span_arrowRel K o).1 a x hx,
    (ArrowSpace.stable_span_arrowRel K o).2.1 a x hx⟩

/-- The space of arrow diagrams has the universal property of the quotient by the relations:
a linear map on the formal combinations of diagrams that vanishes on the relations 4T, TC, RI,
VI and CP (and FR, W², CW and TV with wens) factors through the space of arrow diagrams. No
condition on the operations is needed. -/
theorem exists_lift_of_forall_arrowRel (K : Type*) [Field K] (o : Bool) {M : Type*}
    [AddCommGroup M] [Module K M] (φ : (Diagram Unit →₀ K) →ₗ[K] M)
    (hφ : ∀ r ∈ ArrowRel K o, φ r = 0) :
    ∃ ψ : ArrowSpace.Raw K o →ₗ[K] M, ∀ x, ψ (ArrowSpace.mk K o x) = φ x := by
  refine ⟨(ArrowSpace.ideal K o).liftQ φ ?_, fun x => rfl⟩
  rw [ideal_eq_span_arrowRel]
  exact Submodule.span_le.2 hφ

/-! ### Arrow diagrams on a vertex and on two strands -/

/-- **Lemma 4.6 of the source: placing arrow diagrams on two strands on the two edges that
merge at a vertex is injective**, for orientable foams (`o = true`) and for w-tangled foams,
whose skeleta carry wens (`o = false`). There is a linear map from the algebra of arrow
diagrams on two strands to the space of arrow diagrams that sends the class of a combination
of diagrams on two strands to the class of the combination placed on the outer and the inner
edge of the vertex, and it is injective: the relations of arrow diagrams on the vertex, VI and
the relations of wens among them, add no relation between the diagrams on two strands. -/
theorem exists_injective_place_vertex (K : Type*) [Field K] (o : Bool) :
    ∃ φ : ArrowAlgebra K 2 →ₗ[K] ArrowSpace.Raw K o,
      (∀ x : MonoidAlgebra K (StrandDiagram 2), φ (ArrowAlgebra.mk K 2 x) =
        ArrowSpace.mk K o (Finsupp.mapDomain
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff)) ∧
        Function.Injective φ := by
  obtain ⟨φ, hφ⟩ := ArrowSpace.exists_placeMap K o (vertex true)
    ![End.tangle 0, End.tangle 1] (by decide) (by decide) (by decide)
  refine ⟨φ, hφ, ?_⟩
  cases o
  · exact ArrowSpace.injective_of_place_vertex_wen K φ hφ
  · obtain ⟨Φ, hΦ, hΦp⟩ := ArrowSpace.exists_vertexPush K
    obtain ⟨ψ, hψ⟩ := exists_lift_of_forall_arrowRel K true Φ hΦ
    refine Function.LeftInverse.injective (g := ψ) fun a => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    change ψ (φ (ArrowAlgebra.mk K 2 x)) = ArrowAlgebra.mk K 2 x
    rw [hφ, hψ, hΦp]

/-- **Lemma 4.6 of the source: the arrow diagrams on the vertex are the arrow diagrams on two
strands**, for orientable foams (`o = true`) and for w-tangled foams (`o = false`). The
injective map of `exists_injective_place_vertex`, which places arrow diagrams on two strands on
the two edges that merge at the vertex, maps the part of degree `m` of the algebra of arrow
diagrams on two strands onto the space of arrow diagrams of degree `m` on the skeleton of the
vertex. Every diagram on two strands, placed on the vertex, is an arrow diagram on its
skeleton, since it is built from single arrows by wiring diagrams; and every arrow diagram on
the vertex is of this form, since the wens on the edges of the vertex cancel in pairs, at the
cost of signs, and the relation VI pushes all arrow ends off the stem. So the space of arrow
diagrams on the vertex is, degree by degree, the space of arrow diagrams on two strands. -/
theorem exists_injective_place_vertex_onto (K : Type*) [Field K] (o : Bool) :
    ∃ φ : ArrowAlgebra K 2 →ₗ[K] ArrowSpace.Raw K o,
      (∀ x : MonoidAlgebra K (StrandDiagram 2), φ (ArrowAlgebra.mk K 2 x) =
        ArrowSpace.mk K o (Finsupp.mapDomain
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff)) ∧
        Function.Injective φ ∧
        ∀ m, (ArrowAlgebra.degreePart K 2 m).map φ =
          ArrowSpace.part K o (genKind o (Sum.inr (Sum.inl (true, true, false, false)))) m := by
  obtain ⟨φ, hφ, hinj⟩ := exists_injective_place_vertex K o
  refine ⟨φ, hφ, hinj, fun m => le_antisymm ?_ ?_⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, rfl, rfl⟩
    have e : φ (ArrowAlgebra.of K D) = ArrowSpace.of K o
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D) := by
      change φ (ArrowAlgebra.mk K 2 (MonoidAlgebra.single D 1)) = _
      rw [hφ]
      simp [ArrowSpace.of]
    rw [SetLike.mem_coe, Submodule.mem_comap, e]
    cases o
    · exact ArrowSpace.of_place_vertex_mem K false D
    · exact ArrowSpace.of_place_vertex_mem K true D
  · cases o
    · exact ArrowSpace.part_vertex_le_map_wen K φ hφ m
    · exact ArrowSpace.part_vertex_le_map K φ hφ m

/-- **The arrow diagrams on the strand with a wen are the arrow diagrams on one strand, placed
after the wen.** There is a linear map from the algebra of arrow diagrams on one strand to the
space of arrow diagrams on skeleta with wens that sends the class of a combination of diagrams
on one strand to the class of the combination placed on the strand after the wen, and it maps
the part of degree `m` of the algebra onto the space of arrow diagrams of degree `m` on the
skeleton of the wen: a placed diagram is built from single arrows and the wen by wiring
diagrams, and on the skeleton of the wen the arrow ends before the wen pass it at the cost of
signs (FR) and the wens cancel in pairs. -/
theorem exists_place_wen_onto (K : Type*) [Field K] :
    ∃ φ : ArrowAlgebra K 1 →ₗ[K] ArrowSpace.Raw K false,
      (∀ x : MonoidAlgebra K (StrandDiagram 1), φ (ArrowAlgebra.mk K 1 x) =
        ArrowSpace.mk K false (Finsupp.mapDomain
          (StrandDiagram.place wen ![End.tangle 0]) x.coeff)) ∧
        ∀ m, (ArrowAlgebra.degreePart K 1 m).map φ =
          ArrowSpace.part K false (wTF.gen (Sum.inr ())).1 m := by
  obtain ⟨φ, hφ⟩ := ArrowSpace.exists_placeMap K false wen ![End.tangle 0] (by decide)
    (by decide) (by decide)
  refine ⟨φ, hφ, fun m => le_antisymm ?_ (ArrowSpace.part_wen_le_map K φ hφ m)⟩
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨D, rfl, rfl⟩
  have e : φ (ArrowAlgebra.of K D) = ArrowSpace.of K false
      (StrandDiagram.place wen ![End.tangle 0] D) := by
    change φ (ArrowAlgebra.mk K 1 (MonoidAlgebra.single D 1)) = _
    rw [hφ]
    simp [ArrowSpace.of]
  rw [SetLike.mem_coe, Submodule.mem_comap, e]
  exact ArrowSpace.of_place_wen_mem K D

/-! ### The spaces of arrow diagrams on different skeleta -/

/-- Over a field in which `2` is not zero, the single arrow between two strands, the element
of degree `1` of the space of arrow diagrams on the skeleton of a crossing, is not an
element of the space of arrow diagrams on the skeleton of a vertex, of either type and with
any directions of its edges, or of the cap, in any degree: the spaces of arrow diagrams are
graded by the skeleta, and an arrow diagram on one skeleton is no arrow diagram on a
skeleton with other numbers of ends, of vertices or of caps. -/
theorem of_arrow_notMem_part (K : Type*) [Field K] (o : Bool) (h2 : (2 : K) ≠ 0)
    (g : (Bool × Bool × Bool × Bool) ⊕ Unit) (m : ℕ) :
    ArrowSpace.of K o (crossing ()) ∉ ArrowSpace.part K o (genKind o (Sum.inr g)) m := by
  intro h
  have hV : ArrowFlow.V (fun _ => ((1 : K), (1 : K))) (crossing ()) ≠ 0 := by
    rw [ArrowFlow.V_const_one (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact one_ne_zero
  have hne : ∀ g : (Bool × Bool × Bool × Bool) ⊕ Unit,
      (foamGen (Sum.inl (Sum.inr g))).ends ≠ (crossing ()).ends := by
    decide
  cases o
  · exact hne g (ArrowSpace.counts_eq_of_of_mem_part_false h2 _ hV _ m h
      (e := foamGen (Sum.inl (Sum.inr g))) rfl).1
  · exact hne g (ArrowSpace.counts_eq_of_of_mem_part_true h2 _ hV _ m h
      (e := foamGen (Sum.inl (Sum.inr g))) rfl).1

/-- Over a field in which `2` is not zero, the spaces of arrow diagrams of degree `1` on the
skeleton of a crossing and on the skeleton of a vertex or of the cap are different subspaces
of the space of all arrow diagrams. -/
theorem part_crossing_ne_part (K : Type*) [Field K] (o : Bool) (h2 : (2 : K) ≠ 0)
    (g : (Bool × Bool × Bool × Bool) ⊕ Unit) :
    ArrowSpace.part K o (genKind o (Sum.inl true)) 1 ≠
      ArrowSpace.part K o (genKind o (Sum.inr g)) 1 := fun h =>
  of_arrow_notMem_part K o h2 g 1 (h ▸ of_arrow_mem K o)

/-- The skeleta of the two vertices drawn in the source, the one at which two edges merge
into the stem and the one at which the stem splits into two edges, are different, with wens
and without, although they have the same numbers of ends, of vertices and of caps. -/
theorem genKind_vertex_ne (o : Bool) :
    genKind o (Sum.inr (Sum.inl (true, true, false, false))) ≠
      genKind o (Sum.inr (Sum.inl (false, false, true, true))) := by
  intro h
  have key : ¬ParityEq (foamGen (Sum.inl (Sum.inr (Sum.inl (true, true, false, false)))))
      (foamGen (Sum.inl (Sum.inr (Sum.inl (false, false, true, true))))) := by
    intro hp
    have := hp.2.2.2
    revert this
    decide
  cases o
  · exact key (Skeleton.parityEq_of_mk_eq (congrArg Subtype.val h))
  · exact key (Skeleton.parityEq_of_mk_eq_orientable (congrArg Subtype.val h))

/-- **In degree zero the spaces of arrow diagrams on two different skeleta have no diagram
in common**, over any field, with wens and without: a valid diagram without arrow ends whose
skeleton is `s` is not an element of degree `0` of the space of arrow diagrams on another
skeleton `s'`. So the space of arrow diagrams on a skeleton depends on the skeleton, also
among skeleta with the same numbers of ends, of vertices and of caps. -/
theorem of_notMem_part_zero (K : Type*) [Field K] (o : Bool) {s s' : (foamSig o).Kind}
    (hne : s ≠ s') {d : Diagram Unit} (hd : d.Valid) (hb : ∀ m ∈ d.marks, m = Mark.wen)
    (hs : ArrowSpace.IsOnSkeleton o s d) :
    ArrowSpace.of K o d ∉ ArrowSpace.part K o s' 0 :=
  ArrowSpace.of_not_mem_part_zero_of_ne K o s s' hne d hd hb hs

/-- The vertex at which two edges merge, an element of degree `0` of the space of arrow
diagrams on its skeleton (`of_vertex_mem`), is not an element of degree `0` of the space of
arrow diagrams on the skeleton of the vertex at which the stem splits, and the vertex at
which the stem splits is not one on the skeleton of the vertex at which two edges merge. -/
theorem of_vertex_notMem_part_zero (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.of K o (vertex true) ∉
        ArrowSpace.part K o (genKind o (Sum.inr (Sum.inl (false, false, true, true)))) 0 ∧
      ArrowSpace.of K o (vertex false) ∉
        ArrowSpace.part K o (genKind o (Sum.inr (Sum.inl (true, true, false, false)))) 0 := by
  refine ⟨of_notMem_part_zero K o (genKind_vertex_ne o) (by decide) (by decide) ?_,
    of_notMem_part_zero K o (genKind_vertex_ne o).symm (by decide) (by decide) ?_⟩
  · cases o <;> rfl
  · cases o <;> rfl

/-! ### The diagrams of the unzips and of wenjugation are arrow diagrams on their skeleta -/

/-- The arrow from a capped strand to a further strand, its tail next to the cap, as a
combination of diagrams on the skeleton of the two strands. -/
theorem single_tailCap_mem_combOn (K : Type*) [Field K] :
    Finsupp.single (capAndStrand [Mark.over 0] [Mark.under 0] 1) (1 : K) ∈
        ArrowSpace.combOn K (fun g => (wTF.gen g).1) foamGen
          (fun D l => skeletonSig.cod (Sum.inl (D, l)))
          (fun i s => skeletonSig.cod (Sum.inr (i, s))) Sum.inl (capStrandKind false) 1 ∧
      Finsupp.single (capAndStrand [Mark.over 0] [Mark.under 0] 1) (1 : K) ∈
        ArrowSpace.combOn K (fun g => (wTFo.gen g).1) (fun g => foamGen (Sum.inl g))
          (fun D l => oSkeletonSig.cod (Sum.inl (D, l)))
          (fun i s => oSkeletonSig.cod (Sum.inr (i, s))) id (capStrandKind true) 1 := by
  have hd : Diagram.rewire wireTailCap
      (Diagram.juxt (crossing ()) (Diagram.juxt cap Diagram.empty)) =
      capAndStrand [Mark.over 0] [Mark.under 0] 1 := by
    decide
  rw [← hd]
  constructor
  · have h0 := ArrowSpace.gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen
      (fun D l => skeletonSig.cod (Sum.inl (D, l))) (fun i s => skeletonSig.cod (Sum.inr (i, s)))
      Sum.inl (Sum.inl (Sum.inl true))
    have h1 := ArrowSpace.gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen
      (fun D l => skeletonSig.cod (Sum.inl (D, l))) (fun i s => skeletonSig.cod (Sum.inr (i, s)))
      Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))
    exact wire_two_mem_combOn K _ _ _ _ _ wireTailCap _ _ 1 0
      (crossing ()) cap h0 h1 _ rfl (by decide) (by decide) (by decide)
  · have h0 := ArrowSpace.gen_mem_combOn K (fun g => (wTFo.gen g).1)
      (fun g => foamGen (Sum.inl g)) (fun D l => oSkeletonSig.cod (Sum.inl (D, l)))
      (fun i s => oSkeletonSig.cod (Sum.inr (i, s))) id (Sum.inl true)
    have h1 := ArrowSpace.gen_mem_combOn K (fun g => (wTFo.gen g).1)
      (fun g => foamGen (Sum.inl g)) (fun D l => oSkeletonSig.cod (Sum.inl (D, l)))
      (fun i s => oSkeletonSig.cod (Sum.inr (i, s))) id (Sum.inr (Sum.inr ()))
    exact wire_two_mem_combOn K _ _ _ _ _ wireTailCap _ _ 1 0
      (crossing ()) cap h0 h1 _ rfl (by decide) (by decide) (by decide)

/-- The wiring diagram that attaches the stem of the vertex at which two edges merge to the
capped strand of a diagram on a capped strand and a further strand. -/
def wireCappedVertex :
    WiringDiagram [[false, false, true], [false, false, true]] [false, false, false, true] :=
  WiringDiagram.ofList [4, 5, 8, 9, 0, 1, 7, 6, 2, 3] 0 (by decide)

/-- The skeleton of the vertex at which two edges merge into a capped stem, beside a further
strand: the skeleton of the output of the wiring diagram `wireCappedVertex` on the skeleta of
the vertex and of a capped strand beside a further strand. -/
def cappedVertexKind : ∀ o : Bool, (foamSig o).Kind
  | false => skeletonSig.cod (Sum.inl (⟨_, _, wireCappedVertex⟩,
      [genKind false (Sum.inr (Sum.inl (true, true, false, false))), capStrandKind false]))
  | true => oSkeletonSig.cod (Sum.inl (⟨_, _, wireCappedVertex⟩,
      [genKind true (Sum.inr (Sum.inl (true, true, false, false))), capStrandKind true]))

/-- The diagram with one arrow whose tail is on the capped stem of the vertex at which two
edges merge and whose head is on a further strand is an element of degree `1` of the space of
arrow diagrams on its skeleton: it is the vertex wired to the arrow whose tail is next to a
cap. This is the diagram of the tests `Asw_op_unzip_tail`, `Aswo_op_unzip_tail` and
`Aswo_op_wenjugate_tail`, which are therefore statements about an element that exists. -/
theorem of_cappedVertex_tail_mem (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.of K o (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1) ∈
      ArrowSpace.part K o (cappedVertexKind o) 1 := by
  have hd : Diagram.rewire wireCappedVertex (Diagram.juxt (vertex true)
      (Diagram.juxt (capAndStrand [Mark.over 0] [Mark.under 0] 1) Diagram.empty)) =
      cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1 := by
    decide
  rw [← hd]
  cases o
  · have h0 := ArrowSpace.gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen
      (fun D l => skeletonSig.cod (Sum.inl (D, l))) (fun i s => skeletonSig.cod (Sum.inr (i, s)))
      Sum.inl (Sum.inl (Sum.inr (Sum.inl (true, true, false, false))))
    exact Submodule.mem_map_of_mem (wire_two_mem_combOn K _ _ _ _ _ wireCappedVertex _ _ 0 1
      (vertex true) (capAndStrand [Mark.over 0] [Mark.under 0] 1) h0
      (single_tailCap_mem_combOn K).1 _ rfl (by decide) (by decide) (by decide))
  · have h0 := ArrowSpace.gen_mem_combOn K (fun g => (wTFo.gen g).1)
      (fun g => foamGen (Sum.inl g)) (fun D l => oSkeletonSig.cod (Sum.inl (D, l)))
      (fun i s => oSkeletonSig.cod (Sum.inr (i, s))) id
      (Sum.inr (Sum.inl (true, true, false, false)))
    exact Submodule.mem_map_of_mem (wire_two_mem_combOn K _ _ _ _ _ wireCappedVertex _ _ 0 1
      (vertex true) (capAndStrand [Mark.over 0] [Mark.under 0] 1) h0
      (single_tailCap_mem_combOn K).2 _ rfl (by decide) (by decide) (by decide))

/-- In `𝒜ˢʷ`, over a field of characteristic zero, the unzip of the capped stem sends the
element of degree one given by the arrow whose tail is on the stem to the sum of the two
diagrams with the tail on one of the two capped strands, and this sum is not zero. -/
theorem Asw_op_unzip_tail_elt (K : Type*) [Field K] [CharZero K] :
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inl (End.leg 0 0)), cappedVertexKind false))
        (input K (single K false 1 (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1)
          (of_cappedVertex_tail_mem K false))) 1).1 =
      ArrowSpace.of K false (twoCaps [] [Mark.over 0] [Mark.under 0] 1) +
        ArrowSpace.of K false (twoCaps [Mark.over 0] [] [Mark.under 0] 1) ∧
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inl (End.leg 0 0)), cappedVertexKind false))
        (input K (single K false 1 (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1)
          (of_cappedVertex_tail_mem K false))) 1).1 ≠ 0 := by
  have h := Asw_op_unzip_tail K (cappedVertexKind false)
    ⟨_, of_cappedVertex_tail_mem K false⟩ rfl
  exact ⟨h, fun h0 => (unzip_tail_terms K false).2.1 (h.symm.trans h0)⟩

/-- For orientable foams too, over a field of characteristic zero, the unzip of the capped
stem sends the element of degree one given by the arrow whose tail is on the stem to the sum
of the two diagrams with the tail on one of the two capped strands, which is not zero, and
wenjugation sends it to the negative of the diagram on the vertex of the other type, which is
not zero either. -/
theorem Aswo_op_tail_elt (K : Type*) [Field K] [CharZero K] :
    (((Aswo K).op (Sum.inr (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))), cappedVertexKind true))
        (inputO K (single K true 1 (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1)
          (of_cappedVertex_tail_mem K true))) 1).1 =
      ArrowSpace.of K true (twoCaps [] [Mark.over 0] [Mark.under 0] 1) +
        ArrowSpace.of K true (twoCaps [Mark.over 0] [] [Mark.under 0] 1) ∧
    ((Aswo K).op (Sum.inr (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))), cappedVertexKind true))
        (inputO K (single K true 1 (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1)
          (of_cappedVertex_tail_mem K true))) 1).1 ≠ 0) ∧
    ((Aswo K).op (Sum.inr (Sum.inr (), cappedVertexKind true))
        (inputO K (single K true 1 (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1)
          (of_cappedVertex_tail_mem K true))) 1).1 =
      -ArrowSpace.of K true (cappedVertex false [] [] [Mark.over 0] [Mark.under 0] 1) ∧
    ((Aswo K).op (Sum.inr (Sum.inr (), cappedVertexKind true))
        (inputO K (single K true 1 (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1)
          (of_cappedVertex_tail_mem K true))) 1).1 ≠ 0 := by
  have h := Aswo_op_unzip_tail K (cappedVertexKind true)
    ⟨_, of_cappedVertex_tail_mem K true⟩ rfl
  have h' := Aswo_op_wenjugate_tail K (cappedVertexKind true)
    ⟨_, of_cappedVertex_tail_mem K true⟩ rfl
  refine ⟨⟨h, fun h0 => (unzip_tail_terms K true).2.1 (h.symm.trans h0)⟩, h', fun h0 => ?_⟩
  exact (cappedVertex_tail_ne_zero K true).2 (neg_eq_zero.1 (h'.symm.trans h0))

/-- Wenjugation sends the element of degree one given by the arrow whose tail is on the capped
stem to the negative of the diagram on the vertex of the other type, which is not zero. -/
theorem Aswo_op_wenjugate_tail_elt (K : Type*) [Field K] [CharZero K] :
    ((Aswo K).op (Sum.inr (Sum.inr (), cappedVertexKind true))
        (inputO K (single K true 1 (cappedVertex true [] [] [Mark.over 0] [Mark.under 0] 1)
          (of_cappedVertex_tail_mem K true))) 1).1 =
      -ArrowSpace.of K true (cappedVertex false [] [] [Mark.over 0] [Mark.under 0] 1) ∧
    -ArrowSpace.of K true (cappedVertex false [] [] [Mark.over 0] [Mark.under 0] 1) ≠ 0 :=
  have h := (Aswo_op_tail_elt K).2
  ⟨h.1, h.1 ▸ h.2⟩

/-- The wiring diagram that puts the two strands of the single arrow on the stem of the
vertex at which two edges merge, the head before the tail. -/
def wireStem :
    WiringDiagram [[false, false, true, true], [false, false, true]] [false, false, true] :=
  WiringDiagram.ofList [7, 8, 5, 6, 9, 2, 3, 0, 1, 4] 0 (by decide)

/-- The wiring diagram that joins the stem of a vertex at which two edges merge to the stem
of a vertex at which the stem splits. -/
def wireZip :
    WiringDiagram [[false, false, true], [false, true, true]] [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 8, 9, 0, 1, 7, 6, 2, 3] 0 (by decide)

/-- The skeleton of two vertices joined along their stems, in the w-tangled foams: the
skeleton of the output of the wiring diagram `wireZip` on the skeleton of the vertex at
which two edges merge, with an arrow wired to its stem by `wireStem`, and the skeleton of
the vertex at which the stem splits. -/
def zipEdgeKind : skeletonSig.Kind :=
  skeletonSig.cod (Sum.inl (⟨_, _, wireZip⟩,
    [skeletonSig.cod (Sum.inl (⟨_, _, wireStem⟩,
      [genKind false (Sum.inl true),
        genKind false (Sum.inr (Sum.inl (true, true, false, false)))])),
      genKind false (Sum.inr (Sum.inl (false, false, true, true)))]))

/-- The diagram with one arrow whose two ends are on the edge between two vertices is an
element of degree `1` of the space of arrow diagrams on its skeleton: it is the single arrow
wired to the stem of a vertex, wired to a second vertex. This is the diagram of the test
`Asw_op_unzip_edge`, which is therefore a statement about an element that exists. -/
theorem of_zipEdge_mem (K : Type*) [Field K] :
    ArrowSpace.of K false (zipEdge [Mark.under 0, Mark.over 0] 1) ∈
      ArrowSpace.part K false zipEdgeKind 1 := by
  have hd : Diagram.rewire wireZip (Diagram.juxt
      (Diagram.rewire wireStem (Diagram.juxt (crossing ()) (Diagram.juxt (vertex true)
        Diagram.empty))) (Diagram.juxt (vertex false) Diagram.empty)) =
      zipEdge [Mark.under 0, Mark.over 0] 1 := by
    decide
  rw [← hd]
  have h0 := ArrowSpace.gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen
    (fun D l => skeletonSig.cod (Sum.inl (D, l))) (fun i s => skeletonSig.cod (Sum.inr (i, s)))
    Sum.inl (Sum.inl (Sum.inl true))
  have h1 := ArrowSpace.gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen
    (fun D l => skeletonSig.cod (Sum.inl (D, l))) (fun i s => skeletonSig.cod (Sum.inr (i, s)))
    Sum.inl (Sum.inl (Sum.inr (Sum.inl (true, true, false, false))))
  have h2 := ArrowSpace.gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen
    (fun D l => skeletonSig.cod (Sum.inl (D, l))) (fun i s => skeletonSig.cod (Sum.inr (i, s)))
    Sum.inl (Sum.inl (Sum.inr (Sum.inl (false, false, true, true))))
  have h3 := wire_two_mem_combOn K _ _ _ _ _ wireStem _ _ 1 0
    (crossing ()) (vertex true) h0 h1 _ rfl (by decide) (by decide) (by decide)
  exact Submodule.mem_map_of_mem (wire_two_mem_combOn K _ _ _ _ _ wireZip _ _ 1 0
    _ (vertex false) h3 h2 _ rfl (by decide) (by decide) (by decide))

/-- In `𝒜ˢʷ`, over a field in which `2` is not zero, the unzip of the edge between two
vertices sends the element of degree one given by the arrow with both ends on the edge to the
sum of the four diagrams with each end on one of the two copies of the edge, and this sum is
not zero. -/
theorem Asw_op_unzip_edge_elt (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inl (End.leg 0 0)), zipEdgeKind))
        (input K (single K false 1 (zipEdge [Mark.under 0, Mark.over 0] 1)
          (of_zipEdge_mem K))) 1).1 =
      ArrowSpace.of K false (outerInner [] [Mark.under 0, Mark.over 0] 1) +
        ArrowSpace.of K false (outerInner [Mark.under 0] [Mark.over 0] 1) +
        ArrowSpace.of K false (outerInner [Mark.over 0] [Mark.under 0] 1) +
        ArrowSpace.of K false (outerInner [Mark.under 0, Mark.over 0] [] 1) ∧
    ((Asw K).op (Sum.inr (Sum.inr (Sum.inl (End.leg 0 0)), zipEdgeKind))
        (input K (single K false 1 (zipEdge [Mark.under 0, Mark.over 0] 1)
          (of_zipEdge_mem K))) 1).1 ≠ 0 := by
  have h := Asw_op_unzip_edge K zipEdgeKind ⟨_, of_zipEdge_mem K⟩ rfl
  refine ⟨h, fun h0 => one_ne_zero (α := K) ?_⟩
  have h1 := h.symm.trans h0
  exact (outerInner_independent K false h2 1 1 1 1 (by simpa using h1)).1

/-! ### The signs of wens and of wenjugation in every degree -/

/-- A valid diagram has as many arrow tails among its marks as it has arrows. -/
theorem countP_isTail_marks (d : Diagram Unit) (hd : d.Valid) :
    d.marks.countP ArrowOp.isTail = d.chords.length := by
  have h := hd.2.countP_eq ArrowOp.isTail
  rw [List.countP_filter] at h
  have e : ∀ m ∈ d.marks,
      (ArrowOp.isTail m && decide (m ≠ Mark.wen)) = ArrowOp.isTail m := by
    intro m _
    rcases m with (c | c) | ⟨⟩ <;> rfl
  rw [List.countP_congr fun m hm => by rw [e m hm]] at h
  rw [h, List.countP_flatMap]
  have e1 : ∀ c ∈ List.range d.chords.length,
      (List.countP ArrowOp.isTail ∘ fun c => [Mark.over c, Mark.under c]) c = 1 :=
    fun c _ => rfl
  rw [List.map_congr_left e1, List.map_const', List.sum_replicate, List.length_range,
    smul_eq_mul, mul_one]

/-- **A wen passes an arrow diagram on a strand with one sign for every arrow**, in the space
of arrow diagrams on skeleta with wens: for a valid diagram with `n` arrows on one strand
whose word `u` has no wen, the class of the diagram with a wen before `u` is `(-1)ⁿ` times
the class of the diagram with the wen after `u`. The wen passes every arrow head and
anticommutes with every arrow tail (FR), and the diagram has `n` tails. -/
theorem of_fr_wenjugate (u : List Mark) (n : ℕ) (hu : Mark.wen ∉ u)
    (hv : (strandWith u n).Valid) :
    ArrowSpace.of K false (strandWith (Mark.wen :: u) n) =
      (-1 : K) ^ n • ArrowSpace.of K false (strandWith (u ++ [Mark.wen]) n) := by
  have h := fr_wenjugate_mem K u n hu hv
  have hn : u.countP ArrowOp.isTail = n := by
    have h1 := countP_isTail_marks (strandWith u n) hv
    rw [marks_strandWith] at h1
    exact h1.trans List.length_replicate
  have e : ArrowRel.formalSum K ([(((-1) ^ n : ℤ), strandWith u n)].map
      fun t => (t.1, t.2.mapWords (· ++ [Mark.wen]))) =
        ((-1) ^ n : K) • Finsupp.single (strandWith (u ++ [Mark.wen]) n) 1 := by
    simp [ArrowRel.formalSum, mapWords_strandWith]
  rw [← ideal_eq_span_arrowRel, aux_wenjugate_strandWith, hn, e] at h
  have h1 := (Submodule.Quotient.mk_eq_zero (ArrowSpace.ideal K false)).2 h
  rw [Submodule.Quotient.mk_sub, sub_eq_zero, Submodule.Quotient.mk_smul] at h1
  exact h1

/-- **Wenjugation multiplies a diagram with `n` arrows by `(-1)ⁿ`**, one sign for every arrow
tail, and changes the types of its vertices: for every sequence of arrow diagrams on a
skeleton, for orientable foams, whose element of degree `m` is a multiple of the class of a
valid diagram. -/
theorem Aswo_op_wenjugate_of (α : oSkeletonSig.Kind) (y : ∀ m, ArrowSpace K true α m) (m : ℕ)
    (c : K) (d : Diagram Unit) (hd : d.Valid) (hy : (y m).1 = c • ArrowSpace.of K true d) :
    ((Aswo K).op (Sum.inr (Sum.inr (), α)) (inputO K y) m).1 =
      ((-1) ^ d.chords.length * c) •
        ArrowSpace.of K true (d.setVertices (d.vertices.map not)) := by
  rw [Aswo_op_aux, hy, map_smul, aux_of _ _ _ _ hd]
  change c • ArrowSpace.mk K true (ArrowRel.formalSum K
    [((-1) ^ d.marks.countP ArrowOp.isTail, d.setVertices (d.vertices.map not))]) = _
  rw [countP_isTail_marks d hd]
  have e : ArrowRel.formalSum K
      [(((-1) ^ d.chords.length : ℤ), d.setVertices (d.vertices.map not))] =
        ((-1) ^ d.chords.length : K) • Finsupp.single (d.setVertices (d.vertices.map not)) 1 := by
    simp [ArrowRel.formalSum]
  rw [e, map_smul, smul_smul, mul_comm]
  rfl

/-- In degree zero wenjugation carries no sign: the two strands without arrows are their own
wenjugate. -/
theorem Aswo_op_wenjugate_zero :
    ((Aswo K).op (Sum.inr (Sum.inr (), strandsKind)) (inputO K (bareStrands K)) 0).1 =
      ArrowSpace.of K true (twoStrands [] [] 0) := by
  have h := Aswo_op_wenjugate_of K strandsKind (bareStrands K) 0 1 (twoStrands [] [] 0)
    (by decide) (by rw [one_smul]; exact bareStrands_zero K)
  rw [h]
  change ((-1 : K) ^ 0 * 1) • _ = _
  rw [pow_zero, one_mul, one_smul]
  rfl

/-! ### Arrow diagrams on the capped strand -/

/-- **Lemma 4.5 of the source: the arrow diagrams on the capped strand are the polynomials in
the wheels `w_k`, `k ≥ 2`**, for orientable foams (`o = true`) and for w-tangled foams, whose
skeleta carry wens (`o = false`). There is a linear map from the space of arrow diagrams to the
polynomials in variables `X 0, X 1, …` over the rationals that is one to one on the space of
arrow diagrams of every degree `m` on the skeleton of the cap, maps this space onto the
polynomials in `X 1, X 2, …` that are homogeneous of degree `m` when `X i` has degree `i + 1`,
and sends the wheel with two spokes on the capped strand, written out by STU as a signed sum
of four diagrams with two arrows, to the variable `X 1`: the variable `X i` stands for the
wheel with `i + 1` spokes, and there is no variable for a wheel with one spoke. -/
theorem exists_cap_polynomial (o : Bool) :
    ∃ Φ : ArrowSpace.Raw ℚ o →ₗ[ℚ] MvPolynomial ℕ ℚ,
      (∀ m, Set.InjOn Φ (ArrowSpace.part ℚ o (genKind o (Sum.inr (Sum.inr ()))) m)) ∧
      (∀ m, (ArrowSpace.part ℚ o (genKind o (Sum.inr (Sum.inr ()))) m).map Φ =
        (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
          MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m) ∧
      Φ (ArrowSpace.of ℚ o
            (cappedStrand [Mark.under 0, Mark.over 1, Mark.under 1, Mark.over 0] 2) -
          ArrowSpace.of ℚ o
            (cappedStrand [Mark.over 1, Mark.under 0, Mark.under 1, Mark.over 0] 2) -
          ArrowSpace.of ℚ o
            (cappedStrand [Mark.under 0, Mark.over 1, Mark.over 0, Mark.under 1] 2) +
          ArrowSpace.of ℚ o
            (cappedStrand [Mark.over 1, Mark.under 0, Mark.over 0, Mark.under 1] 2)) =
        MvPolynomial.X 1 := by
  have key : ∃ Φ : ArrowSpace.Raw ℚ o →ₗ[ℚ] MvPolynomial ℕ ℚ,
      (∀ m, Set.InjOn Φ (ArrowSpace.part ℚ o (genKind o (Sum.inr (Sum.inr ()))) m)) ∧
      (∀ m, (ArrowSpace.part ℚ o (genKind o (Sum.inr (Sum.inr ()))) m).map Φ =
        (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
          MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m) ∧
      ∀ k : ℕ, Φ (∑ s : Finset (Fin (k + 2)), ((-1) ^ s.card : ℚ) • ArrowSpace.of ℚ o
        (ArrowSpace.cappedWord ((WKnot.wheelWord (k + 2) s).map (Sum.map Fin.val Fin.val)))) =
          MvPolynomial.X (k + 1) := by
    cases o
    · obtain ⟨Φ, -, h⟩ := ArrowSpace.exists_cappedWeight_wen
      exact ⟨Φ, h⟩
    · obtain ⟨Φ, -, h⟩ := ArrowSpace.exists_cappedWeight
      exact ⟨Φ, h⟩
  obtain ⟨Φ, h1, h2, h3⟩ := key
  refine ⟨Φ, h1, h2, ?_⟩
  have h := h3 0
  have hu : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [hu] at h
  rw [← h]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have e0 : ArrowSpace.cappedWord ((WKnot.wheelWord (0 + 2) ∅).map (Sum.map Fin.val Fin.val)) =
      cappedStrand [Mark.under 0, Mark.over 1, Mark.under 1, Mark.over 0] 2 := by decide
  have e1 : ArrowSpace.cappedWord ((WKnot.wheelWord (0 + 2) {0}).map (Sum.map Fin.val Fin.val)) =
      cappedStrand [Mark.over 1, Mark.under 0, Mark.under 1, Mark.over 0] 2 := by decide
  have e2 : ArrowSpace.cappedWord ((WKnot.wheelWord (0 + 2) {1}).map (Sum.map Fin.val Fin.val)) =
      cappedStrand [Mark.under 0, Mark.over 1, Mark.over 0, Mark.under 1] 2 := by decide
  have e3 : ArrowSpace.cappedWord
      ((WKnot.wheelWord (0 + 2) {0, 1}).map (Sum.map Fin.val Fin.val)) =
      cappedStrand [Mark.over 1, Mark.under 0, Mark.over 0, Mark.under 1] 2 := by decide
  rw [e0, e1, e2, e3]
  congr 1
  simp
  abel

/-- **The arrow diagrams on the capped strand are the arrow diagrams on one strand, placed on
it**, over the rationals, for orientable foams and for w-tangled foams. There is a linear map
from the algebra of arrow diagrams on one strand to the space of arrow diagrams that sends the
class of a combination of diagrams on one strand to the class of the combination placed on the
capped strand, and it maps the part of degree `m` of the algebra onto the space of arrow
diagrams of degree `m` on the skeleton of the cap. Unlike the placing on the vertex it is not
injective: it kills every multiple of the single arrow put at the top of the strand, whose
head is then next to the cap (CP), and the single arrow on one strand is not zero. -/
theorem exists_place_cap_onto (o : Bool) :
    ∃ φ : ArrowAlgebra ℚ 1 →ₗ[ℚ] ArrowSpace.Raw ℚ o,
      (∀ x : MonoidAlgebra ℚ (StrandDiagram 1), φ (ArrowAlgebra.mk ℚ 1 x) =
        ArrowSpace.mk ℚ o (Finsupp.mapDomain
          (StrandDiagram.place cap ![End.tangle 0]) x.coeff)) ∧
        (∀ m, (ArrowAlgebra.degreePart ℚ 1 m).map φ =
          ArrowSpace.part ℚ o (genKind o (Sum.inr (Sum.inr ()))) m) ∧
        (∀ x : ArrowAlgebra ℚ 1, φ (x * ArrowAlgebra.of ℚ (StrandDiagram.arrow 0 0)) = 0) ∧
        ¬Function.Injective φ := by
  have he : (fun _ : Fin 1 => End.tangle 0) = ![End.tangle 0] := by decide
  have hne : ArrowAlgebra.of ℚ (StrandDiagram.arrow (0 : Fin 1) 0) ≠ 0 := fun h0 => by
    have h1 := congrArg (fun x => WKnot.ArrowSpace.weightSystem (ArrowAlgebra.toKnot x)) h0
    simp only [ArrowAlgebra.toKnot_of_arrow, WKnot.ArrowSpace.weightSystem_arrowClass,
      map_zero] at h1
    exact MvPolynomial.X_ne_zero 0 h1
  refine ⟨ArrowSpace.capPlace ℚ o, fun x => ?_, fun m => ?_,
    ArrowSpace.capPlace_mul_arrow ℚ o, fun hinj => hne (hinj ?_)⟩
  · rw [← he]
    rfl
  · cases o
    · exact (ArrowSpace.part_cap_eq_map_capPlace_wen m).symm
    · exact (ArrowSpace.part_cap_eq_map_capPlace m).symm
  · rw [map_zero, ← one_mul (ArrowAlgebra.of ℚ (StrandDiagram.arrow (0 : Fin 1) 0))]
    exact ArrowSpace.capPlace_mul_arrow ℚ o 1

/-- On the capped strand there is no arrow diagram of degree one but zero, over the
rationals, for orientable foams and for w-tangled foams: the wheel with one spoke vanishes
(RI), and an arrow head next to the cap is zero (CP). -/
theorem part_cap_one (o : Bool) :
    ArrowSpace.part ℚ o (genKind o (Sum.inr (Sum.inr ()))) 1 = ⊥ := by
  cases o
  · exact ArrowSpace.part_cap_one_wen
  · exact ArrowSpace.part_cap_one

/-- The short arrow on the capped strand is zero over the rationals, for orientable foams and
for w-tangled foams, whatever the order of its two ends: it is an arrow diagram of degree one
on the skeleton of the cap. -/
theorem of_capArrow_eq_zero (o : Bool) :
    ArrowSpace.of ℚ o
      (Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.cap 0)] [] [()]) =
        0 := by
  have h := of_capArrow_mem ℚ o
  rw [part_cap_one] at h
  exact (Submodule.mem_bot ℚ).1 h

/-- The space of arrow diagrams of degree two on the capped strand has dimension one, over
the rationals, for orientable foams and for w-tangled foams: it is spanned by the wheel with
two spokes. -/
theorem finrank_part_cap_two (o : Bool) :
    Module.finrank ℚ (ArrowSpace.part ℚ o (genKind o (Sum.inr (Sum.inr ()))) 2) = 1 := by
  cases o
  · exact ArrowSpace.finrank_part_cap_two_wen
  · exact ArrowSpace.finrank_part_cap_two


/-! ### Elements that the relations kill, and elements whose sign they flip -/

/-- The wiring diagram that caps the strand of the head of a single arrow. -/
def wireHeadCap : WiringDiagram [[false, false, true, true], [false]] [false, false, true] :=
  WiringDiagram.ofList [4, 3, 5, 1, 0, 2, 7, 6] 0 (by decide)

/-- The skeleton of a capped strand beside a further strand, as the output of `wireHeadCap`. -/
def headCapKind : ∀ o : Bool, (foamSig o).Kind
  | false => skeletonSig.cod (Sum.inl (⟨_, _, wireHeadCap⟩,
      [genKind false (Sum.inl true), genKind false (Sum.inr (Sum.inr ()))]))
  | true => oSkeletonSig.cod (Sum.inl (⟨_, _, wireHeadCap⟩,
      [genKind true (Sum.inl true), genKind true (Sum.inr (Sum.inr ()))]))

/-- The arrow from a strand to a capped strand, its head next to the cap, is an arrow diagram
of degree `1` on its skeleton: it is the single arrow wired to the cap. -/
theorem of_headCap_mem (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.of K o (capAndStrand [Mark.under 0] [Mark.over 0] 1) ∈
      ArrowSpace.part K o (headCapKind o) 1 := by
  have he : ArrowSpace.of K o (Diagram.rewire wireHeadCap
      (Diagram.juxt (crossing ()) (Diagram.juxt cap Diagram.empty))) =
      ArrowSpace.of K o (capAndStrand [Mark.under 0] [Mark.over 0] 1) := by
    have h : Finsupp.single (Diagram.rewire wireHeadCap
        (Diagram.juxt (crossing ()) (Diagram.juxt cap Diagram.empty))) (1 : K) -
        Finsupp.single (capAndStrand [Mark.under 0] [Mark.over 0] 1) 1 ∈ ArrowRel K o :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨_, _, by decide, by decide, Or.inl (by decide), rfl⟩)))))
    have h0 := mk_eq_zero_of_mem K o _ h
    rwa [map_sub, mk_single, mk_single, sub_eq_zero] at h0
  rw [← he]
  cases o
  · have h0 := ArrowSpace.gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen
      (fun D l => skeletonSig.cod (Sum.inl (D, l))) (fun i s => skeletonSig.cod (Sum.inr (i, s)))
      Sum.inl (Sum.inl (Sum.inl true))
    have h1 := ArrowSpace.gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen
      (fun D l => skeletonSig.cod (Sum.inl (D, l))) (fun i s => skeletonSig.cod (Sum.inr (i, s)))
      Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))
    exact Submodule.mem_map_of_mem (wire_two_mem_combOn K _ _ _ _ _ wireHeadCap _ _ 1 0
      (crossing ()) cap h0 h1 _ rfl (by decide) (by decide) (by decide))
  · have h0 := ArrowSpace.gen_mem_combOn K (fun g => (wTFo.gen g).1)
      (fun g => foamGen (Sum.inl g)) (fun D l => oSkeletonSig.cod (Sum.inl (D, l)))
      (fun i s => oSkeletonSig.cod (Sum.inr (i, s))) id (Sum.inl true)
    have h1 := ArrowSpace.gen_mem_combOn K (fun g => (wTFo.gen g).1)
      (fun g => foamGen (Sum.inl g)) (fun D l => oSkeletonSig.cod (Sum.inl (D, l)))
      (fun i s => oSkeletonSig.cod (Sum.inr (i, s))) id (Sum.inr (Sum.inr ()))
    exact Submodule.mem_map_of_mem (wire_two_mem_combOn K _ _ _ _ _ wireHeadCap _ _ 1 0
      (crossing ()) cap h0 h1 _ rfl (by decide) (by decide) (by decide))

/-- CP: an arrow head next to a cap is zero. -/
theorem of_headCap_eq_zero :
    ArrowSpace.of K o (capAndStrand [Mark.under 0] [Mark.over 0] 1) = 0 :=
  mk_eq_zero_of_mem K o _ (tail_cap_not_mem_span K o true).2.2

/-- CP in `Asw`: the element given by the arrow with its head next to a cap is zero. -/
theorem Asw_headCap_eq_zero :
    @Eq ((Asw K).Obj (headCapKind false))
      (single K false 1 (capAndStrand [Mark.under 0] [Mark.over 0] 1) (of_headCap_mem K false))
      (0 : ∀ m, ArrowSpace K false (headCapKind false) m) := by
  funext m
  apply Subtype.ext
  by_cases hm : m = 1
  · subst hm
    exact (single_same K false 1 _ (of_headCap_mem K false)).trans (of_headCap_eq_zero K false)
  · exact single_ne K false 1 _ (of_headCap_mem K false) hm

/-- CP in `Aswo`: the element given by the arrow with its head next to a cap is zero. -/
theorem Aswo_headCap_eq_zero :
    @Eq ((Aswo K).Obj (headCapKind true))
      (single K true 1 (capAndStrand [Mark.under 0] [Mark.over 0] 1) (of_headCap_mem K true))
      (0 : ∀ m, ArrowSpace K true (headCapKind true) m) := by
  funext m
  apply Subtype.ext
  by_cases hm : m = 1
  · subst hm
    exact (single_same K true 1 _ (of_headCap_mem K true)).trans (of_headCap_eq_zero K true)
  · exact single_ne K true 1 _ (of_headCap_mem K true) hm

/-- The short arrow with the wen between its tail and its head is an arrow diagram of degree
`1` on the skeleton of the wen. -/
theorem of_wenBetween_mem :
    ArrowSpace.of K false (strandWith [Mark.over 0, Mark.wen, Mark.under 0] 1) ∈
      ArrowSpace.part K false (wTF.gen (Sum.inr ())).1 1 := by
  have h := Submodule.neg_mem _ (of_wenArrow_mem K)
  rwa [show Diagram.mk 2 [] 0
      [(End.tangle 0, [Mark.wen, Mark.over 0, Mark.under 0], End.tangle 1)] [] [()] =
      strandWith [Mark.wen, Mark.over 0, Mark.under 0] 1 from rfl, of_fr_tail, neg_neg] at h

/-- The short arrow before the wen is an arrow diagram of degree `1` on the skeleton of the
wen. -/
theorem of_wenAfter_mem :
    ArrowSpace.of K false (strandWith [Mark.over 0, Mark.under 0, Mark.wen] 1) ∈
      ArrowSpace.part K false (wTF.gen (Sum.inr ())).1 1 :=
  of_fr_head K ▸ of_wenBetween_mem K

open ArrowFlow in
/-- A short arrow beside a wen is not zero when `2` is not zero. -/
theorem of_wenArrow_ne_zero (h2 : (2 : K) ≠ 0) :
    ArrowSpace.of K false (strandWith [Mark.wen, Mark.over 0, Mark.under 0] 1) ≠ 0 := by
  classical
  let θ : End → K × K := fun e => if e = End.tangle 0 then (1, 1) else (-1, 1)
  let d := strandWith [Mark.wen, Mark.over 0, Mark.under 0] 1
  obtain ⟨φ, hφ⟩ := exists_weight h2 false θ (cls K d)
  have ne : End.tangle 1 ≠ End.tangle 0 := by decide
  have hf : SFlow θ d.vertices d.strands := by
    intro s hs
    have hs' : s = (End.tangle 0, [Mark.wen, Mark.over 0, Mark.under 0], End.tangle 1) := by
      simpa [d, strandWith] using hs
    subst hs'
    simp [θ, chi, ne]
  have hV : V θ d = -1 := by
    unfold V
    rw [if_pos ⟨by decide, rfl, rfl, fun v hv => absurd hv (Nat.not_lt_zero _), hf⟩]
    simp [θ, d, SWt, strandWith, Diagram.strands, Diagram.vertices, Diagram.mk]
  intro h
  have h1 := congrArg φ h
  rw [hφ, if_pos rfl, hV, map_zero] at h1
  exact neg_ne_zero.2 one_ne_zero h1

/-- FR on elements of `Asw`: moving the tail of the short arrow across the wen negates the
element, moving the head does not change it, and, where `2` is not zero, the element is not
zero. -/
theorem Asw_fr (h2 : (2 : K) ≠ 0) :
    @Eq (ArrowSpace K false (wTF.gen (Sum.inr ())).1 1)
        ⟨_, of_wenArrow_mem K⟩ (-⟨_, of_wenBetween_mem K⟩) ∧
      @Eq (ArrowSpace K false (wTF.gen (Sum.inr ())).1 1)
        ⟨_, of_wenBetween_mem K⟩ ⟨_, of_wenAfter_mem K⟩ ∧
      (⟨_, of_wenArrow_mem K⟩ : ArrowSpace K false (wTF.gen (Sum.inr ())).1 1) ≠ 0 :=
  ⟨Subtype.ext (of_fr_tail K), Subtype.ext (of_fr_head K),
    fun h => of_wenArrow_ne_zero K h2 (congrArg Subtype.val h)⟩

/-- Three strands, from the tangle ends `0`, `2` and `4` to `1`, `3` and `5`, in a diagram with
two arrows. -/
def threeStrands (w₀ w₁ w₂ : List Mark) : Diagram Unit :=
  Diagram.mk 6 [] 0 [(End.tangle 0, w₀, End.tangle 1), (End.tangle 2, w₁, End.tangle 3),
    (End.tangle 4, w₂, End.tangle 5)] [] [(), ()]

/-- TC between diagrams that no renumbering exchanges: two tails on a strand whose heads are
on two further strands may be exchanged. -/
theorem of_tc_three :
    ArrowSpace.of K o (threeStrands [Mark.over 0, Mark.over 1] [Mark.under 0] [Mark.under 1]) =
      ArrowSpace.of K o
        (threeStrands [Mark.over 1, Mark.over 0] [Mark.under 0] [Mark.under 1]) := by
  have t : ArrowRel.tcTerms
      (threeStrands [Mark.over 0, Mark.over 1] [Mark.under 0] [Mark.under 1]) 0 1 =
      [(1, threeStrands [Mark.over 0, Mark.over 1] [Mark.under 0] [Mark.under 1]),
        (-1, threeStrands [Mark.over 1, Mark.over 0] [Mark.under 0] [Mark.under 1])] := by
    decide
  have h : ArrowRel.formalSum K (ArrowRel.tcTerms
      (threeStrands [Mark.over 0, Mark.over 1] [Mark.under 0] [Mark.under 1]) 0 1) ∈
      ArrowRel K o :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, 0, 1, by decide, by decide, by decide,
      by decide, Or.inl rfl⟩)))))
  rw [t] at h
  have h0 := mk_eq_zero_of_mem K o _ h
  simp only [ArrowRel.formalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_neg, Int.cast_one, Finsupp.single_neg, add_zero, map_add, map_neg, mk_single] at h0
  rwa [add_neg_eq_zero] at h0

/-- 4T on three strands: the commutator of a head with a tail on the second strand is minus
its commutator with the head of that arrow on the third. -/
theorem of_fourT_three :
    ArrowSpace.of K o (threeStrands [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1]) -
        ArrowSpace.of K o
          (threeStrands [Mark.over 0] [Mark.over 1, Mark.under 0] [Mark.under 1]) +
      (ArrowSpace.of K o (threeStrands [Mark.over 0] [Mark.over 1] [Mark.under 0, Mark.under 1]) -
        ArrowSpace.of K o
          (threeStrands [Mark.over 0] [Mark.over 1] [Mark.under 1, Mark.under 0])) = 0 := by
  have t : ArrowRel.fourTTerms
      (threeStrands [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1]) 0 1 =
      [(1, threeStrands [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1]),
        (-1, threeStrands [Mark.over 0] [Mark.over 1, Mark.under 0] [Mark.under 1]),
        (1, threeStrands [Mark.over 0] [Mark.over 1] [Mark.under 0, Mark.under 1]),
        (-1, threeStrands [Mark.over 0] [Mark.over 1] [Mark.under 1, Mark.under 0])] := by
    decide
  have h : ArrowRel.formalSum K (ArrowRel.fourTTerms
      (threeStrands [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1]) 0 1) ∈
      ArrowRel K o :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, 0, 1, by decide, by decide, by decide,
      by decide, Or.inr rfl⟩)))))
  rw [t] at h
  have h0 := mk_eq_zero_of_mem K o _ h
  simp only [ArrowRel.formalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_neg, Int.cast_one, Finsupp.single_neg, add_zero, map_add, map_neg, mk_single] at h0
  rw [← h0]
  abel

/-- VI on the vertex at which two edges merge, without a cap: an arrow tail on the stem is
the sum of the same tail on the inner and on the outer edge. -/
theorem of_vi_merge :
    ArrowSpace.of K o
        (VertexArrows.diagram true true false false [Mark.over 0] [Mark.under 0] [] 1) =
      ArrowSpace.of K o
          (VertexArrows.diagram true true false false [] [Mark.under 0, Mark.over 0] [] 1) +
        ArrowSpace.of K o
          (VertexArrows.diagram true true false false [] [Mark.under 0] [Mark.over 0] 1) := by
  have h1 := (VertexArrows.vi_stem (K := K) o true true false false 1 (Mark.over 0)
    [] [Mark.under 0] [] (by decide) (by decide)).2.2
  simp only [Bool.false_eq_true, if_false, if_true, Int.cast_one, Int.cast_neg, one_smul,
    neg_smul] at h1
  rw [neg_add_eq_zero] at h1
  exact h1


end ArrowFoamSanity

end WFoamB
