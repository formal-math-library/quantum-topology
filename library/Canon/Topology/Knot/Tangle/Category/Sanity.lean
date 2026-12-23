import Canon.Topology.Knot.Tangle.Category
import Canon.Lemmas.ComplementaryLemmas.OrientedTuraevMoves
import Canon.Lemmas.ComplementaryLemmas.TuraevMoves
import Canon.Lemmas.BraidGroup.Markov
import Canon.Lemmas.Analysis.PartialDeriv
import Canon.Lemmas.Analysis.WindingIntegralFamily
import Canon.Lemmas.Knot.TangleCrossing
import Canon.Lemmas.TangleSkeleton.BowedTriple
import Canon.Lemmas.TangleSkeleton.CircleLink
import Canon.Lemmas.TangleSkeleton.Circles
import Canon.Lemmas.TangleSkeleton.CompositionLaws
import Canon.Lemmas.TangleSkeleton.Connected
import Canon.Lemmas.TangleSkeleton.CupCap
import Canon.Lemmas.TangleSkeleton.DippedStrands
import Canon.Lemmas.TangleSkeleton.EndVelocity
import Canon.Lemmas.TangleSkeleton.Ends
import Canon.Lemmas.TangleSkeleton.Figure
import Canon.Lemmas.TangleSkeleton.LiftedStrand
import Canon.Lemmas.TangleSkeleton.Loops
import Canon.Lemmas.TangleSkeleton.PictureMeet
import Canon.Lemmas.TangleSkeleton.SamePicture
import Canon.Lemmas.TangleSkeleton.SlantedStrand
import Canon.Lemmas.TangleSkeleton.StackCircles
import Canon.Lemmas.TangleSkeleton.Straighten
import Canon.Lemmas.TangleSkeleton.Strands
import Canon.Lemmas.TangleSkeleton.VerticalEquivalence
import Canon.Lemmas.TangleSkeleton.TiltedCircle
import Canon.Lemmas.TangleSkeleton.TriplePoint
import Canon.Lemmas.Topology.Knot.Tangle.GeneratorArcs
import Canon.Models.TangleUnknot
import Canon.Topology.Knot.Tangle.Category.Widening.ExampleCrossingDiagram
import Canon.Lemmas.TangleSkeleton.StackExistence
import Canon.Models.TangleUnknot.Simple
import Canon.Published2.SlicedTangle.Sanity

/-!
# Tests for adding a strand to a braid and for Markov moves

For `BraidGroup.addStrand`: its values on generators and on a word, injectivity, the last
generator outside its image, the exponent sum and the permutation of the image, and the agreement
with the inclusion `Braid.BraidGroup.inclSucc` of the braid groups of Artin's presentation.

For `BraidGroup.MarkovMove`: conjugations, stabilisations and destabilisations as examples; the
reverse of a move; the moves between braids with equally many strands and the moves that add a
strand; braids that no single move relates; sequences of moves, with an invariant that separates
the trivial braids on one and on two strands; and the agreement with `Braid.MarkovMove`.

# Tests for the category of oriented tangles

For `TangleSkeleton.bottomSign` and `TangleSkeleton.topSign`: the signs `(1, -1)` and
`(1, -1, -1, 1)` of the tangle of Figure 12; the signs of an arc that returns to the bottom
face and of an arc that returns to the top face; the sign of an end point read from the arc of
a tangle that starts or ends there; the equality of the sums of the top and of the bottom signs;
in every tangle the sign of an end point times the vertical velocity of the arc there is not
negative, and it is positive when the tangle is vertical near its end points.

For `OrientedTangleObj`: the objects `{1, -1}` and `{1, -1, -1, 1}`; no object of odd length,
none from a tangle with an odd number of top end points; the objects are the sequences of signs
of even length; no tangle joins a word of even length to one of odd length.

For `Tangle.VerticalNearEnds`: the tangle of Figure 12; the tangles of its family whose first
strand bows, in the plane of the picture, out of it, or only away from its end points; the
vertical segments near the end points; the cap and the cup.

For `Tangle.VerticalEquivalent`: a tangle that is vertical near its end points is equivalent
to itself; the tangles of Figure 12 in boxes of all heights and with arches of all depths are
equivalent; no equivalence starts or ends at a tangle that leaves a face obliquely; the circles
of equivalent tangles form isotopic links, so that two linked circles and two unlinked circles
in the same box, without end points, are not equivalent; an upper end point lies to the left of
a lower one in both of two equivalent tangles or in neither.

For `OrientedTangleHom`: the tangle of Figure 12 as a morphism from `{1, -1}` to
`{1, -1, -1, 1}`, whatever the height of its box and the depth of its arch; every morphism is
the class of a tangle with the signs of its source at the bottom and the signs of its target at
the top; the signs of the source and of the target of a morphism have the same sum, so that
there is no morphism from `{1, 1}` to `{1, -1, -1, 1}`; the unknot and the empty tangle are
different morphisms from the empty sequence to itself; the tangles of one morphism are all
connected or all disconnected, so that one round circle and two unlinked round circles, two
non-empty tangles with the same end points, are different morphisms; the round circle of a
horizontal plane and the ellipse of a vertical plane are the same morphism, the unknot, by an
isotopy that is not a rescaling of the box; the cup and the cap, one arc each, as morphisms from
the empty sequence to `{1, -1}` and back; the total linking of the circles is an invariant of
the morphisms from the empty sequence to itself, `-8π` for two linked circles and `0` for two
unlinked ones, which are therefore different morphisms on one skeleton; the number of circles
is another invariant; one round circle and two linked circles are two different morphisms
neither of which is a composite of the other with a third.

For `OrientedTangleHom.id`: the identity of `s` is the class of the vertical strands with the
signs `s`, of any height; the identity of `{1, -1}` has the arcs `t ↦ (1, 0, t)` and
`t ↦ (2, 0, 1 - t)`; the unknot is not the identity of the empty sequence; a tangle without
circles and without arcs represents it.

For `OrientedTangleHom.IsComp`: the identity of the empty sequence is the composite of itself
with itself, and the only one; the unknot is not; the identity of every sequence is the
composite of itself with itself, the vertical strands of height `1` stacked on themselves being
the vertical strands of height `2`; the morphism of Figure 12 is the composite of the identity
of `{1, -1}` with itself, the tangle of Figure 12 being stacked on two vertical strands; the
composite of the cup with the cap, neither of them an identity, is the round circle, that is,
the unknot: their arcs close up to a circle; every tangle of a composite of the cup with the cap
is connected, so that neither the empty tangle nor two unlinked circles are such a composite;
the total linking of a composite of two morphisms of the empty sequence is the sum of their
total linkings, so that two linked circles are not a composite of two round circles; such a
composite has the circles of both; every two composable morphisms have exactly one composite,
composition is associative, and the vertical strands are its identities.

# Tests for the plane diagram of a tangle

For `Tangle.velocity`: its values on the strands of the crossing, on vertical strands that run
up or down, at every point of the circle of the bead on a wire, and on strands with a vertical
tangent or with a tangent in the direction of the viewer; it vanishes nowhere; the oriented
image of a tangle consists of its points with the unit vectors in the direction of the velocity;
its components along the cup and the cap, and its values on the strands of a triple point among
`m` strands.

For `Tangle.projection`: its values on the crossing, whose strands pass over one point, on the
bead on a wire and on three strands that pass over one point; the double points of two strands
whose pictures touch; it is injective on vertical strands; it loses the coordinate `y` only,
and does not see a rescaling in that direction.

For `Tangle.IsGeneric`: the crossing, vertical strands, the bead on a wire and two strands with
disjoint pictures as examples; a cusp, a tangency, a triple point and a circle seen from a
point of its plane as projections that are not generic; every tangle in the plane of the
picture is generic, as the cup, the cap and the tangle of Figure 12; two strands of which one
dips across the other are generic exactly when their pictures do not touch; three strands of
which the middle one is bowed past the crossing of the other two are generic exactly when the
three pictures do not pass through one point, the two diagrams of a triple point; the same for
three such strands at any place among `m` strands, the others vertical.

For `Tangle.planeDiagram`: the diagram of the crossing marks the middle of the first strand and
no point of the second; the crossing and its mirror image have one picture and different marked
points; no point is marked exactly when the projection is injective, as for vertical strands;
over a double point of a generic projection exactly one point is marked, the one with the
smaller coordinate `y`; a tangle in the plane of the picture has no marked point, as the cup
and the cap, whose pictures are given; the two diagrams of a triple point mark three points
each, which are listed, and are different plane diagrams.

# Tests for simple tangles

For `Tangle.RescaledIsotopic`: a smooth family with fixed end points, and a rescaling of the box;
equivalent tangles have one class in `TangleClass`; whether an upper end point lies over a lower
one is an invariant.

For `TangleClass.IsSimple`: the model cap and the half-ellipse cap; a strand between two end points
is the simple tangle `id` exactly when they lie over each other; the cup that runs from right to
left is simple for this direction only, and without orientation for both; the empty word; every
word has a simple class; the oriented case gives back `Tangle.IsSimple`.

# Tests for Turaev moves

For `TuraevMove`: two products of simple tangles are joined by a chain of moves exactly when their
sliced diagrams are isotopic in the sense of `Published2.SlicedTangle.IsIsotopic`; rows of vertical
strands above and below a crossing, two crossings at one height and at two heights, and a pair of
opposite crossings below a crossing as examples; a crossing and the opposite crossing, the trefoil
and a circle as products that no chain of moves joins.

For `OrientedTuraevMove`: two products of oriented simple tangles are joined by a chain of moves
exactly when their layered diagrams are isotopic in the sense of
`Published2.LayeredTangle.IsIsotopic`; forgetting the directions of a chain of moves leaves a chain
of moves of `TuraevMove`; rows of vertical strands above and below a crossing, a pair of opposite
crossings below a crossing, and the two letters of a crossing as examples; a crossing is not joined
to the opposite crossing.
-/

namespace BraidGroup

open SigmaWord

/-! ### Adding a strand -/

/-- Value: the inclusion sends each generator to the generator with the same index. -/
theorem addStrand_sigma_eq (n : ℕ) (i : Fin n) :
    addStrand n (sigma (n := n + 1) i) = sigma (n := n + 2) i.castSucc :=
  addStrand_sigma n i

/-- Value: the generator of the braid group on two strands goes to the first generator of the
braid group on three strands, and not to the second one: the new strand is the last. -/
theorem addStrand_one_sigma :
    addStrand 1 (sigma (n := 2) 0) = (sigma 0 : BraidGroup 3) ∧
      addStrand 1 (sigma (n := 2) 0) ≠ (sigma 1 : BraidGroup 3) := by
  have h : addStrand 1 (sigma (n := 2) 0) = (sigma 0 : BraidGroup 3) := addStrand_sigma 1 0
  exact ⟨h, h ▸ sigma_zero_ne_sigma_one⟩

/-- Value: a word of the braid group on three strands is read as the same word on four
strands. -/
theorem addStrand_two_word :
    addStrand 2 (sigma (n := 3) 0 * (sigma (n := 3) 1)⁻¹) =
      (sigma 0 * (sigma 1)⁻¹ : BraidGroup 4) := by
  rw [map_mul, map_inv]
  exact congrArg₂ (fun a b : BraidGroup 4 => a * b⁻¹) (addStrand_sigma 2 0) (addStrand_sigma 2 1)

/-- Adding a strand is injective: it makes the braid group on `n + 1` strands a subgroup of the
braid group on `n + 2` strands. -/
theorem addStrand_injective' (n : ℕ) : Function.Injective (addStrand n) :=
  addStrand_injective n

/-- Adding a strand is not surjective: the last generator of the braid group on `n + 2` strands
is not the image of a braid on `n + 1` strands. -/
theorem sigma_last_notMem_range_addStrand' (n : ℕ) :
    sigma (n := n + 2) (Fin.last n) ∉ Set.range (addStrand n) :=
  sigma_last_notMem_range_addStrand n

/-- Adding a strand does not change the exponent sum. -/
theorem exponentSum_addStrand_eq (n : ℕ) (b : BraidGroup (n + 1)) :
    exponentSum (n + 2) (addStrand n b) = exponentSum (n + 1) b :=
  exponentSum_addStrand n b

/-- The permutation of the image of a braid moves the old points as the permutation of the braid
does, and fixes the new point, which is the last: the added strand runs straight. -/
theorem toPerm_addStrand (n : ℕ) (b : BraidGroup (n + 1)) :
    (∀ k : Fin (n + 1), toPerm (n + 2) (addStrand n b) k.castSucc =
        (toPerm (n + 1) b k).castSucc) ∧
      toPerm (n + 2) (addStrand n b) (Fin.last (n + 1)) = Fin.last (n + 1) :=
  ⟨toPerm_addStrand_castSucc n b, toPerm_addStrand_last n b⟩

/-- The isomorphism between the two braid groups of the library that matches the generators
takes adding a strand to the inclusion `Braid.BraidGroup.inclSucc`: the two definitions agree. -/
theorem artinEquiv_addStrand_eq (n : ℕ) (b : BraidGroup (n + 1)) :
    artinEquiv (n + 2) (addStrand n b) =
      Braid.BraidGroup.inclSucc (n + 1) (artinEquiv (n + 1) b) :=
  artinEquiv_addStrand n b

/-! ### Markov moves -/

/-- Example: exchanging the two factors of a product is a Markov move. -/
theorem markovMove_mul_comm {n : ℕ} (α β : BraidGroup n) : MarkovMove ⟨n, α * β⟩ ⟨n, β * α⟩ :=
  MarkovMove.mul_comm α β

/-- Example, the source's exercise: on three strands the braids `σ₁² σ₂³ σ₁⁴ σ₂` and
`σ₁² σ₂ σ₁⁴ σ₂³` of the source (generators numbered from `0` here) are related by one Markov
move, a conjugation by the first generator. -/
theorem markovMove_exercise :
    MarkovMove ⟨3, sigma 0 ^ 2 * sigma 1 ^ 3 * sigma 0 ^ 4 * sigma 1⟩
      ⟨3, sigma 0 ^ 2 * sigma 1 * sigma 0 ^ 4 * sigma 1 ^ 3⟩ :=
  (markovMove_same_iff _ _).2 ⟨(sigma 0)⁻¹,
    sq_mul_mul_pow_four_mul_cube_eq_conj _ _ (sigma_braid_of_succ (n := 3) 0 1 rfl)⟩

/-- Example: every braid `b` on `n + 1` strands stabilises to `b σ_{n+1}` and to `b σ_{n+1}⁻¹`
on `n + 2` strands, and each of these destabilises back to `b`. -/
theorem markovMove_stab_destab {n : ℕ} (b : BraidGroup (n + 1)) :
    MarkovMove ⟨n + 1, b⟩ ⟨n + 2, addStrand n b * sigma (n := n + 2) (Fin.last n)⟩ ∧
      MarkovMove ⟨n + 1, b⟩ ⟨n + 2, addStrand n b * (sigma (n := n + 2) (Fin.last n))⁻¹⟩ ∧
      MarkovMove ⟨n + 2, addStrand n b * sigma (n := n + 2) (Fin.last n)⟩ ⟨n + 1, b⟩ ∧
      MarkovMove ⟨n + 2, addStrand n b * (sigma (n := n + 2) (Fin.last n))⁻¹⟩ ⟨n + 1, b⟩ :=
  ⟨MarkovMove.stab_pos b, MarkovMove.stab_neg b, (MarkovMove.stab_pos b).symm,
    (MarkovMove.stab_neg b).symm⟩

/-- Example: the trivial braid on one strand stabilises to the generator of the braid group on
two strands, and to its inverse. -/
theorem markovMove_one_stab :
    MarkovMove ⟨1, 1⟩ ⟨2, sigma 0⟩ ∧ MarkovMove ⟨1, 1⟩ ⟨2, (sigma 0)⁻¹⟩ := by
  have h1 := MarkovMove.stab_pos (n := 0) 1
  have h2 := MarkovMove.stab_neg (n := 0) 1
  rw [map_one, one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- Example: the generator of the braid group on two strands stabilises to `σ₀ σ₁` on three
strands: the new crossing is between the two last strands. -/
theorem markovMove_two_stab : MarkovMove ⟨2, sigma 0⟩ ⟨3, sigma 0 * sigma 1⟩ := by
  have h := MarkovMove.stab_pos (n := 1) (sigma 0)
  rwa [show addStrand 1 (sigma (n := 2) 0) = (sigma 0 : BraidGroup 3) from addStrand_sigma 1 0]
    at h

/-- Example: the braid `σ₀ σ₁` on three strands destabilises to the generator on two strands. -/
theorem markovMove_three_destab : MarkovMove ⟨3, sigma 0 * sigma 1⟩ ⟨2, sigma 0⟩ :=
  markovMove_two_stab.symm

/-- The reverse of a Markov move is a Markov move. -/
theorem markovMove_symm {x y : Σ n, BraidGroup n} (h : MarkovMove x y) : MarkovMove y x :=
  h.symm

/-- A Markov move keeps the number of strands, or raises it by one, or lowers it by one. -/
theorem markovMove_fst {x y : Σ n, BraidGroup n} (h : MarkovMove x y) :
    y.1 = x.1 ∨ y.1 = x.1 + 1 ∨ y.1 + 1 = x.1 :=
  h.fst

/-- Between two braids with the same number of strands the Markov moves are the conjugations. -/
theorem markovMove_same_iff_conj {n : ℕ} (β β' : BraidGroup n) :
    MarkovMove ⟨n, β⟩ ⟨n, β'⟩ ↔ ∃ a : BraidGroup n, β' = a * β * a⁻¹ :=
  markovMove_same_iff β β'

/-- The Markov moves from a braid `b` on `n + 1` strands to a braid on `n + 2` strands are the
two stabilisations: `b σ_{n+1}` and `b σ_{n+1}⁻¹`, with `b` read on `n + 2` strands. -/
theorem markovMove_succ_iff_stab {n : ℕ} (b : BraidGroup (n + 1)) (c : BraidGroup (n + 2)) :
    MarkovMove ⟨n + 1, b⟩ ⟨n + 2, c⟩ ↔
      c = addStrand n b * sigma (n := n + 2) (Fin.last n) ∨
        c = addStrand n b * (sigma (n := n + 2) (Fin.last n))⁻¹ :=
  markovMove_succ_iff b c

/-- Non-example: adding a straight strand without a crossing is not a Markov move. -/
theorem not_markovMove_add_strand : ¬ MarkovMove ⟨2, 1⟩ ⟨3, 1⟩ := by
  intro h
  have h1 := h.exponentSum_add_fst_emod_two
  simp at h1

/-- Non-example: adding a strand together with a crossing of the two first strands is not a
Markov move. -/
theorem not_markovMove_wrong_crossing : ¬ MarkovMove ⟨2, sigma 0⟩ ⟨3, sigma 0 * sigma 0⟩ := by
  intro h
  have hadd : addStrand 1 (sigma (n := 2) 0) = (sigma 0 : BraidGroup 3) := addStrand_sigma 1 0
  rcases (markovMove_succ_iff (n := 1) (sigma 0) (sigma 0 * sigma 0)).1 h with h | h
  · rw [hadd] at h
    exact sigma_zero_ne_sigma_one (mul_left_cancel h)
  · rw [hadd] at h
    have h2 := congrArg (fun x => Multiplicative.toAdd (exponentSum 3 x)) (mul_left_cancel h)
    simp [exponentSum_sigma] at h2

/-- Non-example: the generator of the braid group on two strands and its inverse are not related
by one Markov move: they are not conjugate, since their exponent sums differ. -/
theorem not_markovMove_mirror : ¬ MarkovMove ⟨2, sigma 0⟩ ⟨2, (sigma 0)⁻¹⟩ := by
  intro h
  obtain ⟨a, ha⟩ := (markovMove_same_iff (n := 2) (sigma 0) (sigma 0)⁻¹).1 h
  have h2 := congrArg (fun x => Multiplicative.toAdd (exponentSum 2 x)) ha
  simp [exponentSum_sigma] at h2

/-- Non-example: one Markov move does not add two strands. -/
theorem not_markovMove_two_steps : ¬ MarkovMove ⟨1, 1⟩ ⟨3, sigma 0 * sigma 1⟩ := by
  intro h
  have h1 := h.fst
  simp at h1

/-- The generator of the braid group on two strands and its inverse are related by two Markov
moves, through the trivial braid on one strand. -/
theorem eqvGen_markovMove_mirror :
    Relation.EqvGen MarkovMove ⟨2, sigma 0⟩ ⟨2, (sigma 0)⁻¹⟩ :=
  Relation.EqvGen.trans _ ⟨1, 1⟩ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ markovMove_one_stab.1))
    (Relation.EqvGen.rel _ _ markovMove_one_stab.2)

/-- The braids `σ₀³` on two strands and `(σ₀ σ₁)²` on three strands, which both close to the
trefoil, are related by Markov moves: a stabilisation, then a conjugation. -/
theorem eqvGen_markovMove_trefoil :
    Relation.EqvGen MarkovMove ⟨2, sigma 0 ^ 3⟩ ⟨3, (sigma 0 * sigma 1) ^ 2⟩ := by
  have hadd : addStrand 1 (sigma (n := 2) 0 ^ 3) = (sigma 0 : BraidGroup 3) ^ 3 := by
    rw [map_pow]
    exact congrArg (· ^ 3) (addStrand_sigma 1 0)
  have h1 := MarkovMove.stab_pos (n := 1) (sigma 0 ^ 3)
  rw [hadd] at h1
  have hbraid : (sigma 0 : BraidGroup 3) * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1 :=
    (sigma_braid_of_succ (n := 3) 0 1 rfl)
  have h2 :
      MarkovMove ⟨3, (sigma 0 : BraidGroup 3) ^ 3 * sigma 1⟩ ⟨3, (sigma 0 * sigma 1) ^ 2⟩ := by
    refine (markovMove_same_iff _ _).2 ⟨(sigma 0)⁻¹, ?_⟩
    have e : (sigma 0 * sigma 1 : BraidGroup 3) ^ 2 =
        sigma 0 * (sigma 1 * sigma 0 * sigma 1) := by
      rw [pow_two]; simp only [mul_assoc]
    rw [e, ← hbraid, inv_inv, pow_succ, pow_two]
    simp only [mul_assoc, inv_mul_cancel_left]
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1) (Relation.EqvGen.rel _ _ h2)

/-- No sequence of Markov moves relates the trivial braid on one strand to the trivial braid on
two strands: the parity of the exponent sum plus the number of strands does not change along
Markov moves. -/
theorem not_eqvGen_markovMove_one_two : ¬ Relation.EqvGen MarkovMove ⟨1, 1⟩ ⟨2, 1⟩ := by
  intro h
  have h1 := exponentSum_add_fst_emod_two_of_eqvGen_markovMove h
  simp at h1

/-- The isomorphisms between the two braid groups of the library that match the generators take
Markov moves to the Markov moves `Braid.MarkovMove` of the braid groups of Artin's presentation,
and back: the two definitions agree. -/
theorem markovMove_iff_artin_markovMove {x y : Σ n, BraidGroup n} :
    MarkovMove x y ↔
      Braid.MarkovMove ⟨x.1, artinEquiv x.1 x.2⟩ ⟨y.1, artinEquiv y.1 y.2⟩ :=
  markovMove_iff_artin

end BraidGroup

/-! ### The signs of the end points of a tangle -/

namespace TangleSkeleton

/-- Value (Figure 12): read from left to right, the bottom end points of the tangle of Figure 12
carry the signs `(1, -1)`. -/
theorem bottomSign_figure12Tangle : List.ofFn figure12Tangle.1.bottomSign = [1, -1] := by
  decide

/-- Value (Figure 12): read from left to right, the top end points of the tangle of Figure 12
carry the signs `(1, -1, -1, 1)`. -/
theorem topSign_figure12Tangle : List.ofFn figure12Tangle.1.topSign = [1, -1, -1, 1] := by
  decide

/-- Value: an arc that leaves the bottom face at its first point and returns to it at its second
point carries the signs `(1, -1)`: it points upwards where it starts and downwards where it
ends. -/
theorem bottomSign_bottomArc : List.ofFn TangleSkeleton.bottomArc.bottomSign = [1, -1] := by
  decide

/-- A bottom end point has the sign `+1` exactly when an arc of the tangle starts there: the
tangle leaves the bottom face at this point, pointing upwards. -/
theorem bottomSign_eq_one_iff {X : TangleSkeleton} (T : Tangle X) (k : Fin X.bottom) :
    X.bottomSign k = 1 ↔ ∃ j, T.arc j 0 = !₂[T.bottomX k, 0, 0] := by
  have h1 : X.bottomSign k = 1 ↔ (X.ends.symm (.inr k)).2 = false := by
    unfold bottomSign
    cases (X.ends.symm (.inr k)).2 <;> decide
  rw [h1]
  constructor
  · intro h
    refine ⟨(X.ends.symm (.inr k)).1, (T.arc_end_eq_bottom_iff _ false k).2 ?_⟩
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
  · rintro ⟨j, hj⟩
    rw [← (T.arc_end_eq_bottom_iff j false k).1 hj, Equiv.symm_apply_apply]

/-- A bottom end point has the sign `-1` exactly when an arc of the tangle ends there: the
tangle arrives at the bottom face at this point, pointing downwards. -/
theorem bottomSign_eq_neg_one_iff {X : TangleSkeleton} (T : Tangle X) (k : Fin X.bottom) :
    X.bottomSign k = -1 ↔ ∃ j, T.arc j 1 = !₂[T.bottomX k, 0, 0] := by
  have h1 : X.bottomSign k = -1 ↔ (X.ends.symm (.inr k)).2 = true := by
    unfold bottomSign
    cases (X.ends.symm (.inr k)).2 <;> decide
  rw [h1]
  constructor
  · intro h
    refine ⟨(X.ends.symm (.inr k)).1, (T.arc_end_eq_bottom_iff _ true k).2 ?_⟩
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
  · rintro ⟨j, hj⟩
    rw [← (T.arc_end_eq_bottom_iff j true k).1 hj, Equiv.symm_apply_apply]

/-- A top end point has the sign `+1` exactly when an arc of the tangle ends there: the tangle
arrives at the top face at this point, pointing upwards. -/
theorem topSign_eq_one_iff {X : TangleSkeleton} (T : Tangle X) (k : Fin X.top) :
    X.topSign k = 1 ↔ ∃ j, T.arc j 1 = !₂[T.topX k, 0, T.height] := by
  have h1 : X.topSign k = 1 ↔ (X.ends.symm (.inl k)).2 = true := by
    unfold topSign
    cases (X.ends.symm (.inl k)).2 <;> decide
  rw [h1]
  constructor
  · intro h
    refine ⟨(X.ends.symm (.inl k)).1, (T.arc_end_eq_top_iff _ true k).2 ?_⟩
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
  · rintro ⟨j, hj⟩
    rw [← (T.arc_end_eq_top_iff j true k).1 hj, Equiv.symm_apply_apply]

/-- A top end point has the sign `-1` exactly when an arc of the tangle starts there: the tangle
leaves the top face at this point, pointing downwards. -/
theorem topSign_eq_neg_one_iff {X : TangleSkeleton} (T : Tangle X) (k : Fin X.top) :
    X.topSign k = -1 ↔ ∃ j, T.arc j 0 = !₂[T.topX k, 0, T.height] := by
  have h1 : X.topSign k = -1 ↔ (X.ends.symm (.inl k)).2 = false := by
    unfold topSign
    cases (X.ends.symm (.inl k)).2 <;> decide
  rw [h1]
  constructor
  · intro h
    refine ⟨(X.ends.symm (.inl k)).1, (T.arc_end_eq_top_iff _ false k).2 ?_⟩
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
  · rintro ⟨j, hj⟩
    rw [← (T.arc_end_eq_top_iff j false k).1 hj, Equiv.symm_apply_apply]

/-- The signs of the top end points and the signs of the bottom end points of a tangle have the
same sum: an arc from the bottom to the top adds `1` to both sums, an arc from the top to the
bottom adds `-1` to both, and the two ends of an arc that returns to the face from which it
started carry opposite signs. -/
theorem sum_topSign_eq_sum_bottomSign (X : TangleSkeleton) :
    ∑ k, ((X.topSign k : ℤˣ) : ℤ) = ∑ k, ((X.bottomSign k : ℤˣ) : ℤ) := by
  have key : ∀ e : Fin X.top ⊕ Fin X.bottom,
      Sum.elim (fun k => ((X.topSign k : ℤˣ) : ℤ)) (fun k => -((X.bottomSign k : ℤˣ) : ℤ)) e =
        if (X.ends.symm e).2 then 1 else -1 := by
    rintro (k | k)
    · simp only [Sum.elim_inl, topSign]
      split_ifs <;> simp
    · simp only [Sum.elim_inr, bottomSign]
      split_ifs <;> simp
  have h1 : ∑ e : Fin X.top ⊕ Fin X.bottom,
      Sum.elim (fun k => ((X.topSign k : ℤˣ) : ℤ)) (fun k => -((X.bottomSign k : ℤˣ) : ℤ)) e =
        0 := by
    rw [Fintype.sum_congr _ _ key, ← Equiv.sum_comp X.ends]
    simp [Fintype.sum_prod_type]
  rw [Fintype.sum_sum_type] at h1
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib] at h1
  linarith

/-- Value: the `k`-th of the vertical strands with the signs `s` carries the sign `s k` at its
bottom end point: it points upwards for `s k = 1` and downwards for `s k = -1`. -/
theorem bottomSign_signedStrands (s : List ℤˣ) :
    List.ofFn (TangleSkeleton.signedStrands s).bottomSign = s := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine (congrArg List.ofFn (funext fun k => ?_)).trans (List.ofFn_get s)
  change (if (!decide (s.get k = 1)) = true then -1 else 1) = s.get k
  rcases Int.units_eq_one_or (s.get k) with hk | hk <;> rw [hk] <;> simp [hne]

/-- Value: the `k`-th of the vertical strands with the signs `s` carries the sign `s k` at its
top end point. -/
theorem topSign_signedStrands (s : List ℤˣ) :
    List.ofFn (TangleSkeleton.signedStrands s).topSign = s := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine (congrArg List.ofFn (funext fun k => ?_)).trans (List.ofFn_get s)
  change (if decide (s.get k = 1) = true then 1 else -1) = s.get k
  rcases Int.units_eq_one_or (s.get k) with hk | hk <;> rw [hk] <;> simp [hne]

end TangleSkeleton

/-! ### The objects of the category of oriented tangles -/

namespace OrientedTangleObj

/-- Example (Figure 12, bottom): the sequence `{1, -1}` is an object. -/
theorem exists_signs_eq_pair : ∃ o : OrientedTangleObj, o.signs = [1, -1] :=
  ⟨⟨[1, -1], by decide⟩, rfl⟩

/-- Example (Figure 12, top): the sequence `{1, -1, -1, 1}` is an object. -/
theorem exists_signs_eq_quadruple : ∃ o : OrientedTangleObj, o.signs = [1, -1, -1, 1] :=
  ⟨⟨[1, -1, -1, 1], by decide⟩, rfl⟩

/-- Non-example: the sequence `{1}`, of odd length, is no object. -/
theorem not_exists_signs_eq_singleton : ¬ ∃ o : OrientedTangleObj, o.signs = [1] := by
  rintro ⟨o, ho⟩
  have h := o.even_length
  rw [ho] at h
  exact absurd h (by decide)

/-- Non-example: the top signs of a tangle with an odd number of top end points are the
sequence of no object. -/
theorem not_exists_signs_eq_topSign {X : TangleSkeleton} (h : Odd X.top) :
    ¬ ∃ o : OrientedTangleObj, o.signs = List.ofFn X.topSign := by
  rintro ⟨o, ho⟩
  have he := o.even_length
  rw [ho, List.length_ofFn] at he
  exact Nat.not_even_iff_odd.2 h he

/-- The objects are the sequences of signs with `2 n` entries: a sequence of signs is the
sequence of an object exactly when its length is twice a natural number. -/
theorem exists_signs_eq_iff (l : List ℤˣ) :
    (∃ o : OrientedTangleObj, o.signs = l) ↔ ∃ n, l.length = 2 * n := by
  constructor
  · rintro ⟨o, rfl⟩
    obtain ⟨n, hn⟩ := o.even_length
    exact ⟨n, by omega⟩
  · rintro ⟨n, hn⟩
    exact ⟨⟨l, ⟨n, by omega⟩⟩, rfl⟩

/-- No tangle joins a word of even length to one of odd length: the numbers of end points on the two
faces have the same parity. -/
theorem even_bottom_iff_even_top (X : TangleSkeleton) : Even X.bottom ↔ Even X.top := by
  have h := Fintype.card_congr X.ends
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_sum] at h
  exact (Nat.even_add.1 ⟨X.arcs, by omega⟩).symm

/-- An object is its sequence of signs: two objects with the same sequence are equal. -/
theorem signs_injective : Function.Injective OrientedTangleObj.signs := by
  rintro ⟨s, hs⟩ ⟨t, ht⟩ rfl
  rfl

/-- The entries of the sequence of an object are the signs `1` and `-1`. -/
theorem eq_one_or_eq_neg_one_of_mem (o : OrientedTangleObj) {e : ℤˣ} (_ : e ∈ o.signs) :
    e = 1 ∨ e = -1 :=
  Int.units_eq_one_or e

end OrientedTangleObj

/-! ### Tangles that are vertical near their end points -/

namespace Tangle

open Set
open scoped ContDiff

/-- Example (Figure 12): the tangle of Figure 12 is vertical near its end points. -/
theorem verticalNearEnds_figure12Tangle : figure12Tangle.2.VerticalNearEnds :=
  (figure12_vertical_iff one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 ⟨rfl, rfl, rfl⟩

/-- The tangles of the family of Figure 12 are vertical near their end points exactly when the
first strand is straight: when it does not bow, neither in the plane of the picture nor out of
it. -/
theorem verticalNearEnds_figure12_iff {h c β γ δ : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hch : c < 2 * h) (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1) (hδ : |δ| ≤ 1) :
    (figure12 h c β γ δ hh hc hch hβ hγ hδ).VerticalNearEnds ↔ β = 0 ∧ γ = 0 ∧ δ = 0 :=
  figure12_vertical_iff hh hc hch hβ hγ hδ

/-- Non-example: the tangle of Figure 12 with its first strand bowed in the plane of the
picture, `s ↦ (1 + s (1 - s), 0, s)`, leaves the bottom face obliquely. -/
theorem not_verticalNearEnds_figure12_slanted :
    ¬ (figure12 1 1 1 0 0 one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).VerticalNearEnds := fun h =>
  one_ne_zero ((figure12_vertical_iff _ _ _ _ _ _).1 h).1

/-- Non-example: the tangle of Figure 12 with its first strand bowed out of the plane of the
picture, `s ↦ (1, s (1 - s), s)`, leaves the bottom face obliquely, though its projection to
the plane of the picture is a vertical line. -/
theorem not_verticalNearEnds_figure12_tilted :
    ¬ (figure12 1 1 0 1 0 one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).VerticalNearEnds := fun h =>
  one_ne_zero ((figure12_vertical_iff _ _ _ _ _ _).1 h).2.1

/-- Non-example: the arcs of the tangle of Figure 12 with the first strand
`s ↦ (1 + (s (1 - s))², 0, s)` are perpendicular to the top and bottom faces at their end
points, but the first strand is no vertical segment near its end points. -/
theorem not_verticalNearEnds_figure12_of_perpendicular :
    (∀ j, ∀ s ∈ ({0, 1} : Set ℝ),
      deriv ((figure12 1 1 0 0 1 one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).arc j) s 0 = 0 ∧
      deriv ((figure12 1 1 0 0 1 one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).arc j) s 1 = 0) ∧
    ¬ (figure12 1 1 0 0 1 one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).VerticalNearEnds := by
  refine ⟨fun j s hs => ?_, fun h => one_ne_zero ((figure12_vertical_iff _ _ _ _ _ _).1 h).2.2⟩
  have hs' : s ∈ Icc (0 : ℝ) (1 / 4) ∪ Icc (3 / 4) 1 := by
    rcases hs with rfl | rfl
    · exact Or.inl ⟨le_rfl, by norm_num⟩
    · exact Or.inr ⟨by norm_num, le_rfl⟩
  obtain ⟨h0, h1⟩ := figure12_deriv_near_ends one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) j hs' (h := 1) (c := 1) (β := 0) (γ := 0) (δ := 1)
  rw [h0, h1]
  rcases hs with rfl | rfl <;> split_ifs <;> norm_num

/-- Every tangle whose arcs are perpendicular to the top and bottom faces at their end points
is joined to a tangle that is vertical near its end points by a smooth family of tangles with
the same box and the same end points, whose arcs are perpendicular to the faces at their end
points: the pieces of the arcs at their ends are pulled onto the verticals through the end
points. -/
theorem exists_verticalNearEnds_of_perpendicular {X : TangleSkeleton} (T : Tangle X)
    (hT : ∀ j, ∀ s ∈ ({0, 1} : Set ℝ), deriv (T.arc j) s 0 = 0 ∧ deriv (T.arc j) s 1 = 0) :
    ∃ H : ℝ → Tangle X, H 0 = T ∧ (H 1).VerticalNearEnds ∧
      (∀ u, (H u).width = T.width ∧ (H u).height = T.height ∧ (H u).topX = T.topX ∧
        (H u).bottomX = T.bottomX ∧ ∀ j, ∀ s ∈ ({0, 1} : Set ℝ),
          deriv ((H u).arc j) s 0 = 0 ∧ deriv ((H u).arc j) s 1 = 0) ∧
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circ i (Circle.exp p.2)) ∧
      ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2 := by
  obtain ⟨H, h0, h1, hu, hc, ha⟩ := T.exists_straightening hT
  exact ⟨H, h0, h1, fun u => ⟨(hu u).1, (hu u).2.1, (hu u).2.2.1, (hu u).2.2.2.1,
    (hu u).2.2.2.2.2⟩, hc, ha⟩

/-- A tangle whose arcs are perpendicular to the top and bottom faces at their end points is
isotopic with fixed end points to a tangle that is vertical near its end points. -/
theorem exists_verticalNearEnds_fixedEndIsotopic {X : TangleSkeleton} (T : Tangle X)
    (hT : ∀ j, ∀ s ∈ ({0, 1} : Set ℝ), deriv (T.arc j) s 0 = 0 ∧ deriv (T.arc j) s 1 = 0) :
    ∃ T' : Tangle X, T'.VerticalNearEnds ∧ T.FixedEndIsotopic T' := by
  obtain ⟨H, h0, h1, hu, hc, ha⟩ := T.exists_straightening hT
  exact ⟨H 1, h1, H, h0, rfl, fun u => ⟨(hu u).1, (hu u).2.1, (hu u).2.2.1, (hu u).2.2.2.1⟩,
    hc, ha⟩

/-- Example: the tangle of Figure 12 with the first strand `s ↦ (1 + (s (1 - s))², 0, s)`,
which meets the faces perpendicularly without being vertical near its end points, is isotopic
with fixed end points to a tangle that is vertical near its end points. -/
theorem exists_verticalNearEnds_figure12_of_perpendicular :
    ∃ T' : Tangle TangleSkeleton.figure12, T'.VerticalNearEnds ∧
      (figure12 1 1 0 0 1 one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).FixedEndIsotopic T' :=
  exists_verticalNearEnds_fixedEndIsotopic _ not_verticalNearEnds_figure12_of_perpendicular.1

/-- Example: the tangle of vertical strands is vertical near its end points, whatever its
height. -/
theorem verticalNearEnds_signedStrands (s : List ℤˣ) (h : ℝ) (hh : 0 < h) :
    (Tangle.signedStrands s h hh).VerticalNearEnds := by
  refine ⟨1, one_pos, fun k u _ => ?_⟩
  change deriv (fun t : ℝ => (!₂[(k.val : ℝ) + 1, 0,
      if s.get k = 1 then h * t else h * (1 - t)] : EuclideanSpace ℝ (Fin 3))) u 0 = 0 ∧
    deriv (fun t : ℝ => (!₂[(k.val : ℝ) + 1, 0,
      if s.get k = 1 then h * t else h * (1 - t)] : EuclideanSpace ℝ (Fin 3))) u 1 = 0
  obtain ⟨e, he⟩ : ∃ e, HasDerivAt (fun t : ℝ => if s.get k = 1 then h * t else h * (1 - t))
      e u := by
    split_ifs
    · exact ⟨_, (hasDerivAt_id' u).const_mul h⟩
    · exact ⟨_, ((hasDerivAt_id' u).const_sub 1).const_mul h⟩
  rw [(EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const u ((k.val : ℝ) + 1))
    (hasDerivAt_const u (0 : ℝ)) he).deriv]
  exact ⟨rfl, rfl⟩

/-- Near its end points, a tangle that is vertical near them consists of vertical segments in
the plane `y = 0`: on a first and on a last piece of each arc the coordinate `x` is constant
and the coordinate `y` vanishes. -/
theorem VerticalNearEnds.exists_forall_arc_eq {X : TangleSkeleton} {T : Tangle X}
    (h : T.VerticalNearEnds) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, (∀ s ∈ Icc 0 ε, T.arc j s 0 = T.arc j 0 0 ∧ T.arc j s 1 = 0) ∧
      ∀ s ∈ Icc (1 - ε) 1, T.arc j s 0 = T.arc j 1 0 ∧ T.arc j s 1 = 0 := by
  obtain ⟨ε, hε, hv⟩ := h
  refine ⟨ε, hε, fun j => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · have h0 := T.arc_apply_of_deriv_eq_zero j 0 (fun s hs => (hv j s (Or.inl hs)).1) hs
    have h1 := T.arc_apply_of_deriv_eq_zero j 1 (fun s hs => (hv j s (Or.inl hs)).2) hs
    exact ⟨h0, h1.trans (T.arc_end_apply_one j false)⟩
  · have hr : (1 : ℝ) ∈ Icc (1 - ε) 1 := ⟨by linarith, le_rfl⟩
    have h0 := T.arc_apply_of_deriv_eq_zero j 0 (fun s hs => (hv j s (Or.inr hs)).1) hs
    have h0' := T.arc_apply_of_deriv_eq_zero j 0 (fun s hs => (hv j s (Or.inr hs)).1) hr
    have h1 := T.arc_apply_of_deriv_eq_zero j 1 (fun s hs => (hv j s (Or.inr hs)).2) hs
    have h1' := T.arc_apply_of_deriv_eq_zero j 1 (fun s hs => (hv j s (Or.inr hs)).2) hr
    exact ⟨h0.trans h0'.symm, h1.trans (h1'.symm.trans (T.arc_end_apply_one j true))⟩

end Tangle

/-! ### Equivalence of tangles that are vertical near their end points -/

namespace Tangle

open Set
open scoped ContDiff

/-- A tangle that is vertical near its end points is equivalent to itself. -/
theorem VerticalNearEnds.verticalEquivalent_self {X : TangleSkeleton} {T : Tangle X}
    (h : T.VerticalNearEnds) : T.VerticalEquivalent T :=
  ⟨id, id, contDiff_id, fun x => by simp, contDiff_id, fun x => by simp, T,
    fun p => (vec_apply_eq _).symm, fun _ => T, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, h⟩,
    fun i => (T.circ_contDiff i).comp contDiff_snd, fun j => (T.arc_contDiff j).comp contDiff_snd⟩

/-- Example (Figure 12): the tangle of Figure 12 is equivalent to itself. -/
theorem verticalEquivalent_figure12Tangle :
    figure12Tangle.2.VerticalEquivalent figure12Tangle.2 :=
  verticalNearEnds_figure12Tangle.verticalEquivalent_self

/-- A tangle to which another tangle is equivalent is vertical near its end points. -/
theorem VerticalEquivalent.verticalNearEnds_right {X : TangleSkeleton} {T T' : Tangle X}
    (h : T.VerticalEquivalent T') : T'.VerticalNearEnds := by
  obtain ⟨f, g, -, -, -, -, S, -, H, -, h1, hH, -⟩ := h
  exact h1 ▸ (hH 1).2.2.2.2

/-- A tangle that is equivalent to another tangle is vertical near its end points: the
rescaled copy of the tangle, at which the isotopy starts, is vertical near its end points, and
so is the tangle itself. -/
theorem VerticalEquivalent.verticalNearEnds_left {X : TangleSkeleton} {T T' : Tangle X}
    (h : T.VerticalEquivalent T') : T.VerticalNearEnds := by
  obtain ⟨f, g, -, hf, -, -, S, hS, H, h0, -, hH, -⟩ := h
  have hinj : Function.Injective f := (strictMono_of_deriv_pos hf).injective
  obtain ⟨ε, hε, hv⟩ : S.VerticalNearEnds := h0 ▸ (hH 0).2.2.2.2
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have hmε : min ε 1 ≤ ε := min_le_left _ _
  -- the coordinates `x` and `y` of the arcs of `T` and of `S` along the arcs
  have hx : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, S.arc j s 0 = f (T.arc j s 0) := fun j s hs => by
    have e := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (hS (.inr (j, ⟨s, hs⟩)))
    exact e
  have hy : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, S.arc j s 1 = T.arc j s 1 := fun j s hs => by
    have e := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) (hS (.inr (j, ⟨s, hs⟩)))
    exact e
  refine ⟨min ε 1, hm, fun j s hs => ?_⟩
  rcases hs with hs | hs
  · have h01 : ∀ t ∈ Icc 0 (min ε 1), t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hm1⟩
    have hSc : ∀ i : Fin 3, (i = 0 ∨ i = 1) → ∀ t ∈ Icc 0 (min ε 1),
        S.arc j t i = S.arc j 0 i := by
      rintro i (rfl | rfl) t ht
      · exact S.arc_apply_of_deriv_eq_zero j 0 (fun u hu => (hv j u (Or.inl hu)).1)
          ⟨ht.1, ht.2.trans hmε⟩
      · exact S.arc_apply_of_deriv_eq_zero j 1 (fun u hu => (hv j u (Or.inl hu)).2)
          ⟨ht.1, ht.2.trans hmε⟩
    have h0' : (0 : ℝ) ∈ Icc 0 (min ε 1) := ⟨le_rfl, hm.le⟩
    refine ⟨T.deriv_arc_apply_eq_zero j 0 hm (fun t ht => hinj ?_) hs,
      T.deriv_arc_apply_eq_zero j 1 hm (fun t ht => ?_) hs⟩
    · rw [← hx j t (h01 t ht), ← hx j 0 (h01 0 h0')]
      exact hSc 0 (Or.inl rfl) t ht
    · rw [← hy j t (h01 t ht), ← hy j 0 (h01 0 h0')]
      exact hSc 1 (Or.inr rfl) t ht
  · have hlt : 1 - min ε 1 < 1 := by linarith
    have h01 : ∀ t ∈ Icc (1 - min ε 1) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.1], ht.2⟩
    have hsub : ∀ t ∈ Icc (1 - min ε 1) 1, t ∈ Icc (1 - ε) 1 := fun t ht =>
      ⟨by linarith [ht.1], ht.2⟩
    have ha : 1 - min ε 1 ∈ Icc (1 - min ε 1) 1 := ⟨le_rfl, hlt.le⟩
    have hSc : ∀ i : Fin 3, (i = 0 ∨ i = 1) → ∀ t ∈ Icc (1 - min ε 1) 1,
        S.arc j t i = S.arc j (1 - min ε 1) i := by
      rintro i (rfl | rfl) t ht
      · exact (S.arc_apply_of_deriv_eq_zero j 0 (fun u hu => (hv j u (Or.inr hu)).1)
          (hsub t ht)).trans (S.arc_apply_of_deriv_eq_zero j 0
            (fun u hu => (hv j u (Or.inr hu)).1) (hsub _ ha)).symm
      · exact (S.arc_apply_of_deriv_eq_zero j 1 (fun u hu => (hv j u (Or.inr hu)).2)
          (hsub t ht)).trans (S.arc_apply_of_deriv_eq_zero j 1
            (fun u hu => (hv j u (Or.inr hu)).2) (hsub _ ha)).symm
    refine ⟨T.deriv_arc_apply_eq_zero j 0 hlt (fun t ht => hinj ?_) hs,
      T.deriv_arc_apply_eq_zero j 1 hlt (fun t ht => ?_) hs⟩
    · rw [← hx j t (h01 t ht), ← hx j _ (h01 _ ha)]
      exact hSc 0 (Or.inl rfl) t ht
    · rw [← hy j t (h01 t ht), ← hy j _ (h01 _ ha)]
      exact hSc 1 (Or.inr rfl) t ht

/-- Example: the tangles of the family of Figure 12 with a straight first strand are all
equivalent, whatever the height `h` of the box and the depth `c / 2` of the arch: a rescaling
of the heights turns the box of height `h` into the box of height `h'`, and the arch is then
moved to its new depth. -/
theorem verticalEquivalent_figure12 {h c h' c' : ℝ} (hh : 0 < h) (hc : 0 < c) (hch : c < 2 * h)
    (hh' : 0 < h') (hc' : 0 < c') (hch' : c' < 2 * h') :
    (figure12 h c 0 0 0 hh hc hch (by norm_num) (by norm_num) (by norm_num)).VerticalEquivalent
      (figure12 h' c' 0 0 0 hh' hc' hch' (by norm_num) (by norm_num) (by norm_num)) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hl : 0 < h' / h := div_pos hh' hh
  have hlh : h' / h * h = h' := div_mul_cancel₀ h' hh.ne'
  have hlc : 0 < h' / h * c := mul_pos hl hc
  have hlch : h' / h * c < 2 * (h' / h * h) := by nlinarith
  have hσ0 : ∀ u, 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg
  have hσ1 : ∀ u, Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one
  have hpos : ∀ u, 0 < h' / h * c + (c' - h' / h * c) * Real.smoothTransition u := by
    intro u
    have hm : 0 < min (h' / h * c) c' := lt_min hlc hc'
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (h' / h * c) c') (sub_nonneg.2 (hσ1 u)),
      mul_le_mul_of_nonneg_left (min_le_right (h' / h * c) c') (hσ0 u)]
  have hlt : ∀ u, h' / h * c + (c' - h' / h * c) * Real.smoothTransition u <
      2 * (h' / h * h) := by
    intro u
    rw [hlh] at hlch ⊢
    have hm : max (h' / h * c) c' < 2 * h' := max_lt hlch hch'
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (h' / h * c) c') (sub_nonneg.2 (hσ1 u)),
      mul_le_mul_of_nonneg_left (le_max_right (h' / h * c) c') (hσ0 u)]
  refine ⟨id, fun z => h' / h * z, contDiff_id, fun x => by simp,
    contDiff_const.mul contDiff_id, fun z => ?_,
    figure12 (h' / h * h) (h' / h * c) 0 0 0 (mul_pos hl hh) hlc hlch h0 h0 h0,
    fun p => figure12_toFun_smul hl hh hc hch h0 h0 h0 p,
    fun u => figure12 (h' / h * h) (h' / h * c + (c' - h' / h * c) * Real.smoothTransition u)
      0 0 0 (mul_pos hl hh) (hpos u) (hlt u) h0 h0 h0, ?_, ?_,
    fun u => ⟨by simp only [figure12_width], by simp only [figure12_height],
      by simp only [figure12_topX], by simp only [figure12_bottomX], ?_⟩,
    fun i => i.elim0, fun j => ?_⟩
  · have hd : HasDerivAt (fun z : ℝ => h' / h * z) (h' / h) z := by
      simpa using (hasDerivAt_id' z).const_mul (h' / h)
    rw [hd.deriv]
    exact hl
  · exact figure12_congr _ _ _ _ _ _ _ _ _ _ _ _ rfl
      (by rw [Real.smoothTransition.zero, mul_zero, add_zero]) rfl rfl rfl
  · exact figure12_congr _ _ _ _ _ _ _ _ _ _ _ _ hlh
      (by rw [Real.smoothTransition.one, mul_one]; ring) rfl rfl rfl
  · exact (figure12_vertical_iff _ _ _ _ _ _).2 ⟨rfl, rfl, rfl⟩
  · exact contDiff_figure12Arc contDiff_const
      (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)))
      contDiff_const contDiff_const contDiff_const contDiff_snd j

/-- Non-example: the tangle of Figure 12 is not equivalent to the tangle with the first strand
bowed in the plane of the picture, which leaves the bottom face obliquely: the tangles of an
equivalence are all vertical near their end points. -/
theorem not_verticalEquivalent_figure12_slanted :
    ¬ (figure12 1 1 0 0 0 one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).VerticalEquivalent
      (figure12 1 1 1 0 0 one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) := fun h =>
  one_ne_zero ((figure12_vertical_iff _ _ _ _ _ _).1 h.verticalNearEnds_right).1

/-- Non-example: the tangle with the first strand bowed in the plane of the picture is not
equivalent to the tangle of Figure 12: an equivalence starts at a tangle that is vertical near
its end points. -/
theorem not_verticalEquivalent_figure12_slanted_left :
    ¬ (figure12 1 1 1 0 0 one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).VerticalEquivalent
      (figure12 1 1 0 0 0 one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) := fun h =>
  one_ne_zero ((figure12_vertical_iff _ _ _ _ _ _).1 h.verticalNearEnds_left).1

/-! ### The equivalence of tangles is an equivalence relation -/

/-- The equivalence of tangles is symmetric: the family of an equivalence, run backwards and
rescaled by the inverse rescaling of the box, joins the second tangle to the first. -/
theorem verticalEquivalent_comm {X : TangleSkeleton} {T T' : Tangle X} :
    T.VerticalEquivalent T' ↔ T'.VerticalEquivalent T :=
  ⟨VerticalEquivalent.symm, VerticalEquivalent.symm⟩

/-- The equivalence of tangles is transitive: the first family, rescaled by the rescaling of
the second equivalence, is followed by the second family. -/
theorem verticalEquivalent_trans {X : TangleSkeleton} {T T' T'' : Tangle X}
    (h : T.VerticalEquivalent T') (h' : T'.VerticalEquivalent T'') :
    T.VerticalEquivalent T'' :=
  h.trans h'

/-- On the tangles that are vertical near their end points, the equivalence of tangles is an
equivalence relation. -/
theorem equivalence_verticalEquivalent (X : TangleSkeleton) :
    Equivalence fun T T' : {T : Tangle X // T.VerticalNearEnds} =>
      T.1.VerticalEquivalent T'.1 :=
  ⟨fun T => T.2.verticalEquivalent_self, fun h => h.symm, fun h h' => h.trans h'⟩

/-! ### Strands between different end points: rescalings and isotopies -/

/-- Example: the strand from the bottom point `a` to the top point `b` is vertical near its end
points. -/
theorem verticalNearEnds_slantedStrand {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 3)
    (hb : b ∈ Ioo (0 : ℝ) 3) : (slantedStrand a b ha hb).VerticalNearEnds :=
  ⟨1 / 8, by norm_num, fun j s hs => deriv_slantedStrand_near_ends ha hb j
    (by rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at hs; exact hs)⟩

/-- An equivalence of tangles moves the end points only by its rescaling, alike at the top and
at the bottom of the box: if the strand from the bottom point `a` to the top point `b` is
equivalent to the strand from `a'` to `b'`, then one increasing map sends `a` to `a'` and `b`
to `b'`. -/
theorem VerticalEquivalent.exists_strictMono_slantedStrand {a b a' b' : ℝ}
    {ha : a ∈ Ioo (0 : ℝ) 3} {hb : b ∈ Ioo (0 : ℝ) 3} {ha' : a' ∈ Ioo (0 : ℝ) 3}
    {hb' : b' ∈ Ioo (0 : ℝ) 3}
    (h : (slantedStrand a b ha hb).VerticalEquivalent (slantedStrand a' b' ha' hb')) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ f a = a' ∧ f b = b' := by
  obtain ⟨f, g, -, hf, -, -, S, hS, H, -, h1, hH, -, -⟩ := h
  have hbot : S.bottomX = fun _ => a' := by
    rw [← (hH 1).2.2.2.1, h1]
    rfl
  have htop : S.topX = fun _ => b' := by
    rw [← (hH 1).2.2.1, h1]
    rfl
  refine ⟨f, strictMono_of_deriv_pos hf, ?_, ?_⟩
  · have e := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (hS (.inr ((0 : Fin 1), 0)))
    have e1 : S.arc (0 : Fin 1) 0 = !₂[S.bottomX (0 : Fin 1), 0, 0] :=
      S.arc_end (0 : Fin 1) false
    have e2 : S.arc (0 : Fin 1) 0 0 = f (slantedX a b 0) := by
      simpa [Tangle.toFun, slantedStrand_arc] using e
    rw [e1, hbot, slantedX_of_le a b (by norm_num)] at e2
    exact e2.symm
  · have e := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (hS (.inr ((0 : Fin 1), 1)))
    have e1 : S.arc (0 : Fin 1) 1 = !₂[S.topX (0 : Fin 1), 0, S.height] :=
      S.arc_end (0 : Fin 1) true
    have e2 : S.arc (0 : Fin 1) 1 0 = f (slantedX a b 1) := by
      simpa [Tangle.toFun, slantedStrand_arc] using e
    rw [e1, htop, slantedX_of_ge a b (by norm_num)] at e2
    exact e2.symm

/-- The strands from a bottom point to a top point of the box, up to equivalence: the strand
from `a` to `b` is equivalent to the strand from `a'` to `b'` exactly when `b` lies on the same
side of `a` as `b'` of `a'`. An affine rescaling of the box carries the one to the other then;
an isotopy keeps the end points where they are. -/
theorem verticalEquivalent_slantedStrand_iff {a b a' b' : ℝ} (ha : a ∈ Ioo (0 : ℝ) 3)
    (hb : b ∈ Ioo (0 : ℝ) 3) (ha' : a' ∈ Ioo (0 : ℝ) 3) (hb' : b' ∈ Ioo (0 : ℝ) 3) :
    (slantedStrand a b ha hb).VerticalEquivalent (slantedStrand a' b' ha' hb') ↔
      (a < b ∧ a' < b') ∨ (a = b ∧ a' = b') ∨ (b < a ∧ b' < a') := by
  constructor
  · intro h
    obtain ⟨f, hf, rfl, rfl⟩ := h.exists_strictMono_slantedStrand
    rcases lt_trichotomy a b with hab | hab | hab
    · exact Or.inl ⟨hab, hf hab⟩
    · exact Or.inr (Or.inl ⟨hab, congrArg f hab⟩)
    · exact Or.inr (Or.inr ⟨hab, hf hab⟩)
  · intro h
    obtain ⟨m, hm, hmb⟩ : ∃ m : ℝ, 0 < m ∧ m * b + (a' - m * a) = b' := by
      rcases h with ⟨hab, hab'⟩ | ⟨rfl, rfl⟩ | ⟨hab, hab'⟩
      · refine ⟨(b' - a') / (b - a), div_pos (sub_pos.2 hab') (sub_pos.2 hab), ?_⟩
        field_simp [(sub_pos.2 hab).ne']
        ring
      · exact ⟨1, one_pos, by ring⟩
      · refine ⟨(a' - b') / (a - b), div_pos (sub_pos.2 hab') (sub_pos.2 hab), ?_⟩
        field_simp [(sub_pos.2 hab).ne']
        ring
    refine ⟨fun x => m * x + (a' - m * a), id, ?_, fun x => ?_, contDiff_id, fun z => by simp,
      slantedStrand a' b' ha' hb', ?_, fun _ => slantedStrand a' b' ha' hb', rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl, verticalNearEnds_slantedStrand ha' hb'⟩,
      fun i => i.elim0, fun j => ((slantedStrand a' b' ha' hb').arc_contDiff j).comp
        contDiff_snd⟩
    · exact (contDiff_const.mul contDiff_id).add contDiff_const
    · rw [(((hasDerivAt_id' x).const_mul m).add_const (a' - m * a)).deriv, mul_one]
      exact hm
    · rintro (⟨i, -⟩ | ⟨j, s⟩)
      · exact i.elim0
      · change !₂[slantedX a' b' s, 0, (s : ℝ)] =
          !₂[m * slantedX a b s + (a' - m * a), 0, (s : ℝ)]
        rw [slantedX_affine, hmb, show m * a + (a' - m * a) = a' by ring]

/-- Non-example: the vertical strand over the point `1` is not equivalent to the strand from the
bottom point `1` to the top point `2`: an isotopy of tangles keeps the end points fixed, and a
rescaling of the box moves the top and the bottom end point alike. -/
theorem not_verticalEquivalent_slantedStrand_straight :
    ¬ (slantedStrand 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).VerticalEquivalent
      (slantedStrand 1 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩) := fun h => by
  obtain ⟨f, -, h1, h2⟩ := h.exists_strictMono_slantedStrand
  linarith

/-- Example: the strand from the bottom point `1` to the top point `2` is equivalent to the
strand from `1` to `5 / 2`: the rescaling `x ↦ (3 x - 1) / 2` of the box carries the one to
the other. -/
theorem verticalEquivalent_slantedStrand_rescale :
    (slantedStrand 1 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).VerticalEquivalent
      (slantedStrand 1 (5 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩) :=
  (verticalEquivalent_slantedStrand_iff _ _ _ _).2 (Or.inl ⟨by norm_num, by norm_num⟩)

end Tangle

/-! ### The tangle of vertical strands -/

namespace Tangle

open Set

/-- Value: the oriented image of the tangle of vertical strands with the signs `s` and the
height `h`: the segments of height `h` above the points `(1, 0, 0)`, `(2, 0, 0)`, …, the `k`-th
of them with the unit vector that points upwards for `s k = 1` and downwards for
`s k = -1`. -/
theorem orientedImage_signedStrands (s : List ℤˣ) (h : ℝ) (hh : 0 < h) :
    (Tangle.signedStrands s h hh).orientedImage =
      ⋃ k : Fin s.length, (fun z => ((!₂[(k.val : ℝ) + 1, 0, z] : EuclideanSpace ℝ (Fin 3)),
        (!₂[0, 0, ((s.get k : ℤ) : ℝ)] : EuclideanSpace ℝ (Fin 3)))) '' Icc 0 h := by
  have h0 : (⋃ i : Fin (TangleSkeleton.signedStrands s).circles,
      range (unitTangent fun t => (Tangle.signedStrands s h hh).circ i (Circle.exp t))) = ∅ :=
    iUnion_eq_empty.2 fun i => i.elim0
  rw [orientedImage, h0, empty_union]
  refine iUnion_congr fun k => ?_
  change unitTangent (fun t : ℝ => (!₂[(k.val : ℝ) + 1, 0,
    if s.get k = 1 then h * t else h * (1 - t)] : EuclideanSpace ℝ (Fin 3))) '' Icc 0 1 = _
  rcases Int.units_eq_one_or (s.get k) with hk | hk
  · have e := image_unitTangent_strand_up ((k.val : ℝ) + 1) 0 hh
    simp only [zero_add] at e
    simp only [hk, if_true, Units.val_one, Int.cast_one]
    exact e
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    have e := image_unitTangent_strand_down ((k.val : ℝ) + 1) 0 hh
    simp only [zero_add] at e
    simp only [hk, hne, if_false, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact e

end Tangle

/-! ### The morphisms of the category of oriented tangles -/

namespace OrientedTangleHom

open Set

/-- Example (Figure 12): the oriented tangle of Figure 12, with the bottom signs `(1, -1)` and
the top signs `(1, -1, -1, 1)`, its end points at `1, 2, …` and vertical near them, is a
morphism from the object `{1, -1}` to the object `{1, -1, -1, 1}`. -/
noncomputable def figure12 :
    OrientedTangleHom ⟨[1, -1], by decide⟩ ⟨[1, -1, -1, 1], by decide⟩ :=
  Quot.mk _ ⟨figure12Tangle, TangleSkeleton.bottomSign_figure12Tangle,
    TangleSkeleton.topSign_figure12Tangle, rfl, rfl, Tangle.verticalNearEnds_figure12Tangle⟩

/-- A morphism from `s` to `t` is the class of a tangle whose bottom sign sequence is `s` and
whose top sign sequence is `t`, with its bottom end points at `(1, 0, 0)`, `(2, 0, 0)`, …, its
top end points above `(1, 0, 0)`, `(2, 0, 0)`, …, and vertical near them. -/
theorem exists_mk_eq {s t : OrientedTangleObj} (f : OrientedTangleHom s t) :
    ∃ p : Σ X : TangleSkeleton, Tangle X,
      (∃ h, (Quot.mk _ ⟨p, h⟩ : OrientedTangleHom s t) = f) ∧
        List.ofFn p.1.bottomSign = s.signs ∧ List.ofFn p.1.topSign = t.signs ∧
          (∀ k, p.2.bottomX k = k.val + 1) ∧ (∀ k, p.2.topX k = k.val + 1) ∧
            p.2.VerticalNearEnds := by
  obtain ⟨⟨p, hp⟩, rfl⟩ := Quot.exists_rep f
  exact ⟨p, ⟨hp, rfl⟩, hp.1, hp.2.1, fun k => congrFun hp.2.2.1 k, fun k => congrFun hp.2.2.2.1 k,
    hp.2.2.2.2⟩

/-- The morphism of the tangle of Figure 12 does not depend on the height of the box nor on the
depth of the arch: the tangles of the family of Figure 12 with a straight first strand all
represent the same morphism from `{1, -1}` to `{1, -1, -1, 1}`. -/
theorem mk_figure12_eq {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (hch : c < 2 * h) :
    Quot.mk _ ⟨⟨_, Tangle.figure12 h c 0 0 0 hh hc hch (by norm_num) (by norm_num)
        (by norm_num)⟩,
      TangleSkeleton.bottomSign_figure12Tangle, TangleSkeleton.topSign_figure12Tangle, rfl, rfl,
      (Tangle.verticalNearEnds_figure12_iff hh hc hch (by norm_num) (by norm_num)
        (by norm_num)).2 ⟨rfl, rfl, rfl⟩⟩ = figure12 :=
  Quot.sound ⟨Tangle.figure12 h c 0 0 0 hh hc hch (by norm_num) (by norm_num) (by norm_num),
    rfl, Tangle.verticalEquivalent_figure12 hh hc hch one_pos one_pos (by norm_num)⟩

/-- The signs of the source and the signs of the target of a morphism have the same sum. -/
theorem sum_signs_eq {s t : OrientedTangleObj} (f : OrientedTangleHom s t) :
    (s.signs.map ((↑) : ℤˣ → ℤ)).sum = (t.signs.map ((↑) : ℤˣ → ℤ)).sum := by
  obtain ⟨⟨p, hb, ht, -⟩, -⟩ := Quot.exists_rep f
  rw [← hb, ← ht, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
  exact (TangleSkeleton.sum_topSign_eq_sum_bottomSign p.1).symm

/-- Example (Figure 12): there is a morphism from `{1, -1}` to `{1, -1, -1, 1}`. -/
theorem nonempty_pair_quadruple :
    Nonempty (OrientedTangleHom ⟨[1, -1], by decide⟩ ⟨[1, -1, -1, 1], by decide⟩) :=
  ⟨figure12⟩

/-- Non-example: there is no morphism from `{1, 1}` to `{1, -1, -1, 1}`: no oriented tangle has
two bottom end points at which it points upwards and the top end points of the tangle of
Figure 12. -/
theorem isEmpty_pair_quadruple :
    IsEmpty (OrientedTangleHom ⟨[1, 1], by decide⟩ ⟨[1, -1, -1, 1], by decide⟩) :=
  ⟨fun f => absurd (sum_signs_eq f) (by decide)⟩

/-- Non-example: the unknot, a morphism from the empty sequence to itself, is not the identity
of the empty sequence, the class of the empty tangle. -/
theorem unknotLink_ne_id :
    TangleUnknotModel.unknotLink ≠ OrientedTangleHom.id ⟨[], Even.zero⟩ := by
  intro h
  obtain ⟨hp, e⟩ : ∃ hp, OrientedTangleHom.id ⟨[], Even.zero⟩ =
      Quot.mk _ ⟨⟨_, Tangle.signedStrands [] 1 one_pos⟩, hp⟩ := ⟨_, rfl⟩
  exact TangleUnknotModel.orientedImage_ne_empty_of_mk_eq_unknotLink (e.symm.trans h.symm)
    ((TangleUnknotModel.orientedImage_eq_empty_iff _).2 ⟨rfl, rfl⟩)

/-- The morphisms from the empty sequence to itself are not all equal: the unknot and the empty
tangle are two of them. -/
theorem exists_ne_nil : ∃ f g : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩, f ≠ g :=
  ⟨_, _, unknotLink_ne_id⟩

/-- Tangles that represent the same morphism are all empty or all non-empty: the relation
between tangles that defines the morphisms compares their oriented images. -/
theorem orientedImage_eq_empty_iff_of_mk_eq {s t : OrientedTangleObj} {p q}
    (h : (Quot.mk _ p : OrientedTangleHom s t) = Quot.mk _ q) :
    p.1.2.orientedImage = ∅ ↔ q.1.2.orientedImage = ∅ := by
  have e : (p.1.2.orientedImage = ∅) = (q.1.2.orientedImage = ∅) :=
    congrArg (Quot.lift (fun r => r.1.2.orientedImage = ∅) (by
      rintro a b ⟨T, hT, -⟩
      rw [← hT]
      exact propext
        ⟨fun h0 => Tangle.orientedImage_eq_empty _ (T.eq_zero_of_orientedImage_eq_empty h0).1
          (T.eq_zero_of_orientedImage_eq_empty h0).2,
        fun h0 => Tangle.orientedImage_eq_empty _ (b.1.2.eq_zero_of_orientedImage_eq_empty h0).1
          (b.1.2.eq_zero_of_orientedImage_eq_empty h0).2⟩) :
      OrientedTangleHom s t → Prop) h
  exact e.to_iff

/-- A tangle without circles and without arcs represents the identity of the empty sequence. -/
theorem mk_eq_id_nil_of_orientedImage_eq_empty {p}
    (h : p.1.2.orientedImage = ∅) :
    Quot.mk _ p = OrientedTangleHom.id ⟨[], Even.zero⟩ := by
  obtain ⟨hp, e⟩ : ∃ hp, OrientedTangleHom.id ⟨[], Even.zero⟩ =
      Quot.mk _ ⟨⟨_, Tangle.signedStrands [] 1 one_pos⟩, hp⟩ := ⟨_, rfl⟩
  rw [e]
  exact Quot.sound ⟨Tangle.signedStrands [] 1 one_pos,
    (Tangle.orientedImage_eq_empty _ rfl rfl).trans h.symm, hp.2.2.2.2.verticalEquivalent_self⟩

/-! ### Composition and identities -/

/-- The identity of `s` is the class of the tangle of vertical strands with the signs `s`,
whatever the height of the strands. -/
theorem mk_signedStrands_eq_id (s : OrientedTangleObj) (h : ℝ) (hh : 0 < h) :
    Quot.mk _ ⟨⟨_, Tangle.signedStrands s.signs h hh⟩,
      TangleSkeleton.bottomSign_signedStrands s.signs, TangleSkeleton.topSign_signedStrands s.signs,
      rfl, rfl, Tangle.verticalNearEnds_signedStrands s.signs h hh⟩ = OrientedTangleHom.id s := by
  obtain ⟨hp, e⟩ : ∃ hp, OrientedTangleHom.id s =
      Quot.mk _ ⟨⟨_, Tangle.signedStrands s.signs 1 one_pos⟩, hp⟩ := ⟨_, rfl⟩
  rw [e]
  refine Quot.sound ⟨Tangle.signedStrands s.signs h hh, rfl, _root_.id, fun z => z / h,
    contDiff_id, fun x => by simp, contDiff_id.div_const h, fun z => ?_,
    Tangle.signedStrands s.signs 1 one_pos, fun p => ?_,
    fun _ => Tangle.signedStrands s.signs 1 one_pos, rfl, rfl,
    fun _ => ⟨rfl, rfl, rfl, rfl, hp.2.2.2.2⟩, fun i => i.elim0,
    fun j => ((Tangle.signedStrands s.signs 1 one_pos).arc_contDiff j).comp contDiff_snd⟩
  · have hd : HasDerivAt (fun z : ℝ => z / h) (1 / h) z := (hasDerivAt_id' z).div_const h
    rw [hd.deriv]
    positivity
  · rcases p with ⟨i, _⟩ | ⟨k, t⟩
    · exact i.elim0
    · change (!₂[(k.val : ℝ) + 1, 0, if s.signs.get k = 1 then 1 * (t : ℝ) else 1 * (1 - t)] :
          EuclideanSpace ℝ (Fin 3)) =
        !₂[(k.val : ℝ) + 1, 0, (if s.signs.get k = 1 then h * (t : ℝ) else h * (1 - t)) / h]
      split_ifs
      · rw [one_mul, mul_div_cancel_left₀ _ hh.ne']
      · rw [one_mul, mul_div_cancel_left₀ _ hh.ne']

/-- Value: the identity of `{1, -1}` is the class of a tangle with the two arcs
`t ↦ (1, 0, t)`, which points upwards, and `t ↦ (2, 0, 1 - t)`, which points downwards. -/
theorem exists_mk_eq_id_pair :
    ∃ (T : Tangle (TangleSkeleton.signedStrands [1, -1])) (hT : _),
      Quot.mk _ ⟨⟨_, T⟩, hT⟩ = OrientedTangleHom.id ⟨[1, -1], by decide⟩ ∧
        (T.arc ⟨0, by decide⟩ = fun t => !₂[1, 0, t]) ∧
          T.arc ⟨1, by decide⟩ = fun t => !₂[2, 0, 1 - t] := by
  refine ⟨Tangle.signedStrands [1, -1] 1 one_pos, _, rfl, funext fun t => ?_, funext fun t => ?_⟩
  · change (!₂[((0 : ℕ) : ℝ) + 1, 0, if (1 : ℤˣ) = 1 then 1 * t else 1 * (1 - t)] :
      EuclideanSpace ℝ (Fin 3)) = !₂[1, 0, t]
    norm_num
  · change (!₂[((1 : ℕ) : ℝ) + 1, 0, if (-1 : ℤˣ) = 1 then 1 * t else 1 * (1 - t)] :
      EuclideanSpace ℝ (Fin 3)) = !₂[2, 0, 1 - t]
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    norm_num [hne]

/-- The composite of the identity of the empty sequence with itself is this identity, and no
other morphism: the empty tangle stacked on the empty tangle is the empty tangle. -/
theorem isComp_id_nil_iff (h : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩) :
    IsComp (OrientedTangleHom.id ⟨[], Even.zero⟩) (OrientedTangleHom.id ⟨[], Even.zero⟩) h ↔
      h = OrientedTangleHom.id ⟨[], Even.zero⟩ := by
  obtain ⟨hp, e⟩ : ∃ hp, OrientedTangleHom.id ⟨[], Even.zero⟩ =
      Quot.mk _ ⟨⟨_, Tangle.signedStrands [] 1 one_pos⟩, hp⟩ := ⟨_, rfl⟩
  constructor
  · rintro ⟨F, G, H, hF, hG, rfl, -, -, -, hst⟩
    have hF0 := (orientedImage_eq_empty_iff_of_mk_eq (hF.trans e)).2
      (Tangle.orientedImage_eq_empty _ rfl rfl)
    have hG0 := (orientedImage_eq_empty_iff_of_mk_eq (hG.trans e)).2
      (Tangle.orientedImage_eq_empty _ rfl rfl)
    rw [hF0, hG0, Set.image_empty, Set.union_empty] at hst
    exact mk_eq_id_nil_of_orientedImage_eq_empty hst
  · rintro rfl
    have h2 : (2 : ℝ) = 1 + 1 := by norm_num
    refine ⟨⟨⟨_, Tangle.signedStrands [] 1 one_pos⟩, hp⟩,
      ⟨⟨_, Tangle.signedStrands [] 1 one_pos⟩, hp⟩,
      ⟨⟨_, Tangle.signedStrands [] 2 two_pos⟩, hp.1, hp.2.1, rfl, rfl, 1, one_pos,
        fun j => j.elim0⟩, e.symm, e.symm,
      mk_eq_id_nil_of_orientedImage_eq_empty (Tangle.orientedImage_eq_empty _ rfl rfl), ?_, ?_,
      h2, ?_⟩
    · change ((([] : List ℤˣ).length : ℝ) + 1 = (([] : List ℤˣ).length : ℝ) + 1)
      rfl
    · change ((([] : List ℤˣ).length : ℝ) + 1 = (([] : List ℤˣ).length : ℝ) + 1)
      rfl
    · rw [Tangle.orientedImage_eq_empty _ rfl rfl,
        Tangle.orientedImage_eq_empty (Tangle.signedStrands [] 1 one_pos) rfl rfl,
        Set.image_empty, Set.union_empty]

/-- Example: the identity of the empty sequence is the composite of itself with itself. -/
theorem isComp_id_nil :
    IsComp (OrientedTangleHom.id ⟨[], Even.zero⟩) (OrientedTangleHom.id ⟨[], Even.zero⟩)
      (OrientedTangleHom.id ⟨[], Even.zero⟩) :=
  (isComp_id_nil_iff _).2 rfl

/-- Non-example: the unknot is not the composite of the identity of the empty sequence with
itself. -/
theorem not_isComp_id_nil_unknotLink :
    ¬ IsComp (OrientedTangleHom.id ⟨[], Even.zero⟩) (OrientedTangleHom.id ⟨[], Even.zero⟩)
      TangleUnknotModel.unknotLink := fun h =>
  unknotLink_ne_id ((isComp_id_nil_iff _).1 h)

/-- Not every morphism from the empty sequence to itself is a composite of the identity of the
empty sequence with itself: the class of the stacked tangles is the composite. -/
theorem exists_not_isComp_id_nil :
    ∃ h : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩,
      ¬ IsComp (OrientedTangleHom.id ⟨[], Even.zero⟩) (OrientedTangleHom.id ⟨[], Even.zero⟩) h :=
  ⟨_, not_isComp_id_nil_unknotLink⟩

/-- Example: the identity of `s` is the composite of itself with itself: vertical strands of
height `1` stacked on vertical strands of height `1` are vertical strands of height `2`, which
represent the identity as well. -/
theorem isComp_id_id (s : OrientedTangleObj) :
    IsComp (OrientedTangleHom.id s) (OrientedTangleHom.id s) (OrientedTangleHom.id s) := by
  obtain ⟨hp, e⟩ : ∃ hp, OrientedTangleHom.id s =
      Quot.mk _ ⟨⟨_, Tangle.signedStrands s.signs 1 one_pos⟩, hp⟩ := ⟨_, rfl⟩
  have h2 : (2 : ℝ) = 1 + 1 := by norm_num
  refine ⟨⟨⟨_, Tangle.signedStrands s.signs 1 one_pos⟩, hp⟩,
    ⟨⟨_, Tangle.signedStrands s.signs 1 one_pos⟩, hp⟩,
    ⟨⟨_, Tangle.signedStrands s.signs 2 two_pos⟩, TangleSkeleton.bottomSign_signedStrands _,
      TangleSkeleton.topSign_signedStrands _, rfl, rfl,
      Tangle.verticalNearEnds_signedStrands _ 2 two_pos⟩, e.symm, e.symm,
    mk_signedStrands_eq_id s 2 two_pos, ?_, ?_, h2, ?_⟩
  · change ((s.signs.length : ℝ) + 1 = (s.signs.length : ℝ) + 1)
    rfl
  · change ((s.signs.length : ℝ) + 1 = (s.signs.length : ℝ) + 1)
    rfl
  · change (Tangle.signedStrands s.signs 2 two_pos).orientedImage =
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => (q.1 + !₂[0, 0, 1], q.2)) ''
        (Tangle.signedStrands s.signs 1 one_pos).orientedImage ∪
      (Tangle.signedStrands s.signs 1 one_pos).orientedImage
    rw [Tangle.orientedImage_signedStrands, Tangle.orientedImage_signedStrands, image_iUnion,
      ← iUnion_union_distrib]
    refine iUnion_congr fun k => ?_
    rw [Tangle.image_add_image_segment, union_comm, zero_add, ← h2,
      Tangle.image_segment_union _ _ zero_le_one one_le_two]

/-- Example (Figure 12): the morphism of Figure 12 is the composite of the identity of `{1, -1}`
with itself: the tangle of Figure 12 stacked on two vertical strands, the first pointing
upwards and the second downwards, is the tangle of Figure 12 in a box of height `2`, which
represents the same morphism. -/
theorem isComp_id_figure12 :
    IsComp (OrientedTangleHom.id ⟨[1, -1], by decide⟩) figure12 figure12 := by
  have key : ∀ s : OrientedTangleObj, ∃ hp, OrientedTangleHom.id s =
      Quot.mk _ ⟨⟨_, Tangle.signedStrands s.signs 1 one_pos⟩, hp⟩ := fun s => ⟨_, rfl⟩
  obtain ⟨hp, e⟩ := key ⟨[1, -1], by decide⟩
  have hw : (Tangle.signedStrands [1, -1] 1 one_pos).width ≤ 5 := by
    change ((([1, -1] : List ℤˣ).length : ℝ) + 1 ≤ 5)
    norm_num
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have h2 : (2 : ℝ) = 1 + 1 := by norm_num
  have h12 : (1 : ℝ) < 2 * 1 := by norm_num
  have h14 : (1 : ℝ) < 2 * 2 := by norm_num
  refine ⟨⟨⟨_, (Tangle.signedStrands [1, -1] 1 one_pos).widen 5 hw⟩, hp⟩,
    ⟨figure12Tangle, TangleSkeleton.bottomSign_figure12Tangle,
      TangleSkeleton.topSign_figure12Tangle, rfl, rfl, Tangle.verticalNearEnds_figure12Tangle⟩,
    _, ?_, rfl, mk_figure12_eq two_pos one_pos h14, ?_, ?_, ?_, ?_⟩
  · rw [e]
    exact Quot.sound ⟨Tangle.signedStrands [1, -1] 1 one_pos, rfl,
      hp.2.2.2.2.verticalEquivalent_self⟩
  · change (Tangle.figure12 1 1 0 0 0 one_pos one_pos h12 h0 h0 h0).width =
      (Tangle.figure12 2 1 0 0 0 two_pos one_pos h14 h0 h0 h0).width
    rw [Tangle.figure12_width, Tangle.figure12_width]
  · change (5 : ℝ) = (Tangle.figure12 2 1 0 0 0 two_pos one_pos h14 h0 h0 h0).width
    rw [Tangle.figure12_width]
  · exact h2
  · change (Tangle.figure12 2 1 0 0 0 two_pos one_pos h14 h0 h0 h0).orientedImage =
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => (q.1 + !₂[0, 0, 1], q.2)) ''
        (Tangle.figure12 1 1 0 0 0 one_pos one_pos h12 h0 h0 h0).orientedImage ∪
      (Tangle.signedStrands [1, -1] 1 one_pos).orientedImage
    have hs : (Tangle.signedStrands [1, -1] 1 one_pos).orientedImage =
        (fun z => ((!₂[1, 0, z] : EuclideanSpace ℝ (Fin 3)),
          (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))) '' Icc 0 1 ∪
        (fun z => ((!₂[2, 0, z] : EuclideanSpace ℝ (Fin 3)),
          (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)))) '' Icc 0 1 := by
      rw [Tangle.orientedImage_signedStrands]
      ext q
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨k, hk⟩
        fin_cases k
        · left
          simpa using hk
        · right
          simpa [one_add_one_eq_two] using hk
      · rintro (hk | hk)
        · exact ⟨⟨0, by decide⟩, by simpa using hk⟩
        · exact ⟨⟨1, by decide⟩, by simpa [one_add_one_eq_two] using hk⟩
    rw [Tangle.orientedImage_figure12, Tangle.orientedImage_figure12, hs, image_union,
      image_union, Tangle.image_add_image_segment, Tangle.image_add_image_segment, zero_add,
      ← h2, ← Tangle.image_unitTangent_figure12Arc_two h2,
      ← Tangle.image_segment_union 1 _ zero_le_one one_le_two,
      ← Tangle.image_segment_union 2 _ zero_le_one one_le_two]
    ext q
    simp only [mem_union]
    tauto

end OrientedTangleHom

/-! ### The velocity along a tangle -/

namespace Tangle

open Set
open scoped ContDiff

/-- The velocity along the two strands of the crossing `FramedTangle.twist 2`: it is `(1, 0, 1)`
at the point `(1 + s, 0, s)` of the first strand and `(-1, 1 - 2 s, 1)` at the point
`(2 - s, s (1 - s), s)` of the second strand. -/
theorem velocity_twist_two (s : unitInterval) :
    (FramedTangle.twist 2).toTangle.toFun (.inr ((0 : Fin 2), s)) = !₂[1 + (s : ℝ), 0, s] ∧
      (FramedTangle.twist 2).toTangle.velocity (.inr ((0 : Fin 2), s)) = !₂[1, 0, 1] ∧
      (FramedTangle.twist 2).toTangle.toFun (.inr ((1 : Fin 2), s)) =
        !₂[2 - (s : ℝ), (s : ℝ) * (1 - s), s] ∧
      (FramedTangle.twist 2).toTangle.velocity (.inr ((1 : Fin 2), s)) =
        !₂[-1, 1 - 2 * (s : ℝ), 1] :=
  ⟨twistArc_two_zero s, deriv_twistArc_two_zero s, twistArc_two_one s, deriv_twistArc_two_one s⟩

/-- The velocity along a vertical strand of a box of height `h`: on the strand
`s ↦ (k + 1, 0, h s)` with the sign `1`, which runs upwards, it is `(0, 0, h)`, and on the strand
`s ↦ (k + 1, 0, h (1 - s))` with the sign `-1`, which runs downwards, it is `(0, 0, -h)`. -/
theorem velocity_signedStrands (e : List ℤˣ) (h : ℝ) (hh : 0 < h) (k : Fin e.length)
    (s : unitInterval) :
    (signedStrands e h hh).toFun (.inr (k, s)) =
        !₂[((k : ℕ) : ℝ) + 1, 0, if e.get k = 1 then h * (s : ℝ) else h * (1 - (s : ℝ))] ∧
      (signedStrands e h hh).velocity (.inr (k, s)) =
        !₂[0, 0, if e.get k = 1 then h else -h] := by
  refine ⟨rfl, ?_⟩
  change deriv (fun t : ℝ => (!₂[(k.val : ℝ) + 1, 0,
    if e.get k = 1 then h * t else h * (1 - t)] : EuclideanSpace ℝ (Fin 3))) s = _
  split_ifs with hk
  · exact (EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (((hasDerivAt_id' (s : ℝ)).const_mul h).congr_deriv (mul_one h))).deriv
  · exact (EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      ((((hasDerivAt_id' (s : ℝ)).const_sub 1).const_mul h).congr_deriv (by ring))).deriv

/-- The velocity along the bead on a wire: at the point `z` of the circle
`z ↦ (1 + Re z / 2, 2 Im z / 5, 1/2 + 3 Im z / 10)`, which is run through in the direction of
`t ↦ e^{it}`, it is `(- Im z / 2, 2 Re z / 5, 3 Re z / 10)`, and along the wire `s ↦ (1, 0, s)`
it is `(0, 0, 1)`. -/
theorem velocity_beadOnWire (z : Circle) (s : unitInterval) :
    FramedTangle.beadOnWire.toTangle.toFun (.inl ((0 : Fin 1), z)) =
        !₂[1 + (z : ℂ).re / 2, 2 * (z : ℂ).im / 5, 1 / 2 + 3 * (z : ℂ).im / 10] ∧
      FramedTangle.beadOnWire.toTangle.velocity (.inl ((0 : Fin 1), z)) =
        !₂[-(z : ℂ).im / 2, 2 * (z : ℂ).re / 5, 3 * (z : ℂ).re / 10] ∧
      FramedTangle.beadOnWire.toTangle.toFun (.inr ((0 : Fin 1), s)) = !₂[1, 0, (s : ℝ)] ∧
      FramedTangle.beadOnWire.toTangle.velocity (.inr ((0 : Fin 1), s)) = !₂[0, 0, 1] :=
  ⟨rfl, (FramedTangle.hasDerivAt_beadOnWire_circ 0 z).deriv, rfl,
    FramedTangle.deriv_beadOnWire_arc 0 s⟩

/-- The velocity along the three strands `s ↦ (1 + 2 s, s (1 - s), s)`, `s ↦ (2, 0, s)` and
`s ↦ (3 - 2 s, - s (1 - s), s)`, the strands `k = 0, 1, 2` of `tripleStrands`: it is
`(2, 1 - 2 s, 1)`, `(0, 0, 1)` and `(-2, - (1 - 2 s), 1)`, not a unit vector on the first and
the last strand. -/
theorem velocity_tripleStrands (k : Fin 3) (s : unitInterval) :
    tripleStrands.toTangle.toFun (.inr (k, s)) =
        !₂[((k : ℕ) : ℝ) + 1 + 2 * (1 - ((k : ℕ) : ℝ)) * (s : ℝ),
          (1 - ((k : ℕ) : ℝ)) * ((s : ℝ) * (1 - s)), s] ∧
      tripleStrands.toTangle.velocity (.inr (k, s)) =
        !₂[2 * (1 - ((k : ℕ) : ℝ)), (1 - ((k : ℕ) : ℝ)) * (1 - 2 * (s : ℝ)), 1] :=
  ⟨rfl, deriv_tripleStrands_arc k s⟩

/-- The velocity along the strands `s ↦ (1, 0, s)` and `s ↦ (2 - 4 s (1 - s), s (1 - s), s)`,
the strands `k = 0, 1` of `tangentStrands`: it is `(0, 0, 1)` on the first and
`(- 4 (1 - 2 s), 1 - 2 s, 1)` on the second, which is vertical at the middle. -/
theorem velocity_tangentStrands (k : Fin 2) (s : unitInterval) :
    tangentStrands.toTangle.toFun (.inr (k, s)) =
        !₂[((k : ℕ) : ℝ) + 1 - 4 * ((k : ℕ) : ℝ) * ((s : ℝ) * (1 - s)),
          ((k : ℕ) : ℝ) * ((s : ℝ) * (1 - s)), s] ∧
      tangentStrands.toTangle.velocity (.inr (k, s)) =
        !₂[-(4 * ((k : ℕ) : ℝ) * (1 - 2 * (s : ℝ))), ((k : ℕ) : ℝ) * (1 - 2 * (s : ℝ)), 1] :=
  ⟨rfl, deriv_tangentStrands_arc k s⟩

/-- The velocity along the strand `s ↦ (1 - s (1 - s), s² (1 - s), 1/2 + 4 (s - 1/2)³)`, the
strand of `cuspStrand`, is `(- (1 - 2 s), 2 s - 3 s², 12 (s - 1/2)²)`. -/
theorem velocity_cuspStrand (s : unitInterval) :
    cuspStrand.toTangle.toFun (.inr ((0 : Fin 1), s)) =
        !₂[1 - (s : ℝ) * (1 - s), (s : ℝ) ^ 2 * (1 - s), 1 / 2 + 4 * ((s : ℝ) - 1 / 2) ^ 3] ∧
      cuspStrand.toTangle.velocity (.inr ((0 : Fin 1), s)) =
        !₂[-(1 - 2 * (s : ℝ)), 2 * (s : ℝ) - 3 * (s : ℝ) ^ 2, 12 * ((s : ℝ) - 1 / 2) ^ 2] :=
  ⟨rfl, deriv_cuspStrand_arc 0 s⟩

/-- At the middle `(3/4, 1/8, 1/2)` of the strand
`s ↦ (1 - s (1 - s), s² (1 - s), 1/2 + 4 (s - 1/2)³)` the velocity is `(0, 1/4, 0)`: the strand
runs away from the viewer there. -/
theorem velocity_cuspStrand_half :
    cuspStrand.toTangle.toFun (.inr ((0 : Fin 1), half)) = !₂[3 / 4, 1 / 8, 1 / 2] ∧
      cuspStrand.toTangle.velocity (.inr ((0 : Fin 1), half)) = !₂[0, 1 / 4, 0] := by
  obtain ⟨h1, h2⟩ := velocity_cuspStrand half
  rw [h1, h2]
  simp only [half]
  norm_num

/-- The velocity vanishes nowhere. -/
theorem velocity_ne_zero {X : TangleSkeleton} (T : Tangle X) (p : X.Point) :
    T.velocity p ≠ 0 := by
  rcases p with ⟨i, z⟩ | ⟨j, s⟩
  · exact T.deriv_circ_mul_exp_ne_zero i z
  · exact T.arc_deriv_ne_zero j s s.2

/-- The oriented image of a tangle consists of the points of the tangle, each with the unit
vector in the direction of the velocity at it: the velocity points along the orientation. -/
theorem orientedImage_eq_range_velocity {X : TangleSkeleton} (T : Tangle X) :
    T.orientedImage = range fun p => (T.toFun p, ‖T.velocity p‖⁻¹ • T.velocity p) := by
  have hc : ∀ (i : Fin X.circles) (θ : ℝ),
      (T.toFun (.inl (i, Circle.exp θ)), ‖T.velocity (.inl (i, Circle.exp θ))‖⁻¹ •
        T.velocity (.inl (i, Circle.exp θ))) =
      unitTangent (fun t => T.circ i (Circle.exp t)) θ := by
    intro i θ
    show (T.circ i (Circle.exp θ),
      ‖deriv (fun t : ℝ => T.circ i (Circle.exp θ * Circle.exp t)) 0‖⁻¹ •
        deriv (fun t : ℝ => T.circ i (Circle.exp θ * Circle.exp t)) 0) = _
    rw [T.deriv_circ_mul_exp]
    rfl
  ext q
  simp only [orientedImage, mem_union, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨j, s, hs, rfl⟩)
    · exact ⟨.inl (i, Circle.exp t), hc i t⟩
    · exact ⟨.inr (j, ⟨s, hs⟩), rfl⟩
  · rintro ⟨⟨i, z⟩ | ⟨j, s⟩, rfl⟩
    · obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = z := ⟨Complex.arg z, Circle.exp_arg z⟩
      exact .inl ⟨i, θ, (hc i θ).symm⟩
    · exact .inr ⟨j, s, s.2, rfl⟩

end Tangle

/-! ### The projection of a tangle to the plane of the picture -/

namespace Tangle

open Set
open scoped ContDiff

/-- The projection forgets the coordinate `y`: on the crossing `FramedTangle.twist 2` it takes
the point `(1 + s, 0, s)` of the first strand to `(1 + s, s)` and the point
`(2 - s, s (1 - s), s)` of the second strand to `(2 - s, s)`. -/
theorem projection_twist_two (s : unitInterval) :
    (FramedTangle.twist 2).toTangle.toFun (.inr ((0 : Fin 2), s)) = !₂[1 + (s : ℝ), 0, s] ∧
      (FramedTangle.twist 2).toTangle.projection (.inr ((0 : Fin 2), s)) =
        (1 + (s : ℝ), (s : ℝ)) ∧
      (FramedTangle.twist 2).toTangle.toFun (.inr ((1 : Fin 2), s)) =
        !₂[2 - (s : ℝ), (s : ℝ) * (1 - s), s] ∧
      (FramedTangle.twist 2).toTangle.projection (.inr ((1 : Fin 2), s)) =
        (2 - (s : ℝ), (s : ℝ)) := by
  refine ⟨twistArc_two_zero s, ?_, twistArc_two_one s, ?_⟩
  · show (FramedTangle.twistArc 2 0 s 0, FramedTangle.twistArc 2 0 s 2) = _
    rw [twistArc_two_zero]
    rfl
  · show (FramedTangle.twistArc 2 1 s 0, FramedTangle.twistArc 2 1 s 2) = _
    rw [twistArc_two_one]
    rfl

/-- The projection of a tangle need not be injective: the middles `(3/2, 0, 1/2)` and
`(3/2, 1/4, 1/2)` of the two strands of the crossing `FramedTangle.twist 2` go to one point. -/
theorem projection_twist_two_half :
    (FramedTangle.twist 2).toTangle.projection (.inr ((0 : Fin 2), half)) = (3 / 2, 1 / 2) ∧
      (FramedTangle.twist 2).toTangle.projection (.inr ((1 : Fin 2), half)) = (3 / 2, 1 / 2) := by
  obtain ⟨-, h0, -, h1⟩ := projection_twist_two half
  rw [h0, h1]
  simp only [half]
  norm_num

/-- The projection of the bead on a wire: the circle
`z ↦ (1 + Re z / 2, 2 Im z / 5, 1/2 + 3 Im z / 10)` goes to the ellipse
`z ↦ (1 + Re z / 2, 1/2 + 3 Im z / 10)` and the wire `s ↦ (1, 0, s)` to the segment
`s ↦ (1, s)`. -/
theorem projection_beadOnWire (z : Circle) (s : unitInterval) :
    FramedTangle.beadOnWire.toTangle.toFun (.inl ((0 : Fin 1), z)) =
        !₂[1 + (z : ℂ).re / 2, 2 * (z : ℂ).im / 5, 1 / 2 + 3 * (z : ℂ).im / 10] ∧
      FramedTangle.beadOnWire.toTangle.projection (.inl ((0 : Fin 1), z)) =
        (1 + (z : ℂ).re / 2, 1 / 2 + 3 * (z : ℂ).im / 10) ∧
      FramedTangle.beadOnWire.toTangle.toFun (.inr ((0 : Fin 1), s)) = !₂[1, 0, (s : ℝ)] ∧
      FramedTangle.beadOnWire.toTangle.projection (.inr ((0 : Fin 1), s)) = (1, (s : ℝ)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The middles `(2, 1/4, 1/2)`, `(2, 0, 1/2)` and `(2, -1/4, 1/2)` of the three strands
`s ↦ (1 + 2 s, s (1 - s), s)`, `s ↦ (2, 0, s)` and `s ↦ (3 - 2 s, - s (1 - s), s)`, the strands
`k = 0, 1, 2` of `tripleStrands`, go to one point of the plane, `(2, 1/2)`. -/
theorem projection_tripleStrands_half (k : Fin 3) :
    tripleStrands.toTangle.toFun (.inr (k, half)) = !₂[2, (1 - ((k : ℕ) : ℝ)) / 4, 1 / 2] ∧
      tripleStrands.toTangle.projection (.inr (k, half)) = (2, 1 / 2) := by
  refine ⟨?_, Prod.ext ?_ rfl⟩
  · show (!₂[((k : ℕ) : ℝ) + 1 + 2 * (1 - ((k : ℕ) : ℝ)) * (1 / 2),
      (1 - ((k : ℕ) : ℝ)) * (1 / 2 * (1 - 1 / 2)), 1 / 2] : EuclideanSpace ℝ (Fin 3)) = _
    rw [show ((k : ℕ) : ℝ) + 1 + 2 * (1 - ((k : ℕ) : ℝ)) * (1 / 2) = 2 by ring,
      show (1 - ((k : ℕ) : ℝ)) * (1 / 2 * (1 - 1 / 2)) = (1 - ((k : ℕ) : ℝ)) / 4 by ring]
  · show ((k : ℕ) : ℝ) + 1 + 2 * (1 - ((k : ℕ) : ℝ)) * (1 / 2) = 2
    ring

/-- The projection of the strands `s ↦ (1, 0, s)` and `s ↦ (2 - 4 s (1 - s), s (1 - s), s)`,
the strands `k = 0, 1` of `tangentStrands`: the segment `s ↦ (1, s)` and the parabola
`s ↦ (2 - 4 s (1 - s), s)`. -/
theorem projection_tangentStrands (k : Fin 2) (s : unitInterval) :
    tangentStrands.toTangle.toFun (.inr (k, s)) =
        !₂[((k : ℕ) : ℝ) + 1 - 4 * ((k : ℕ) : ℝ) * ((s : ℝ) * (1 - s)),
          ((k : ℕ) : ℝ) * ((s : ℝ) * (1 - s)), s] ∧
      tangentStrands.toTangle.projection (.inr (k, s)) =
        (((k : ℕ) : ℝ) + 1 - 4 * ((k : ℕ) : ℝ) * ((s : ℝ) * (1 - s)), (s : ℝ)) :=
  ⟨rfl, rfl⟩

/-- Two points of the strands `s ↦ (1, 0, s)` and `s ↦ (2 - 4 s (1 - s), s (1 - s), s)` have one
projection exactly when they have one parameter and are equal or the middles of the strands: the
two pictures meet at `(1, 1/2)` only. -/
theorem projection_tangentStrands_eq_iff (k l : Fin 2) (s t : unitInterval) :
    tangentStrands.toTangle.projection (.inr (k, s)) =
        tangentStrands.toTangle.projection (.inr (l, t)) ↔
      s = t ∧ (k = l ∨ (s : ℝ) = 1 / 2) :=
  Prod.ext_iff.trans (tangentStrands_picture_eq_iff k l s t)

/-- The projection of vertical strands is injective: their picture is a row of disjoint
vertical segments. -/
theorem injective_projection_signedStrands (e : List ℤˣ) (h : ℝ) (hh : 0 < h) :
    Function.Injective (signedStrands e h hh).projection := by
  rintro (⟨i, _⟩ | ⟨k, a⟩) (⟨i', _⟩ | ⟨k', a'⟩) hpq
  · exact i.elim0
  · exact i.elim0
  · exact i'.elim0
  have h0 : ((k : ℕ) : ℝ) + 1 = ((k' : ℕ) : ℝ) + 1 := congrArg Prod.fst hpq
  obtain rfl : k = k' := Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h0))
  have h2 : (if e.get k = 1 then h * (a : ℝ) else h * (1 - (a : ℝ))) =
      if e.get k = 1 then h * (a' : ℝ) else h * (1 - (a' : ℝ)) := congrArg Prod.snd hpq
  have h3 : (a : ℝ) = a' := by
    split_ifs at h2
    · exact mul_left_cancel₀ hh.ne' h2
    · linarith [mul_left_cancel₀ hh.ne' h2]
  rw [Subtype.ext h3]

/-- The projection of the strands `s ↦ (1, 0, s)` and
`s ↦ (2 - 2 sin² u · s (1 - s), s (1 - s), s)`, the strands `k = 0, 1` of `bowedStrands u`: the
first goes to the segment `s ↦ (1, s)` and the second to the curve
`s ↦ (2 - 2 sin² u · s (1 - s), s)`, which depends on `u`. -/
theorem projection_bowedStrands (u : ℝ) (k : Fin 2) (s : unitInterval) :
    (bowedStrands u).toTangle.toFun (.inr (k, s)) =
        !₂[((k : ℕ) : ℝ) + 1 - 2 * Real.sin u ^ 2 * ((k : ℕ) : ℝ) * ((s : ℝ) * (1 - s)),
          ((k : ℕ) : ℝ) * ((s : ℝ) * (1 - s)), s] ∧
      (bowedStrands u).toTangle.projection (.inr (k, s)) =
        (((k : ℕ) : ℝ) + 1 - 2 * Real.sin u ^ 2 * ((k : ℕ) : ℝ) * ((s : ℝ) * (1 - s)), (s : ℝ)) :=
  ⟨rfl, rfl⟩

/-- The projection loses the coordinate `y` and nothing else: two points of a tangle with one
projection and one coordinate `y` are equal. -/
theorem eq_of_projection_eq {X : TangleSkeleton} (T : Tangle X) {p q : X.Point}
    (h : T.projection p = T.projection q) (hy : T.toFun p 1 = T.toFun q 1) : p = q := by
  apply T.injective
  show T.toFun p = T.toFun q
  have h0 : T.toFun p 0 = T.toFun q 0 := congrArg Prod.fst h
  have h2 : T.toFun p 2 = T.toFun q 2 := congrArg Prod.snd h
  ext i
  fin_cases i
  · exact h0
  · exact hy
  · exact h2

/-- The projection does not see a rescaling `(x, y, z) ↦ (x, c y, z)` of the tangle in the
direction of the viewer, and so not the reflection in the plane of the picture either. -/
theorem projection_scaleY {X : TangleSkeleton} (T : Tangle X) (c : ℝ) (hc : c ≠ 0)
    (hc1 : |c| ≤ 1) : (T.scaleY c hc hc1).projection = T.projection :=
  funext (T.scaleY_projection c hc hc1)

end Tangle

/-! ### Generic projections -/

namespace Tangle

open Set
open scoped ContDiff

/-- The crossing `FramedTangle.twist 2`, the strands `s ↦ (1 + s, 0, s)` and
`s ↦ (2 - s, s (1 - s), s)`, has a generic projection: its picture is two segments that cross
at `(3/2, 1/2)` with the directions `(1, 1)` and `(-1, 1)`. -/
theorem isGeneric_twist_two :
    (∀ s : ℝ, (FramedTangle.twist 2).toTangle.arc (0 : Fin 2) s = !₂[1 + s, 0, s]) ∧
      (∀ s : ℝ, (FramedTangle.twist 2).toTangle.arc (1 : Fin 2) s =
        !₂[2 - s, s * (1 - s), s]) ∧
      (FramedTangle.twist 2).toTangle.IsGeneric :=
  ⟨twistArc_two_zero, twistArc_two_one, TangleDiagramExamples.twist_two_isGeneric⟩

/-- Vertical strands have a generic projection, whatever their directions: their picture is a
row of vertical segments. -/
theorem isGeneric_signedStrands (e : List ℤˣ) (h : ℝ) (hh : 0 < h) :
    (signedStrands e h hh).IsGeneric := by
  have hinj := injective_projection_signedStrands e h hh
  refine ⟨fun p => ?_, fun p q r hpq _ => .inl (hinj hpq), fun p q hne hpq =>
    absurd (hinj hpq) hne⟩
  rcases p with ⟨i, _⟩ | ⟨k, s⟩
  · exact i.elim0
  · change Fin e.length at k
    rw [(velocity_signedStrands e h hh k s).2]
    intro h0
    have h2 : (if e.get k = 1 then h else -h) = 0 := congrArg Prod.snd h0
    split_ifs at h2 <;> linarith

/-- The bead on a wire has a generic projection: its picture is the ellipse
`z ↦ (1 + Re z / 2, 1/2 + 3 Im z / 10)` and the segment `s ↦ (1, s)`, which cross at `(1, 1/5)`
and at `(1, 4/5)`, where the ellipse is horizontal and the segment vertical. -/
theorem isGeneric_beadOnWire :
    (∀ z : Circle, FramedTangle.beadOnWire.toTangle.circ (0 : Fin 1) z =
        !₂[1 + (z : ℂ).re / 2, 2 * (z : ℂ).im / 5, 1 / 2 + 3 * (z : ℂ).im / 10]) ∧
      (∀ s : ℝ, FramedTangle.beadOnWire.toTangle.arc (0 : Fin 1) s = !₂[1, 0, s]) ∧
      FramedTangle.beadOnWire.toTangle.IsGeneric := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  have hcc : ∀ (i i' : Fin 1) (z z' : Circle),
      FramedTangle.beadOnWire.toTangle.projection (.inl (i, z)) =
        FramedTangle.beadOnWire.toTangle.projection (.inl (i', z')) →
      (Sum.inl (i, z) : TangleSkeleton.beadOnWire.Point) = .inl (i', z') := by
    intro i i' z z' h
    obtain rfl : i = i' := Subsingleton.elim _ _
    have h0 : 1 + (z : ℂ).re / 2 = 1 + (z' : ℂ).re / 2 := congrArg Prod.fst h
    have h2 : 1 / 2 + 3 * (z : ℂ).im / 10 = 1 / 2 + 3 * (z' : ℂ).im / 10 := congrArg Prod.snd h
    rw [show z = z' from Circle.ext (Complex.ext (by linarith) (by linarith))]
  have hww : ∀ (j j' : Fin 1) (s s' : unitInterval),
      FramedTangle.beadOnWire.toTangle.projection (.inr (j, s)) =
        FramedTangle.beadOnWire.toTangle.projection (.inr (j', s')) →
      (Sum.inr (j, s) : TangleSkeleton.beadOnWire.Point) = .inr (j', s') := by
    intro j j' s s' h
    obtain rfl : j = j' := Subsingleton.elim _ _
    have h2 : (s : ℝ) = s' := congrArg Prod.snd h
    rw [Subtype.ext h2]
  have hcw : ∀ (i j : Fin 1) (z : Circle) (s : unitInterval),
      FramedTangle.beadOnWire.toTangle.projection (.inl (i, z)) =
        FramedTangle.beadOnWire.toTangle.projection (.inr (j, s)) → (z : ℂ).re = 0 := by
    intro i j z s h
    have h0 : 1 + (z : ℂ).re / 2 = 1 := congrArg Prod.fst h
    linarith
  have hn : ∀ z : Circle, (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := fun z => by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨i, z⟩ | ⟨j, s⟩)
    · change Fin 1 at i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [(velocity_beadOnWire z half).2.1]
      intro h0
      have h1 : -(z : ℂ).im / 2 = 0 := congrArg Prod.fst h0
      have h2 : 3 * (z : ℂ).re / 10 = 0 := congrArg Prod.snd h0
      nlinarith [hn z]
    · change Fin 1 at j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [(velocity_beadOnWire 1 s).2.2.2]
      intro h0
      exact one_ne_zero (congrArg Prod.snd h0 : (1 : ℝ) = 0)
  · rintro (⟨i, z⟩ | ⟨j, s⟩) (⟨i', z'⟩ | ⟨j', s'⟩) (⟨i'', z''⟩ | ⟨j'', s''⟩) hpq hpr
    · exact .inl (hcc _ _ _ _ hpq)
    · exact .inl (hcc _ _ _ _ hpq)
    · exact .inr (.inl (hcc _ _ _ _ hpr))
    · exact .inr (.inr (hww _ _ _ _ (hpq.symm.trans hpr)))
    · exact .inr (.inr (hcc _ _ _ _ (hpq.symm.trans hpr)))
    · exact .inr (.inl (hww _ _ _ _ hpr))
    · exact .inl (hww _ _ _ _ hpq)
    · exact .inl (hww _ _ _ _ hpq)
  · rintro (⟨i, z⟩ | ⟨j, s⟩) (⟨i', z'⟩ | ⟨j', s'⟩) hne h
    · exact absurd (hcc _ _ _ _ h) hne
    · change Fin 1 at i j'
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j' = 0 := Subsingleton.elim _ _
      have hre := hcw _ _ _ _ h
      rw [(velocity_beadOnWire z s').2.1, (velocity_beadOnWire z s').2.2.2]
      show -(z : ℂ).im / 2 * 1 - 3 * (z : ℂ).re / 10 * 0 ≠ 0
      intro h0
      nlinarith [hn z]
    · change Fin 1 at j i'
      obtain rfl : j = 0 := Subsingleton.elim _ _
      obtain rfl : i' = 0 := Subsingleton.elim _ _
      have hre := hcw _ _ _ _ h.symm
      rw [(velocity_beadOnWire z' s).2.1, (velocity_beadOnWire z' s).2.2.2]
      show 0 * (3 * (z' : ℂ).re / 10) - 1 * (-(z' : ℂ).im / 2) ≠ 0
      intro h0
      nlinarith [hn z']
    · exact absurd (hww _ _ _ _ h) hne

/-- The strands `s ↦ (1, 0, s)` and `s ↦ (2 - 2 sin² u · s (1 - s), s (1 - s), s)` have a
generic projection for every `u`: their pictures do not meet. -/
theorem isGeneric_bowedStrands (u : ℝ) :
    (∀ (k : Fin 2) (s : ℝ), (bowedStrands u).toTangle.arc k s =
        !₂[((k : ℕ) : ℝ) + 1 - 2 * Real.sin u ^ 2 * ((k : ℕ) : ℝ) * (s * (1 - s)),
          ((k : ℕ) : ℝ) * (s * (1 - s)), s]) ∧
      (bowedStrands u).toTangle.IsGeneric := by
  refine ⟨fun _ _ => rfl, ?_⟩
  have hinj : ∀ p q, (bowedStrands u).toTangle.projection p =
      (bowedStrands u).toTangle.projection q → p = q :=
    fun p q h => bowedStrands_eq_of_picture_eq u p q (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine ⟨fun p => ?_, fun p q r hpq _ => .inl (hinj p q hpq), fun p q hne h =>
    absurd (hinj p q h) hne⟩
  obtain ⟨k, s, rfl⟩ := (bowedStrands u).exists_eq_inr p
  intro h0
  have h2 : deriv ((bowedStrands u).toTangle.arc k) s 2 = 0 := congrArg Prod.snd h0
  rw [deriv_bowedStrands_arc_two] at h2
  exact one_ne_zero h2

/-- A cusp: the projection of the strand `s ↦ (1 - s (1 - s), s² (1 - s), 1/2 + 4 (s - 1/2)³)`
is not generic, although it is injective. The picture `s ↦ (3/4 + (s - 1/2)², 1/2 + 4 (s - 1/2)³)`
has a cusp at `(3/4, 1/2)`, where the strand runs away from the viewer. -/
theorem not_isGeneric_cuspStrand :
    (∀ s : ℝ, cuspStrand.toTangle.arc (0 : Fin 1) s =
        !₂[1 - s * (1 - s), s ^ 2 * (1 - s), 1 / 2 + 4 * (s - 1 / 2) ^ 3]) ∧
      Function.Injective cuspStrand.toTangle.projection ∧ ¬ cuspStrand.toTangle.IsGeneric := by
  refine ⟨fun _ => rfl, fun p q h => cuspStrand_eq_of_apply_two_eq p q (congrArg Prod.snd h),
    fun h => h.1 (.inr ((0 : Fin 1), half)) ?_⟩
  rw [velocity_cuspStrand_half.2]
  rfl

/-- A tangency: the projection of the strands `s ↦ (1, 0, s)` and
`s ↦ (2 - 4 s (1 - s), s (1 - s), s)` is not generic. Their pictures touch at `(1, 1/2)`, where
both are vertical. -/
theorem not_isGeneric_tangentStrands :
    (∀ (k : Fin 2) (s : ℝ), tangentStrands.toTangle.arc k s =
        !₂[((k : ℕ) : ℝ) + 1 - 4 * ((k : ℕ) : ℝ) * (s * (1 - s)),
          ((k : ℕ) : ℝ) * (s * (1 - s)), s]) ∧
      ¬ tangentStrands.toTangle.IsGeneric := by
  refine ⟨fun _ _ => rfl, fun h => ?_⟩
  refine h.2.2 (.inr ((0 : Fin 2), half)) (.inr ((1 : Fin 2), half)) ?_ ?_ ?_
  · exact fun e => absurd (congrArg (fun q : Fin 2 × unitInterval => (q.1 : ℕ))
      (Sum.inr_injective e)) (by decide)
  · exact (projection_tangentStrands_eq_iff 0 1 half half).2 ⟨rfl, .inr rfl⟩
  · rw [(velocity_tangentStrands 0 half).2, (velocity_tangentStrands 1 half).2]
    simp [half]

/-- A triple point: the projection of the strands `s ↦ (1 + 2 s, s (1 - s), s)`,
`s ↦ (2, 0, s)` and `s ↦ (3 - 2 s, - s (1 - s), s)` is not generic. Their pictures are three
segments through `(2, 1/2)`. -/
theorem not_isGeneric_tripleStrands :
    (∀ (k : Fin 3) (s : ℝ), tripleStrands.toTangle.arc k s =
        !₂[((k : ℕ) : ℝ) + 1 + 2 * (1 - ((k : ℕ) : ℝ)) * s,
          (1 - ((k : ℕ) : ℝ)) * (s * (1 - s)), s]) ∧
      ¬ tripleStrands.toTangle.IsGeneric := by
  refine ⟨fun _ _ => rfl, fun h => ?_⟩
  rcases h.2.1 (.inr ((0 : Fin 3), half)) (.inr ((1 : Fin 3), half)) (.inr ((2 : Fin 3), half))
    ((projection_tripleStrands_half 0).2.trans (projection_tripleStrands_half 1).2.symm)
    ((projection_tripleStrands_half 0).2.trans (projection_tripleStrands_half 2).2.symm) with
    e | e | e <;>
  exact absurd (congrArg (fun q : Fin 3 × unitInterval => (q.1 : ℕ)) (Sum.inr_injective e))
    (by decide)

/-- A circle seen from a point of its plane: the projection of the circle
`z ↦ (1/2, Im z / 4, 1/2 + Re z / 4)` is not generic. Its picture is a segment, run through
twice. -/
theorem not_isGeneric_edgeOnCircle : ¬ TangleDiagramExamples.edgeOnCircle.IsGeneric :=
  TangleDiagramExamples.edgeOnCircle_not_isGeneric

end Tangle

/-! ### The plane diagram of a tangle -/

namespace Tangle

open Set
open scoped ContDiff

/-- The plane diagram of the crossing `FramedTangle.twist 2`: its first component is the
projection, which takes the middles of both strands to `(3/2, 1/2)`, and its second component
marks one point only, the middle `(3/2, 0, 1/2)` of the first strand, which has a smaller
coordinate `y` than the middle `(3/2, 1/4, 1/2)` of the second strand. -/
theorem planeDiagram_twist_two :
    (FramedTangle.twist 2).toTangle.planeDiagram.1 (.inr ((0 : Fin 2), half)) = (3 / 2, 1 / 2) ∧
      (FramedTangle.twist 2).toTangle.planeDiagram.1 (.inr ((1 : Fin 2), half)) =
        (3 / 2, 1 / 2) ∧
      (FramedTangle.twist 2).toTangle.planeDiagram.2 = {.inr ((0 : Fin 2), half)} :=
  ⟨projection_twist_two_half.1, projection_twist_two_half.2,
    TangleDiagramExamples.twist_two_planeDiagram_over⟩

/-- The plane diagram of the crossing `FramedTangle.twist 2` marks no point of the second
strand `s ↦ (2 - s, s (1 - s), s)`, which passes the first strand on the side of the larger
coordinates `y`. -/
theorem inr_one_notMem_planeDiagram_twist_two (s : unitInterval) :
    (Sum.inr ((1 : Fin 2), s) : (TangleSkeleton.twist 2).Point) ∉
      (FramedTangle.twist 2).toTangle.planeDiagram.2 := by
  rw [TangleDiagramExamples.twist_two_planeDiagram_over, mem_singleton_iff]
  exact fun e => absurd (congrArg (fun q : Fin 2 × unitInterval => (q.1 : ℕ))
    (Sum.inr_injective e)) (by simp)

/-- The plane diagram tells a crossing from its mirror image. The crossings of the strands
`s ↦ (1 + s, 0, s)` and `s ↦ (2 - s, c s (1 - s), s)` have one picture for all `c ≠ 0`; the
point that the diagram marks is the middle of the first strand for `c > 0` and the middle of
the second strand for `c < 0`. -/
theorem planeDiagram_crossing (c : ℝ) (hc : c ≠ 0) (hc1 : |c| ≤ 1) :
    (crossing c hc hc1).planeDiagram.1 = (FramedTangle.twist 2).toTangle.planeDiagram.1 ∧
      (0 < c → (crossing c hc hc1).planeDiagram.2 = {.inr ((0 : Fin 2), half)}) ∧
      (c < 0 → (crossing c hc hc1).planeDiagram.2 = {.inr ((1 : Fin 2), half)}) := by
  have hne : ∀ a b : Fin 2, (a : ℕ) ≠ b → ∀ s t : unitInterval,
      (Sum.inr (a, s) : (TangleSkeleton.twist 2).Point) ≠ .inr (b, t) :=
    fun a b hab s t e => hab (congrArg (fun q : Fin 2 × unitInterval => (q.1 : ℕ))
      (Sum.inr_injective e))
  refine ⟨projection_scaleY (FramedTangle.twist 2).toTangle c hc hc1, fun h0 => ?_, fun h0 => ?_⟩
  · ext p
    constructor
    · rintro ⟨q, -, hq, hlt⟩
      exact ((crossing_over_iff_of_pos c hc hc1 h0 p q).1 ⟨hq.symm, hlt⟩).1
    · rintro rfl
      have h := (crossing_over_iff_of_pos c hc hc1 h0 (.inr ((0 : Fin 2), half))
        (.inr ((1 : Fin 2), half))).2 ⟨rfl, rfl⟩
      exact ⟨.inr ((1 : Fin 2), half), hne 1 0 (by decide) _ _, h.1.symm, h.2⟩
  · ext p
    constructor
    · rintro ⟨q, -, hq, hlt⟩
      exact ((crossing_over_iff_of_neg c hc hc1 h0 p q).1 ⟨hq.symm, hlt⟩).1
    · rintro rfl
      have h := (crossing_over_iff_of_neg c hc hc1 h0 (.inr ((1 : Fin 2), half))
        (.inr ((0 : Fin 2), half))).2 ⟨rfl, rfl⟩
      exact ⟨.inr ((0 : Fin 2), half), hne 0 1 (by decide) _ _, h.1.symm, h.2⟩

/-- A plane diagram marks no point exactly when the projection is injective: over a double
point of the picture the points of the tangle have different coordinates `y`. -/
theorem planeDiagram_snd_eq_empty_iff {X : TangleSkeleton} (T : Tangle X) :
    T.planeDiagram.2 = ∅ ↔ Function.Injective T.projection := by
  constructor
  · intro h p q hpq
    by_contra hne
    have hy : T.toFun p 1 ≠ T.toFun q 1 := fun hy => hne (T.eq_of_projection_eq hpq hy)
    rcases lt_or_gt_of_ne hy with hlt | hlt
    · have hp : p ∈ T.planeDiagram.2 := ⟨q, fun e => hne e.symm, hpq.symm, hlt⟩
      rw [h] at hp
      exact hp
    · have hq : q ∈ T.planeDiagram.2 := ⟨p, hne, hpq, hlt⟩
      rw [h] at hq
      exact hq
  · intro h
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    obtain ⟨q, hne, hq, -⟩ := hp
    exact hne (h hq)

/-- The plane diagram of vertical strands marks no point: their picture has no double point. -/
theorem planeDiagram_signedStrands (e : List ℤˣ) (h : ℝ) (hh : 0 < h) :
    (signedStrands e h hh).planeDiagram.2 = ∅ :=
  (planeDiagram_snd_eq_empty_iff _).2 (injective_projection_signedStrands e h hh)

/-- Of the two points of a tangle over a double point of a generic projection, the plane
diagram marks exactly one: the one with the smaller coordinate `y`. -/
theorem IsGeneric.mem_planeDiagram_snd_iff {X : TangleSkeleton} {T : Tangle X}
    (hT : T.IsGeneric) {p q : X.Point} (hne : p ≠ q) (h : T.projection p = T.projection q) :
    (p ∈ T.planeDiagram.2 ↔ q ∉ T.planeDiagram.2) ∧
      (p ∈ T.planeDiagram.2 ↔ T.toFun p 1 < T.toFun q 1) := by
  have hy : T.toFun p 1 ≠ T.toFun q 1 := fun hy => hne (T.eq_of_projection_eq h hy)
  have key : ∀ {a b : X.Point}, a ≠ b → T.projection a = T.projection b →
      (a ∈ T.planeDiagram.2 ↔ T.toFun a 1 < T.toFun b 1) := by
    intro a b hab hproj
    constructor
    · rintro ⟨b', hb'ne, hb', hlt⟩
      rcases hT.2.1 a b b' hproj hb'.symm with e | e | e
      · exact absurd e hab
      · exact absurd e.symm hb'ne
      · rw [e]
        exact hlt
    · exact fun hlt => ⟨b, fun e => hab e.symm, hproj.symm, hlt⟩
  refine ⟨?_, key hne h⟩
  rw [key hne h, key (fun e => hne e.symm) h.symm, not_lt]
  exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle hy⟩

end Tangle

/-! ### Isotopy of plane diagrams -/

namespace Tangle

open Set
open scoped ContDiff

end Tangle

/-! ### The turning of a circle along an isotopy of plane diagrams -/

namespace Tangle

open Set
open scoped ContDiff Real

/-- The picture of the velocity of the `i`-th circle of a tangle at its point `Circle.exp t`,
read as a complex number: the coordinates `x` and `z` of the velocity are its real and its
imaginary part. -/
noncomputable def planeVelocity {X : TangleSkeleton} (T : Tangle X) (i : Fin X.circles) (t : ℝ) :
    ℂ :=
  ⟨T.velocity (.inl (i, Circle.exp t)) 0, T.velocity (.inl (i, Circle.exp t)) 2⟩

/-- The turning of the picture of the `i`-th circle of a tangle: the integral over one turn of
the logarithmic derivative of the picture of the velocity. For a generic projection it is
`2πi` times the number of turns that the tangent of the picture makes. -/
noncomputable def turning {X : TangleSkeleton} (T : Tangle X) (i : Fin X.circles) : ℂ :=
  ∫ t in (0 : ℝ)..2 * π, deriv (T.planeVelocity i) t / T.planeVelocity i t

/-- Along a smooth family of tangles the pictures of the velocities of a circle form a smooth
family. -/
theorem contDiff_planeVelocity {X : TangleSkeleton} (H : ℝ → Tangle X) (i : Fin X.circles)
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circ i (Circle.exp p.2)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).planeVelocity i p.2 := by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).velocity (.inl (i, Circle.exp p.2)) := by
    have e : (fun p : ℝ × ℝ => (H p.1).velocity (.inl (i, Circle.exp p.2))) =
        fun p : ℝ × ℝ => deriv (fun t : ℝ => (H p.1).circ i (Circle.exp t)) p.2 :=
      funext fun p => (H p.1).deriv_circ_mul_exp i p.2
    rw [e]
    exact contDiffOn_univ.1 (Analysis.contDiffOn_deriv_snd isOpen_univ
      (f := fun u t => (H u).circ i (Circle.exp t)) hc.contDiffOn)
  have e : (fun p : ℝ × ℝ => (H p.1).planeVelocity i p.2) = fun p : ℝ × ℝ =>
      Complex.equivRealProdCLM.symm ((H p.1).velocity (.inl (i, Circle.exp p.2)) 0,
        (H p.1).velocity (.inl (i, Circle.exp p.2)) 2) := by
    funext p
    rw [Complex.equivRealProdCLM_symm_apply, planeVelocity, Complex.mk_eq_add_mul_I]
  rw [e]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_euclidean.1 hd 0).prodMk (contDiff_euclidean.1 hd 2))

/-- The picture of the velocity of a circle of a tangle with a generic projection does not
vanish. -/
theorem IsGeneric.planeVelocity_ne_zero {X : TangleSkeleton} {T : Tangle X} (hT : T.IsGeneric)
    (i : Fin X.circles) (t : ℝ) : T.planeVelocity i t ≠ 0 := fun h =>
  hT.1 (.inl (i, Circle.exp t)) (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))

/-- The picture of the velocity of a circle has the period `2π`. -/
theorem planeVelocity_two_pi {X : TangleSkeleton} (T : Tangle X) (i : Fin X.circles) :
    T.planeVelocity i (2 * π) = T.planeVelocity i 0 := by
  rw [planeVelocity, planeVelocity, Circle.exp_two_pi, Circle.exp_zero]

/-- The turning of a circle of a tangle with a generic projection is a whole number of turns:
an integer multiple of `2πi`. -/
theorem IsGeneric.exists_int_turning_eq {X : TangleSkeleton} {T : Tangle X} (hT : T.IsGeneric)
    (i : Fin X.circles) : ∃ n : ℤ, T.turning i = n * (2 * π * Complex.I) := by
  have h : ContDiff ℝ ∞ (T.planeVelocity i) :=
    (contDiff_planeVelocity (fun _ => T) i ((T.circ_contDiff i).comp contDiff_snd)).comp
      (contDiff_const.prodMk contDiff_id (f := fun _ : ℝ => (0 : ℝ)))
  have h1 : ContDiff ℝ 1 (T.planeVelocity i) := h.of_le (by norm_cast)
  exact WindingIntegral.exists_int_integral_div_eq
    (fun t => (h1.differentiable one_ne_zero t).hasDerivAt) h1.continuous_deriv_one
    (hT.planeVelocity_ne_zero i) (T.planeVelocity_two_pi i)

/-- Between the circle and the limaçon with a loop the family passes a cusp, the first
Reidemeister move: for `u = 2 - √3`, where `2u / (1 + u²) = 1 / 2`, the velocity at the point
`-1` of the circle is `(0, -1/2, 0)`, the direction of the viewer, and the projection is not
generic. -/
theorem not_isGeneric_limaconLoop_cusp :
    (limaconLoop (2 - √3)).velocity (.inl ((0 : Fin 1), Circle.exp π)) = !₂[0, -1 / 2, 0] ∧
      ¬ (limaconLoop (2 - √3)).IsGeneric := by
  have hv : (limaconLoop (2 - √3)).velocity (.inl ((0 : Fin 1), Circle.exp π)) =
      !₂[0, -1 / 2, 0] := by
    refine (deriv_limaconLoop_circ _ _ _).trans ?_
    rw [coe_exp_re, coe_exp_im, limaconCoeff_two_sub_sqrt_three, Real.cos_pi, Real.sin_pi,
      limaconVelocity]
    norm_num
  refine ⟨hv, fun h => h.1 (.inl ((0 : Fin 1), Circle.exp π)) ?_⟩
  rw [hv]
  simp

end Tangle

/-! ### The circles of equivalent tangles -/

namespace Tangle

/-- The circles of two equivalent tangles form isotopic links: the rescaling of the box and the
isotopy both carry them through links. -/
theorem VerticalEquivalent.isotopic_circleLink {X : TangleSkeleton} {T T' : Tangle X}
    (h : T.VerticalEquivalent T') : T.circleLink.IsotopicB T'.circleLink := by
  obtain ⟨f, g, hf, hf', hg, hg', S, hS, H, h0, h1, -, hH, -⟩ := h
  refine (isotopic_circleLink_of_rescale hf hf' hg hg' hS).trans ?_
  rw [← h0, ← h1]
  exact isotopic_circleLink_of_family H hH

/-- Two linked circles and two unlinked circles in the same box, without end points and so
vertical near their end points, are not equivalent: an isotopy of tangles does not pass one
circle through the other. -/
theorem not_verticalEquivalent_hopfPair_unlinkPair :
    hopfPair.VerticalNearEnds ∧ unlinkPair.VerticalNearEnds ∧
      hopfPair.width = unlinkPair.width ∧ hopfPair.height = unlinkPair.height ∧
      ¬ hopfPair.VerticalEquivalent unlinkPair :=
  ⟨⟨1, one_pos, fun j => j.elim0⟩, ⟨1, one_pos, fun j => j.elim0⟩, rfl, rfl,
    fun h => not_isotopic_circleLink_hopfPair_unlinkPair h.isotopic_circleLink⟩

end Tangle

/-! ### Connected and disconnected morphisms -/

namespace OrientedTangleHom

open Set

/-- The tangles that represent one morphism are all connected or all disconnected: the relation
between tangles that defines the morphisms compares oriented images and tangles on one
skeleton, and a tangle is an embedding of its skeleton. -/
theorem isConnected_image_iff_of_mk_eq {s t : OrientedTangleObj} {X X' : TangleSkeleton}
    (T : Tangle X) (T' : Tangle X') (hT) (hT')
    (h : (Quot.mk _ ⟨⟨X, T⟩, hT⟩ : OrientedTangleHom s t) = Quot.mk _ ⟨⟨X', T'⟩, hT'⟩) :
    IsConnected T.image ↔ IsConnected T'.image := by
  have e : IsConnected T.image = IsConnected T'.image :=
    congrArg (Quot.lift (fun r => IsConnected r.1.2.image) (by
      rintro a b ⟨S, hS, -⟩
      exact propext (Tangle.isConnected_image_iff_of_orientedImage_eq hS)) :
      OrientedTangleHom s t → Prop) h
  exact e.to_iff

/-- Example: one round circle, with centre `(1, 0, 1)` and radius `1 / 2` in the horizontal
plane `z = 1`, as a morphism from the empty sequence to itself. -/
noncomputable def roundCircle : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩ :=
  Quot.mk _ ⟨⟨_, Tangle.unlinkFirst⟩, List.ofFn_zero, List.ofFn_zero, funext fun k => k.elim0,
    funext fun k => k.elim0, 1, one_pos, fun j => j.elim0⟩

/-- Example: two unlinked round circles, with centres `(1, 0, 1)` and `(5 / 2, 0, 1)` and radius
`1 / 2` in the horizontal plane `z = 1`, as a morphism from the empty sequence to itself. -/
noncomputable def circlePair : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩ :=
  Quot.mk _ ⟨⟨_, Tangle.unlinkPair⟩, List.ofFn_zero, List.ofFn_zero, funext fun k => k.elim0,
    funext fun k => k.elim0, 1, one_pos, fun j => j.elim0⟩

/-- Two non-empty tangles with the same end points, none, represent different morphisms of the
empty sequence: one round circle and two unlinked round circles in the same box, the first
connected and the second not. -/
theorem roundCircle_ne_circlePair : roundCircle ≠ circlePair := fun h =>
  Tangle.not_isConnected_image_unlinkPair
    ((isConnected_image_iff_of_mk_eq _ _ _ _ h).1 Tangle.isConnected_image_unlinkFirst)

/-- A tangle of one circle satisfies the conditions on the tangles of the morphisms from the
empty sequence to itself: it has no end points. -/
theorem ofCircles_one_mem (T : Tangle (TangleSkeleton.ofCircles 1)) :
    List.ofFn (TangleSkeleton.ofCircles 1).bottomSign = [] ∧
      List.ofFn (TangleSkeleton.ofCircles 1).topSign = [] ∧
        T.bottomX = (fun k => (k.val : ℝ) + 1) ∧ T.topX = (fun k => (k.val : ℝ) + 1) ∧
          T.VerticalNearEnds :=
  ⟨List.ofFn_zero, List.ofFn_zero, funext fun k => k.elim0, funext fun k => k.elim0, 1, one_pos,
    fun j => j.elim0⟩

/-- The ellipse of the vertical plane `y = 0` that represents the unknot has the oriented image
of the first of the tilted ellipses `t ↦ (1 - cos t / 2, -l sin t / 2, 1 + (1 - l) sin t / 2)`,
the one with `l = 0`. -/
theorem orientedImage_tiltedCircle_zero :
    (Tangle.tiltedCircle 0).orientedImage = TangleUnknotModel.unknotTangle.orientedImage := by
  rw [Tangle.orientedImage_tiltedCircle, TangleUnknotModel.orientedImage_unknotTangle,
    Real.smoothTransition.zero, Tangle.tiltCurve_zero]
  rfl

/-- The round circle of the horizontal plane `z = 1` and the ellipse of the vertical plane
`y = 0` represent the same morphism, the unknot: the circle tilts from one plane to the other
through the ellipses `t ↦ (1 - cos t / 2, -l sin t / 2, 1 + (1 - l) sin t / 2)`, an isotopy that
is not a rescaling of the box, and the last of them is the round circle run from the opposite
point. -/
theorem roundCircle_eq_unknotLink : roundCircle = TangleUnknotModel.unknotLink := by
  have e1 : TangleUnknotModel.unknotLink =
      Quot.mk _ ⟨⟨_, Tangle.tiltedCircle 1⟩, ofCircles_one_mem _⟩ :=
    Quot.sound ⟨Tangle.tiltedCircle 0, orientedImage_tiltedCircle_zero, _root_.id, _root_.id,
      contDiff_id, fun x => by simp, contDiff_id, fun x => by simp, Tangle.tiltedCircle 0,
      fun p => (Tangle.vec_apply_eq _).symm, Tangle.tiltedCircle, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl, (ofCircles_one_mem _).2.2.2.2⟩, Tangle.contDiff_tiltedCircle,
      fun j => j.elim0⟩
  have e2 : (Quot.mk _ ⟨⟨_, Tangle.tiltedCircle 1⟩, ofCircles_one_mem _⟩ :
      OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩) = roundCircle :=
    Quot.sound ⟨Tangle.unlinkFirst, Tangle.orientedImage_tiltedCircle_one.symm,
      (ofCircles_one_mem _).2.2.2.2.verticalEquivalent_self⟩
  exact (e1.trans e2).symm

/-- The unknot is not the morphism of two unlinked circles: every tangle that represents the
unknot is connected. -/
theorem unknotLink_ne_circlePair : TangleUnknotModel.unknotLink ≠ circlePair :=
  roundCircle_eq_unknotLink ▸ roundCircle_ne_circlePair

/-- The morphism of two unlinked circles is not the identity of the empty sequence, the class of
the empty tangle. -/
theorem circlePair_ne_id : circlePair ≠ OrientedTangleHom.id ⟨[], Even.zero⟩ := by
  intro h
  obtain ⟨hp, e⟩ : ∃ hp, OrientedTangleHom.id ⟨[], Even.zero⟩ =
      Quot.mk _ ⟨⟨_, Tangle.signedStrands [] 1 one_pos⟩, hp⟩ := ⟨_, rfl⟩
  have h0 := (orientedImage_eq_empty_iff_of_mk_eq (h.trans e)).2
    (Tangle.orientedImage_eq_empty _ rfl rfl)
  exact absurd (Tangle.eq_zero_of_orientedImage_eq_empty Tangle.unlinkPair h0).1 (by decide)

/-- There are two different morphisms from the empty sequence to itself other than its identity:
the unknot and two unlinked circles.  So the non-empty tangles without end points are not all
one morphism. -/
theorem exists_ne_ne_id_nil :
    ∃ f g : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩, f ≠ g ∧
      f ≠ OrientedTangleHom.id ⟨[], Even.zero⟩ ∧ g ≠ OrientedTangleHom.id ⟨[], Even.zero⟩ :=
  ⟨_, _, unknotLink_ne_circlePair, unknotLink_ne_id, circlePair_ne_id⟩

end OrientedTangleHom

/-! ### The cup, the cap and their composite -/

namespace TangleSkeleton

/-- Value: an arc that leaves the top face at its second point and returns to it at its first
point carries the signs `(1, -1)`: it points upwards where it ends and downwards where it
starts. -/
theorem topSign_topArc : List.ofFn TangleSkeleton.topArc.topSign = [1, -1] := by
  decide

end TangleSkeleton

namespace Tangle

/-- Example: the cap, the arc `s ↦ (3/2 - b (cos (π s)) / 2, 0, sin (π s) / 2)` with `b` an odd
smooth step equal to `±1` near `±1`, is vertical near its end points `(1, 0, 0)` and
`(2, 0, 0)`. -/
theorem verticalNearEnds_cap : Tangle.cap.VerticalNearEnds :=
  ⟨1 / 3, by norm_num, fun _ _ hs => Tangle.deriv_capArc_near_ends hs⟩

/-- Example: the cup, the arc `s ↦ (3/2 + b (cos (π s)) / 2, 0, 1 - sin (π s) / 2)`, is vertical
near its end points `(2, 0, 1)` and `(1, 0, 1)`. -/
theorem verticalNearEnds_cup : Tangle.cup.VerticalNearEnds :=
  ⟨1 / 3, by norm_num, fun _ _ hs => Tangle.deriv_cupArc_near_ends hs⟩

end Tangle

namespace OrientedTangleHom

open Set

/-- Example: the cup, a morphism from the empty sequence to `{1, -1}`: one arc that leaves the
top face at `(2, 0, 1)`, pointing downwards, and returns to it at `(1, 0, 1)`, pointing
upwards. -/
noncomputable def cup : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[1, -1], by decide⟩ :=
  Quot.mk _ ⟨⟨_, Tangle.cup⟩, List.ofFn_zero, TangleSkeleton.topSign_topArc,
    funext fun k => k.elim0, rfl, Tangle.verticalNearEnds_cup⟩

/-- Example: the cap, a morphism from `{1, -1}` to the empty sequence: one arc that leaves the
bottom face at `(1, 0, 0)`, pointing upwards, and returns to it at `(2, 0, 0)`, pointing
downwards. -/
noncomputable def cap : OrientedTangleHom ⟨[1, -1], by decide⟩ ⟨[], Even.zero⟩ :=
  Quot.mk _ ⟨⟨_, Tangle.cap⟩, TangleSkeleton.bottomSign_bottomArc, List.ofFn_zero, rfl,
    funext fun k => k.elim0, Tangle.verticalNearEnds_cap⟩

/-- The closed curve made of the cap on the cup represents the round circle: the closed curves
`t ↦ (3/2 - b (cos t) / 2, 0, 1 + sin t / 2)`, where `b` runs from the identity to the step of
the cap and the cup, join it to an ellipse of the plane `y = 0`, the unknot moved by `1 / 2` to
the right. -/
theorem mk_stadium_eq_roundCircle (h) :
    Quot.mk _ ⟨⟨_, Tangle.stadium 1⟩, h⟩ = roundCircle := by
  have e : TangleUnknotModel.unknotLink = Quot.mk _ ⟨⟨_, Tangle.stadium 1⟩, h⟩ :=
    Quot.sound ⟨Tangle.tiltedCircle 0, orientedImage_tiltedCircle_zero, fun x => x + 1 / 2,
      _root_.id, contDiff_id.add contDiff_const, fun x => by simp, contDiff_id,
      fun x => by simp, Tangle.stadium 0, Tangle.stadium_zero_toFun, Tangle.stadium, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl, (ofCircles_one_mem _).2.2.2.2⟩, Tangle.contDiff_stadium,
      fun j => j.elim0⟩
  exact e.symm.trans roundCircle_eq_unknotLink.symm

/-- Example: the composite of the cup with the cap is the round circle.  Neither factor is an
identity: the cap, raised by the height of the cup, and the cup are the two halves of a closed
curve, which is isotopic to a round circle. -/
theorem isComp_cup_cap : IsComp cup cap roundCircle :=
  ⟨_, _, ⟨⟨_, Tangle.stadium 1⟩, ofCircles_one_mem _⟩, rfl, rfl, mk_stadium_eq_roundCircle _,
    Tangle.cap_isStack⟩

/-- Example: the composite of the cup with the cap is the unknot. -/
theorem isComp_cup_cap_unknotLink : IsComp cup cap TangleUnknotModel.unknotLink :=
  roundCircle_eq_unknotLink ▸ isComp_cup_cap

/-- Non-example: the identity of the empty sequence, the class of the empty tangle, is not a
composite of the cup with the cap: the arc of the cup is a part of every stack on it. -/
theorem not_isComp_cup_cap_id : ¬ IsComp cup cap (OrientedTangleHom.id ⟨[], Even.zero⟩) := by
  rintro ⟨F, G, H, hF, -, hH, -, -, -, hst⟩
  obtain ⟨hp, e⟩ : ∃ hp, OrientedTangleHom.id ⟨[], Even.zero⟩ =
      Quot.mk _ ⟨⟨_, Tangle.signedStrands [] 1 one_pos⟩, hp⟩ := ⟨_, rfl⟩
  have hH0 := (orientedImage_eq_empty_iff_of_mk_eq (hH.trans e)).2
    (Tangle.orientedImage_eq_empty _ rfl rfl)
  rw [hst] at hH0
  have hc0 := (orientedImage_eq_empty_iff_of_mk_eq hF).1 (union_empty_iff.1 hH0).2
  exact absurd (Tangle.eq_zero_of_orientedImage_eq_empty Tangle.cup hc0).2 (by decide)

/-- Every tangle that represents a composite of the cup with the cap is connected: the tangles
of the cup and of the cap are connected, and in a stack the first bottom end point of the upper
one is the first top end point of the lower one. -/
theorem isConnected_image_of_isComp_cup_cap {X : TangleSkeleton} (T : Tangle X) (hT)
    (h : IsComp cup cap (Quot.mk _ ⟨⟨X, T⟩, hT⟩)) : IsConnected T.image := by
  obtain ⟨⟨⟨XF, F⟩, hF'⟩, ⟨⟨XG, G⟩, hG'⟩, ⟨⟨XH, H⟩, hH'⟩, hF, hG, hH, hst⟩ := h
  have hFc : IsConnected F.image := (isConnected_image_iff_of_mk_eq _ _ _ _ hF).2
    (Tangle.cup.isConnected_image_iff.2
      (TangleSkeleton.connectedSpace_point_of_arcs_eq_one rfl rfl))
  have hGc : IsConnected G.image := (isConnected_image_iff_of_mk_eq _ _ _ _ hG).2
    (Tangle.cap.isConnected_image_iff.2
      (TangleSkeleton.connectedSpace_point_of_arcs_eq_one rfl rfl))
  have hb : 0 < XG.bottom := by
    have h2 := congrArg List.length hG'.1
    rw [List.length_ofFn] at h2
    exact h2 ▸ Nat.succ_pos 1
  have ht : 0 < XF.top := by
    have h2 := congrArg List.length hF'.2.1
    rw [List.length_ofFn] at h2
    exact h2 ▸ Nat.succ_pos 1
  have hk : G.bottomX ⟨0, hb⟩ = F.topX ⟨0, ht⟩ := by
    rw [hG'.2.2.1, hF'.2.2.2.1]
  exact (isConnected_image_iff_of_mk_eq _ _ _ _ hH).1
    (hst.isConnected_image hGc hFc ⟨0, hb⟩ ⟨0, ht⟩ hk)

/-- Non-example: two unlinked circles are not a composite of the cup with the cap. -/
theorem not_isComp_cup_cap_circlePair : ¬ IsComp cup cap circlePair := fun h =>
  Tangle.not_isConnected_image_unlinkPair (isConnected_image_of_isComp_cup_cap _ _ h)

end OrientedTangleHom

/-! ### Linked and unlinked circles as morphisms -/

namespace Tangle

/-- The total linking of the circles of a tangle: the sum of the Gauss linking integrals of the
ordered pairs of distinct circles, which is `4π` times the linking number for each pair. -/
noncomputable def linkingSum {X : TangleSkeleton} (T : Tangle X) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else Knot.linkingIntegral (T.circleLink i) (T.circleLink j)

end Tangle

namespace OrientedTangleHom

open Set

/-- The tangles of the morphisms from the empty sequence to itself have no arcs. -/
theorem arcs_eq_zero_of_ofFn_eq_nil {X : TangleSkeleton} (hb : List.ofFn X.bottomSign = [])
    (ht : List.ofFn X.topSign = []) : X.arcs = 0 := by
  have h1 := X.two_mul_arcs
  have h2 : X.top = 0 := by simpa using congrArg List.length ht
  have h3 : X.bottom = 0 := by simpa using congrArg List.length hb
  omega

/-- The total linking of a morphism from the empty sequence to itself: the total linking of the
circles of the tangles that represent it. The tangles of one oriented image have the same total
linking because their circles differ by changes of parameter, and equivalent tangles because
their circles form isotopic links. -/
noncomputable def linking : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩ → ℝ :=
  Quot.lift (fun r => r.1.2.linkingSum) (by
    rintro a b ⟨S, hS, hSb⟩
    exact (Tangle.sum_linkingIntegral_eq_of_orientedImage_eq
      (arcs_eq_zero_of_ofFn_eq_nil b.2.1 b.2.2.1) (arcs_eq_zero_of_ofFn_eq_nil a.2.1 a.2.2.1)
      hS).symm.trans (Tangle.sum_linkingIntegral_eq_of_isotopic hSb.isotopic_circleLink))

/-- **The total linking of the circles is an invariant of the morphisms from the empty sequence
to itself**: it is the total linking of every tangle that represents the morphism, on any
skeleton. -/
theorem linking_mk {X : TangleSkeleton} (T : Tangle X) (hT) :
    linking (Quot.mk _ ⟨⟨X, T⟩, hT⟩) = T.linkingSum :=
  rfl

/-- Example: two linked round circles, the circle with centre `(1, 0, 1)` and radius `1 / 2` in
the horizontal plane `z = 1` and the circle with centre `(3 / 2, 0, 1)` and radius `1 / 2` in
the vertical plane `y = 0`, as a morphism from the empty sequence to itself. -/
noncomputable def hopfCircles : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩ :=
  Quot.mk _ ⟨⟨_, Tangle.hopfPair⟩, List.ofFn_zero, List.ofFn_zero, funext fun k => k.elim0,
    funext fun k => k.elim0, 1, one_pos, fun j => j.elim0⟩

/-- The total linking of two linked circles is `-8π`, that of two unlinked circles and that of
one round circle are `0`. -/
theorem linking_hopfCircles_circlePair_roundCircle :
    linking hopfCircles = -(8 * Real.pi) ∧ linking circlePair = 0 ∧ linking roundCircle = 0 :=
  ⟨Tangle.sum_linkingIntegral_hopfPair, Tangle.sum_linkingIntegral_unlinkPair, by
    show (∑ i : Fin 1, ∑ j : Fin 1, if i = j then (0 : ℝ) else Knot.linkingIntegral
      (Tangle.unlinkFirst.circleLink i) (Tangle.unlinkFirst.circleLink j)) = 0
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      if_pos (Subsingleton.elim i j)⟩

/-- **Two linked circles and two unlinked circles are different morphisms** of the empty
sequence, although they are tangles on one skeleton, in one box, both disconnected: the
morphisms are the tangles up to isotopy, not up to the shape of the skeleton. -/
theorem hopfCircles_ne_circlePair : hopfCircles ≠ circlePair := fun h => by
  have e := congrArg linking h
  rw [linking_hopfCircles_circlePair_roundCircle.1,
    linking_hopfCircles_circlePair_roundCircle.2.1] at e
  linarith [Real.pi_pos]

/-- **The total linking is additive under composition**: the composite of two morphisms of the
empty sequence has the sum of their total linkings, because the two tangles of a stack lie on
the two sides of a horizontal plane. -/
theorem IsComp.linking_add {f g h : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩}
    (hc : IsComp f g h) : linking h = linking f + linking g := by
  obtain ⟨F, G, H, rfl, rfl, rfl, hst⟩ := hc
  exact (Tangle.IsStack.sum_linkingIntegral hst (arcs_eq_zero_of_ofFn_eq_nil G.2.1 G.2.2.1)
    (arcs_eq_zero_of_ofFn_eq_nil F.2.1 F.2.2.1)
    (arcs_eq_zero_of_ofFn_eq_nil H.2.1 H.2.2.1)).trans (add_comm _ _)

/-- Two linked circles are not a composite of two round circles: a composite of two round
circles has the total linking `0`. -/
theorem not_isComp_roundCircle_roundCircle_hopfCircles :
    ¬ IsComp roundCircle roundCircle hopfCircles := fun h => by
  have e := h.linking_add
  rw [linking_hopfCircles_circlePair_roundCircle.1,
    linking_hopfCircles_circlePair_roundCircle.2.2] at e
  linarith [Real.pi_pos]

end OrientedTangleHom

/-! ### The order of the end points and the direction at the end points -/

namespace Tangle

open Set

/-- **The order of all the end points along the `x`-axis is an invariant of equivalence**: an
upper end point lies to the left of a lower end point in one tangle exactly when it does in
every equivalent tangle, and likewise to the right. One increasing map rescales the upper and
the lower end points alike, and the family of the equivalence does not move them. -/
theorem VerticalEquivalent.topX_lt_bottomX_iff {X : TangleSkeleton} {T T' : Tangle X}
    (h : T.VerticalEquivalent T') (k : Fin X.top) (l : Fin X.bottom) :
    (T.topX k < T.bottomX l ↔ T'.topX k < T'.bottomX l) ∧
      (T.bottomX l < T.topX k ↔ T'.bottomX l < T'.topX k) := by
  obtain ⟨f, g, -, hf', -, -, S, hS, H, -, h1, hH, -, -⟩ := h
  have hmono : StrictMono f := strictMono_of_deriv_pos hf'
  have key : ∀ (j : Fin X.arcs) (b : Bool), S.arc j (if b then 1 else 0) 0 =
      f (T.arc j (if b then 1 else 0) 0) := by
    intro j b
    have e := congrArg (· 0) (hS (Sum.inr (j, if b then 1 else 0)))
    have c : (((if b then 1 else 0 : unitInterval) : unitInterval) : ℝ) = if b then 1 else 0 := by
      cases b <;> simp
    have e' : S.arc j ((if b then 1 else 0 : unitInterval) : ℝ) 0 =
        f (T.arc j ((if b then 1 else 0 : unitInterval) : ℝ) 0) := e
    rwa [c] at e'
  have ht : T'.topX k = f (T.topX k) := by
    obtain ⟨⟨j, b⟩, hjb⟩ : ∃ q, X.ends q = Sum.inl k :=
      ⟨X.ends.symm (Sum.inl k), X.ends.apply_symm_apply _⟩
    have e := key j b
    rw [S.arc_end j b, T.arc_end j b, hjb] at e
    rw [← h1, (hH 1).2.2.1]
    exact e
  have hb : T'.bottomX l = f (T.bottomX l) := by
    obtain ⟨⟨j, b⟩, hjb⟩ : ∃ q, X.ends q = Sum.inr l :=
      ⟨X.ends.symm (Sum.inr l), X.ends.apply_symm_apply _⟩
    have e := key j b
    rw [S.arc_end j b, T.arc_end j b, hjb] at e
    rw [← h1, (hH 1).2.2.2.1]
    exact e
  rw [ht, hb]
  exact ⟨hmono.lt_iff_lt.symm, hmono.lt_iff_lt.symm⟩

/-- **The sign of a lower end point is the direction of the tangle there**, for every tangle:
the third coordinate of the velocity at the end of the arc that lies at the `k`-th lower end
point, times the sign of this end point, is not negative. So the arc does not point downwards
at a lower end point of sign `1`, and it does not point upwards at one of sign `-1`. -/
theorem bottomSign_mul_velocity_nonneg {X : TangleSkeleton} (T : Tangle X) (k : Fin X.bottom) :
    0 ≤ ((X.bottomSign k : ℤ) : ℝ) * T.velocity (.inr ((X.ends.symm (.inr k)).1,
      if (X.ends.symm (.inr k)).2 then 1 else 0)) 2 := by
  obtain ⟨⟨j, b⟩, hjb⟩ : ∃ q, X.ends.symm (.inr k) = q := ⟨_, rfl⟩
  have hd := T.deriv_arc_apply_two_bottom j b (k := k) (by rw [← hjb, Equiv.apply_symm_apply])
  unfold TangleSkeleton.bottomSign
  rw [hjb]
  cases b <;> simpa [velocity] using hd

/-- **The sign of an upper end point is the direction of the tangle there**, for every tangle:
the third coordinate of the velocity at the end of the arc that lies at the `k`-th upper end
point, times the sign of this end point, is not negative. -/
theorem topSign_mul_velocity_nonneg {X : TangleSkeleton} (T : Tangle X) (k : Fin X.top) :
    0 ≤ ((X.topSign k : ℤ) : ℝ) * T.velocity (.inr ((X.ends.symm (.inl k)).1,
      if (X.ends.symm (.inl k)).2 then 1 else 0)) 2 := by
  obtain ⟨⟨j, b⟩, hjb⟩ : ∃ q, X.ends.symm (.inl k) = q := ⟨_, rfl⟩
  have hd := T.deriv_arc_apply_two_top j b (k := k) (by rw [← hjb, Equiv.apply_symm_apply])
  unfold TangleSkeleton.topSign
  rw [hjb]
  cases b <;> simpa [velocity] using hd

/-- At an end of an arc of a tangle that is vertical near its end points the velocity is
vertical and does not vanish: its third coordinate is not zero. -/
theorem VerticalNearEnds.velocity_apply_two_ne_zero {X : TangleSkeleton} {T : Tangle X}
    (hT : T.VerticalNearEnds) (j : Fin X.arcs) (b : Bool) :
    T.velocity (.inr (j, if b then 1 else 0)) 2 ≠ 0 := by
  obtain ⟨ε, hε, hv⟩ := hT
  have hmem : (((if b then 1 else 0 : unitInterval) : unitInterval) : ℝ) ∈
      Icc 0 ε ∪ Icc (1 - ε) 1 := by
    cases b
    · exact Or.inl ⟨by simp, by simpa using hε.le⟩
    · exact Or.inr ⟨by simp [hε.le], by simp⟩
  intro h0
  refine T.arc_deriv_ne_zero j _ (if b then 1 else 0 : unitInterval).2 ?_
  ext i
  fin_cases i
  · exact (hv j _ hmem).1
  · exact (hv j _ hmem).2
  · exact h0

/-- In a tangle that is vertical near its end points the arc points upwards at the end points
of sign `1` and downwards at those of sign `-1`, on the bottom face and on the top face: the
third coordinate of the velocity there, times the sign, is positive. -/
theorem VerticalNearEnds.sign_mul_velocity_pos {X : TangleSkeleton} {T : Tangle X}
    (hT : T.VerticalNearEnds) :
    (∀ k : Fin X.bottom, 0 < ((X.bottomSign k : ℤ) : ℝ) * T.velocity
      (.inr ((X.ends.symm (.inr k)).1, if (X.ends.symm (.inr k)).2 then 1 else 0)) 2) ∧
    ∀ k : Fin X.top, 0 < ((X.topSign k : ℤ) : ℝ) * T.velocity
      (.inr ((X.ends.symm (.inl k)).1, if (X.ends.symm (.inl k)).2 then 1 else 0)) 2 :=
  ⟨fun k => lt_of_le_of_ne (T.bottomSign_mul_velocity_nonneg k) (Ne.symm (mul_ne_zero
      (Int.cast_ne_zero.2 (Units.ne_zero _)) (hT.velocity_apply_two_ne_zero _ _))),
    fun k => lt_of_le_of_ne (T.topSign_mul_velocity_nonneg k) (Ne.symm (mul_ne_zero
      (Int.cast_ne_zero.2 (Units.ne_zero _)) (hT.velocity_apply_two_ne_zero _ _)))⟩

end Tangle

/-! ### Composites of the morphisms of the empty sequence -/

namespace OrientedTangleHom

open Set

/-- The number of circles of a morphism from the empty sequence to itself: the number of circles
of the tangles that represent it. The tangles of one oriented image have equally many circles,
and equivalent tangles have one skeleton. -/
def circles : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩ → ℕ :=
  Quot.lift (fun r => r.1.1.circles) (by
    rintro a b ⟨S, hS, -⟩
    obtain ⟨σ, -⟩ := Tangle.exists_reparam_of_orientedImage_eq
      (arcs_eq_zero_of_ofFn_eq_nil b.2.1 b.2.2.1) (arcs_eq_zero_of_ofFn_eq_nil a.2.1 a.2.2.1) hS
    exact (Fin.equiv_iff_eq.1 ⟨σ⟩).symm)

/-- **The number of circles is an invariant of the morphisms from the empty sequence to
itself**: it is the number of circles of every tangle that represents the morphism. -/
theorem circles_mk {X : TangleSkeleton} (T : Tangle X) (hT) :
    circles (Quot.mk _ ⟨⟨X, T⟩, hT⟩) = X.circles :=
  rfl

/-- Two linked circles and two unlinked circles are morphisms with two circles, the round
circle has one and the identity of the empty sequence none. -/
theorem circles_hopfCircles_circlePair_roundCircle_id :
    circles hopfCircles = 2 ∧ circles circlePair = 2 ∧ circles roundCircle = 1 ∧
      circles (OrientedTangleHom.id ⟨[], Even.zero⟩) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The number of circles is additive under composition**: the composite of two morphisms of
the empty sequence has the circles of both. -/
theorem IsComp.circles_add {f g h : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩}
    (hc : IsComp f g h) : circles h = circles f + circles g := by
  obtain ⟨F, G, H, rfl, rfl, rfl, hst⟩ := hc
  exact (Tangle.IsStack.circles_eq hst (arcs_eq_zero_of_ofFn_eq_nil G.2.1 G.2.2.1)
    (arcs_eq_zero_of_ofFn_eq_nil F.2.1 F.2.2.1)
    (arcs_eq_zero_of_ofFn_eq_nil H.2.1 H.2.2.1)).trans (add_comm _ _)

/-- A morphism of the empty sequence with at most one circle has the total linking `0`. -/
theorem linking_eq_zero_of_circles_le_one
    {f : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩} (h : circles f ≤ 1) :
    linking f = 0 := by
  induction f using Quot.ind with
  | mk r =>
    have hs : Subsingleton (Fin r.1.1.circles) := Fin.subsingleton_iff_le_one.2 h
    show (∑ i : Fin r.1.1.circles, ∑ j : Fin r.1.1.circles, if i = j then (0 : ℝ) else
      Knot.linkingIntegral (r.1.2.circleLink i) (r.1.2.circleLink j)) = 0
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      if_pos (Subsingleton.elim i j)

/-- **Every two composable morphisms have exactly one composite**: it does not depend on the
tangles that are stacked. -/
theorem existsUnique_isComp {s t u : OrientedTangleObj} (f : OrientedTangleHom s t)
    (g : OrientedTangleHom t u) : ∃! h, IsComp f g h :=
  (exists_isComp f g).imp fun _ hc => ⟨hc, fun _ hc' => hc'.unique hc⟩

/-- **Composition is associative.** -/
theorem isComp_assoc {s t u v : OrientedTangleObj} {f : OrientedTangleHom s t}
    {g : OrientedTangleHom t u} {k : OrientedTangleHom u v} {fg : OrientedTangleHom s u}
    {gk : OrientedTangleHom t v} (h₁ : IsComp f g fg) (h₂ : IsComp g k gk)
    (h : OrientedTangleHom s v) : IsComp fg k h ↔ IsComp f gk h := by
  obtain ⟨x, hx⟩ := exists_isComp fg k
  obtain ⟨y, hy⟩ := exists_isComp f gk
  obtain rfl := h₁.assoc hx h₂ hy
  exact ⟨fun h' => h'.unique hx ▸ hy, fun h' => h'.unique hy ▸ hx⟩

/-- **The vertical strands are the identities of composition.** -/
theorem isComp_id_left_and_right {s t : OrientedTangleObj} (f : OrientedTangleHom s t) :
    IsComp (OrientedTangleHom.id s) f f ∧ IsComp f (OrientedTangleHom.id t) f := by
  have hI : ∀ s : OrientedTangleObj, ∀ q ∈ (Tangle.signedStrands s.signs 1 one_pos).orientedImage,
      q.2 0 = 0 ∧ q.2 1 = 0 := by
    intro s q hq
    rw [Tangle.orientedImage_signedStrands] at hq
    obtain ⟨k, z, -, rfl⟩ := mem_iUnion.1 hq
    exact ⟨rfl, rfl⟩
  exact ⟨isComp_left_of_vertical _ (hI s) f, isComp_right_of_vertical _ (hI t) f⟩

/-- **Two different morphisms of the empty sequence, neither of which is a composite of the
other with a third**: one round circle and two linked circles. A composite of two linked
circles has more than one circle, and a morphism that a round circle completes to two linked
circles would be one circle, which links nothing. -/
theorem exists_ne_not_isComp_nil :
    ∃ f g : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩, f ≠ g ∧
      (∀ h, ¬ IsComp f h g) ∧ ∀ h, ¬ IsComp g h f := by
  refine ⟨roundCircle, hopfCircles, fun e => ?_, fun h hc => ?_, fun h hc => ?_⟩
  · have e' := congrArg circles e
    rw [circles_hopfCircles_circlePair_roundCircle_id.1,
      circles_hopfCircles_circlePair_roundCircle_id.2.2.1] at e'
    exact absurd e' (by decide)
  · have e1 := hc.circles_add
    have e2 := hc.linking_add
    rw [circles_hopfCircles_circlePair_roundCircle_id.1,
      circles_hopfCircles_circlePair_roundCircle_id.2.2.1] at e1
    rw [linking_hopfCircles_circlePair_roundCircle.1,
      linking_hopfCircles_circlePair_roundCircle.2.2,
      linking_eq_zero_of_circles_le_one (by omega)] at e2
    linarith [Real.pi_pos]
  · have e1 := hc.circles_add
    rw [circles_hopfCircles_circlePair_roundCircle_id.1,
      circles_hopfCircles_circlePair_roundCircle_id.2.2.1] at e1
    omega

end OrientedTangleHom

/-! ### Tangles in the plane of the picture -/

namespace Tangle

open Set

/-- **A tangle that lies in the plane of the picture has a generic projection**: when the
coordinate `y` vanishes on the tangle, the projection is injective, so that there is no double
point at all, and the velocity lies in the plane, so that its projection does not vanish. -/
theorem isGeneric_of_apply_one_eq_zero {X : TangleSkeleton} {T : Tangle X}
    (h : ∀ p, T.toFun p 1 = 0) : T.IsGeneric := by
  have hinj : ∀ p q, T.projection p = T.projection q → p = q := by
    intro p q hpq
    refine T.injective ?_
    ext k
    fin_cases k
    · exact congrArg Prod.fst hpq
    · exact (h p).trans (h q).symm
    · exact congrArg Prod.snd hpq
  refine ⟨fun p hp => T.velocity_ne_zero p ?_, fun p q r hpq _ => .inl (hinj p q hpq),
    fun p q hne hpq => absurd (hinj p q hpq) hne⟩
  have h1 : T.velocity p 1 = 0 := by
    rcases p with ⟨i, z⟩ | ⟨j, s⟩
    · have hd : HasDerivAt (fun t : ℝ => T.circ i (z * Circle.exp t) 1)
          (deriv (fun t : ℝ => T.circ i (z * Circle.exp t)) 0 1) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
          (differentiableAt_of_deriv_ne_zero (T.deriv_circ_mul_exp_ne_zero i z)).hasDerivAt
      have hz : (fun t : ℝ => T.circ i (z * Circle.exp t) 1) = fun _ => 0 :=
        funext fun t => h (.inl (i, z * Circle.exp t))
      rw [hz] at hd
      exact hd.unique (hasDerivAt_const 0 0)
    · have hd := T.hasDerivAt_arc_apply j 1 s
      have hw : HasDerivWithinAt (fun s => T.arc j s 1) 0 (Icc 0 1) s :=
        (hasDerivWithinAt_const (s : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ)).congr
          (fun t ht => h (.inr (j, ⟨t, ht⟩))) (h (.inr (j, s)))
      exact (uniqueDiffOn_Icc zero_lt_one (s : ℝ) s.2).eq_deriv _ hd.hasDerivWithinAt hw
  ext k
  fin_cases k
  · exact congrArg Prod.fst hp
  · exact h1
  · exact congrArg Prod.snd hp

/-- The cup and the cap (Figure 14) have generic projections: each is one arc in the plane of
the picture. -/
theorem isGeneric_cup_cap : cup.IsGeneric ∧ cap.IsGeneric := by
  constructor <;> refine isGeneric_of_apply_one_eq_zero ?_
  · rintro (⟨i, _⟩ | ⟨j, s⟩)
    · exact i.elim0
    · show cupArc s 1 = 0
      simp [cupArc]
  · rintro (⟨i, _⟩ | ⟨j, s⟩)
    · exact i.elim0
    · show capArc s 1 = 0
      simp [capArc]

/-- The tangle of Figure 12, two vertical strands and an arch in the plane of the picture, has
a generic projection. -/
theorem isGeneric_figure12Tangle : figure12Tangle.2.IsGeneric := by
  refine isGeneric_of_apply_one_eq_zero ?_
  rintro (⟨i, _⟩ | ⟨j, s⟩)
  · exact i.elim0
  · change Fin 3 at j
    show figure12Arc 1 1 0 0 0 j s 1 = 0
    fin_cases j <;> simp [figure12Arc]

end Tangle

/-! ### A second Reidemeister move is not an isotopy of diagrams -/

namespace Tangle

open Set
open scoped ContDiff

/-- The velocity along the strands `s ↦ (1, 0, s)` and
`s ↦ (2 - 16/3 sin² u · s (1 - s), s (1 - s), s)`, the strands `k = 0, 1` of `dippedStrands u`:
it is `(0, 0, 1)` on the first and `(- 16/3 sin² u · (1 - 2 s), 1 - 2 s, 1)` on the second. -/
theorem velocity_dippedTangle (u : ℝ) (k : Fin 2) (s : unitInterval) :
    (dippedTangle u).toFun (.inr (k, s)) =
        !₂[((k : ℕ) : ℝ) + 1 - 16 / 3 * Real.sin u ^ 2 * ((k : ℕ) : ℝ) * ((s : ℝ) * (1 - s)),
          ((k : ℕ) : ℝ) * ((s : ℝ) * (1 - s)), s] ∧
      (dippedTangle u).velocity (.inr (k, s)) =
        !₂[-(16 / 3 * Real.sin u ^ 2 * ((k : ℕ) : ℝ) * (1 - 2 * (s : ℝ))),
          ((k : ℕ) : ℝ) * (1 - 2 * (s : ℝ)), 1] :=
  ⟨rfl, deriv_dippedTangle_arc u k s⟩

/-- Two points of the strands `s ↦ (1, 0, s)` and
`s ↦ (2 - 16/3 sin² u · s (1 - s), s (1 - s), s)` have one projection exactly when they have one
parameter `s` and are equal or `16/3 sin² u · s (1 - s) = 1`: the two pictures do not meet for
`u = 0`, and they meet at `(1, 1/4)` and at `(1, 3/4)` for `u = π/2`. -/
theorem projection_dippedTangle_eq_iff (u : ℝ) (k l : Fin 2) (s t : unitInterval) :
    (dippedTangle u).projection (.inr (k, s)) =
        (dippedTangle u).projection (.inr (l, t)) ↔
      s = t ∧ (k = l ∨ 16 / 3 * Real.sin u ^ 2 * ((s : ℝ) * (1 - s)) = 1) :=
  Prod.ext_iff.trans (dippedTangle_picture_eq_iff u k l s t)

/-- The strands `s ↦ (1, 0, s)` and `s ↦ (2 - 16/3 sin² u · s (1 - s), s (1 - s), s)` have a
generic projection exactly when `sin² u ≠ 3/4`: for `sin² u = 3/4` the two pictures touch at
`(1, 1/2)`, for smaller values they are disjoint, and for larger ones they cross twice. -/
theorem isGeneric_dippedTangle_iff (u : ℝ) :
    (dippedTangle u).IsGeneric ↔ Real.sin u ^ 2 ≠ 3 / 4 := by
  constructor
  · intro h hu
    refine h.2.2 (.inr ((0 : Fin 2), half)) (.inr ((1 : Fin 2), half)) ?_ ?_ ?_
    · exact fun e => zero_ne_one (congrArg (fun q : Fin 2 × unitInterval => (q.1 : ℕ))
        (Sum.inr_injective e))
    · refine (projection_dippedTangle_eq_iff u 0 1 half half).2 ⟨rfl, .inr ?_⟩
      rw [hu]
      norm_num [half]
    · rw [(velocity_dippedTangle u 0 half).2, (velocity_dippedTangle u 1 half).2]
      simp [half]
  · intro hu
    refine ⟨fun p hp => ?_, fun p q r hpq hpr => ?_, fun p q hne hpq => ?_⟩
    · obtain ⟨k, s, rfl⟩ := dippedTangle_exists_eq_inr p
      have h2 : (dippedTangle u).velocity (.inr (k, s)) 2 = 0 := congrArg Prod.snd hp
      rw [(velocity_dippedTangle u k s).2] at h2
      exact one_ne_zero h2
    · obtain ⟨k, s, rfl⟩ := dippedTangle_exists_eq_inr p
      obtain ⟨l, t, rfl⟩ := dippedTangle_exists_eq_inr q
      obtain ⟨m, r, rfl⟩ := dippedTangle_exists_eq_inr r
      obtain ⟨rfl, -⟩ := (projection_dippedTangle_eq_iff u k l s t).1 hpq
      obtain ⟨rfl, -⟩ := (projection_dippedTangle_eq_iff u k m s r).1 hpr
      have hk := k.isLt
      have hl := l.isLt
      have hm := m.isLt
      by_cases h1 : k = l
      · exact .inl (by rw [h1])
      by_cases h2 : k = m
      · exact .inr (.inl (by rw [h2]))
      have h3 : l = m := Fin.ext (by
        have := Fin.val_ne_of_ne h1
        have := Fin.val_ne_of_ne h2
        omega)
      exact .inr (.inr (by rw [h3]))
    · obtain ⟨k, s, rfl⟩ := dippedTangle_exists_eq_inr p
      obtain ⟨l, t, rfl⟩ := dippedTangle_exists_eq_inr q
      obtain ⟨rfl, hkl⟩ := (projection_dippedTangle_eq_iff u k l s t).1 hpq
      have hkl' : k ≠ l := fun e => hne (by rw [e])
      have hc := hkl.resolve_left hkl'
      rw [(velocity_dippedTangle u k s).2, (velocity_dippedTangle u l s).2]
      show -(16 / 3 * Real.sin u ^ 2 * ((k : ℕ) : ℝ) * (1 - 2 * (s : ℝ))) * 1 -
        1 * -(16 / 3 * Real.sin u ^ 2 * ((l : ℕ) : ℝ) * (1 - 2 * (s : ℝ))) ≠ 0
      have hkl'' : ((l : ℕ) : ℝ) - (k : ℕ) ≠ 0 := fun e =>
        hkl' (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 e).symm))
      have hs : 1 - 2 * (s : ℝ) ≠ 0 := fun e => hu (by
        have e' : (s : ℝ) = 1 / 2 := by linarith
        rw [e'] at hc
        linarith)
      have hsin : 16 / 3 * Real.sin u ^ 2 ≠ 0 := fun e => by
        rw [e, zero_mul] at hc
        exact zero_ne_one hc
      intro e
      exact mul_ne_zero (mul_ne_zero hsin hkl'') hs (by linear_combination e)

end Tangle

/-! ### A third Reidemeister move is not an isotopy of diagrams -/

namespace Tangle

open Set
open scoped ContDiff

/-- The velocity along the strands `s ↦ (1 + 2 s, s (1 - s), s)`,
`s ↦ (2 + 3/2 sin u · s (1 - s), 0, s)` and `s ↦ (3 - 2 s, - s (1 - s), s)`, the strands
`k = 0, 1, 2` of `bowedTripleTangle u`: it is `(2, 1 - 2 s, 1)` on the first,
`(3/2 sin u · (1 - 2 s), 0, 1)` on the second and `(-2, - (1 - 2 s), 1)` on the third. -/
theorem velocity_bowedTripleTangle (u : ℝ) (k : Fin 3) (s : unitInterval) :
    (bowedTripleTangle u).toFun (.inr (k, s)) =
        !₂[((k : ℕ) : ℝ) + 1 + 2 * (1 - ((k : ℕ) : ℝ)) * (s : ℝ) +
            3 / 2 * Real.sin u * (((k : ℕ) : ℝ) * (2 - ((k : ℕ) : ℝ))) * ((s : ℝ) * (1 - s)),
          (1 - ((k : ℕ) : ℝ)) * ((s : ℝ) * (1 - s)), s] ∧
      (bowedTripleTangle u).velocity (.inr (k, s)) =
        !₂[2 * (1 - ((k : ℕ) : ℝ)) +
            3 / 2 * Real.sin u * (((k : ℕ) : ℝ) * (2 - ((k : ℕ) : ℝ))) * (1 - 2 * (s : ℝ)),
          (1 - ((k : ℕ) : ℝ)) * (1 - 2 * (s : ℝ)), 1] :=
  ⟨rfl, deriv_bowedTripleTangle_arc u k s⟩

/-- Two points of the three strands of `bowedTripleTangle u` have one projection exactly when
they have one parameter `s` and are equal or lie on the strands `k ≠ l` with
`1 - 2 s + 3/2 sin u · (2 - k - l) · s (1 - s) = 0`: the first and the third picture cross at
`s = 1/2`, and the middle one crosses them there exactly when `sin u = 0`. -/
theorem projection_bowedTripleTangle_eq_iff (u : ℝ) (k l : Fin 3) (s t : unitInterval) :
    (bowedTripleTangle u).projection (.inr (k, s)) =
        (bowedTripleTangle u).projection (.inr (l, t)) ↔
      s = t ∧ (k = l ∨ 1 - 2 * (s : ℝ) +
        3 / 2 * Real.sin u * (2 - ((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * ((s : ℝ) * (1 - s)) = 0) :=
  Prod.ext_iff.trans (bowedTripleTangle_picture_eq_iff u k l s t)

/-- The three strands `s ↦ (1 + 2 s, s (1 - s), s)`, `s ↦ (2 + 3/2 sin u · s (1 - s), 0, s)` and
`s ↦ (3 - 2 s, - s (1 - s), s)` have a generic projection exactly when `sin u ≠ 0`: for
`sin u = 0` the three pictures pass through `(2, 1/2)`; otherwise the picture of the middle
strand passes to the right or to the left of the crossing of the other two, the two diagrams
of a triple point. -/
theorem isGeneric_bowedTripleTangle_iff (u : ℝ) :
    (bowedTripleTangle u).IsGeneric ↔ Real.sin u ≠ 0 := by
  constructor
  · intro h hu
    have e : ∀ k l : Fin 3, (bowedTripleTangle u).projection (.inr (k, half)) =
        (bowedTripleTangle u).projection (.inr (l, half)) := fun k l =>
      (projection_bowedTripleTangle_eq_iff u k l half half).2 ⟨rfl, .inr (by
        rw [hu]
        norm_num [half])⟩
    rcases h.2.1 (.inr ((0 : Fin 3), half)) (.inr ((1 : Fin 3), half))
      (.inr ((2 : Fin 3), half)) (e 0 1) (e 0 2) with e' | e' | e' <;>
    exact absurd (congrArg (fun q : Fin 3 × unitInterval => (q.1 : ℕ)) (Sum.inr_injective e'))
      (by decide)
  · intro hu
    refine ⟨fun p hp => ?_, fun p q r hpq hpr => ?_, fun p q hne hpq => ?_⟩
    · obtain ⟨k, s, rfl⟩ := bowedTripleTangle_exists_eq_inr p
      have h2 : (bowedTripleTangle u).velocity (.inr (k, s)) 2 = 0 := congrArg Prod.snd hp
      rw [(velocity_bowedTripleTangle u k s).2] at h2
      exact one_ne_zero h2
    · obtain ⟨k, s, rfl⟩ := bowedTripleTangle_exists_eq_inr p
      obtain ⟨l, t, rfl⟩ := bowedTripleTangle_exists_eq_inr q
      obtain ⟨m, r, rfl⟩ := bowedTripleTangle_exists_eq_inr r
      obtain ⟨rfl, hkl⟩ := (projection_bowedTripleTangle_eq_iff u k l s t).1 hpq
      obtain ⟨rfl, hkm⟩ := (projection_bowedTripleTangle_eq_iff u k m s r).1 hpr
      by_cases h1 : k = l
      · exact .inl (by rw [h1])
      by_cases h2 : k = m
      · exact .inr (.inl (by rw [h2]))
      by_cases h3 : l = m
      · exact .inr (.inr (by rw [h3]))
      exfalso
      have e1 := hkl.resolve_left h1
      have e2 := hkm.resolve_left h2
      have hml : ((m : ℕ) : ℝ) - (l : ℕ) ≠ 0 := fun e =>
        h3 (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 e).symm))
      have hq : 3 / 2 * Real.sin u * (((m : ℕ) : ℝ) - (l : ℕ)) * ((s : ℝ) * (1 - s)) = 0 := by
        linear_combination e1 - e2
      have hq0 : (s : ℝ) * (1 - s) = 0 :=
        (mul_eq_zero.1 hq).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hu) hml)
      rw [hq0, mul_zero, add_zero] at e1
      have hs : (s : ℝ) = 1 / 2 := by linarith
      rw [hs] at hq0
      norm_num at hq0
    · obtain ⟨k, s, rfl⟩ := bowedTripleTangle_exists_eq_inr p
      obtain ⟨l, t, rfl⟩ := bowedTripleTangle_exists_eq_inr q
      obtain ⟨rfl, hkl⟩ := (projection_bowedTripleTangle_eq_iff u k l s t).1 hpq
      have hkl' : k ≠ l := fun e => hne (by rw [e])
      exact bowedTripleTangle_transverse u hkl' s (hkl.resolve_left hkl')

end Tangle

/-! ### The plane diagrams of the cup, of the cap and of the two diagrams of a triple point -/

namespace Tangle

open Set

/-- The plane diagram of a tangle in the plane of the picture marks no point. -/
theorem planeDiagram_snd_eq_empty_of_apply_one_eq_zero {X : TangleSkeleton} {T : Tangle X}
    (h : ∀ p, T.toFun p 1 = 0) : T.planeDiagram.2 = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨q, -, -, hlt⟩ := hp
  rw [h p, h q] at hlt
  exact lt_irrefl _ hlt

/-- The plane diagrams of the cup and of the cap (Figure 14): the pictures are the arcs
`s ↦ (3/2 + b (cos (π s)) / 2, 1 - sin (π s) / 2)` and
`s ↦ (3/2 - b (cos (π s)) / 2, sin (π s) / 2)` with `b = Real.oddStep`, and no point is marked,
as the pictures have no double point. -/
theorem planeDiagram_cup_cap :
    (∀ (j : Fin TangleSkeleton.topArc.arcs) (s : unitInterval),
        cup.planeDiagram.1 (.inr (j, s)) =
          (3 / 2 + Real.oddStep (Real.cos (Real.pi * s)) / 2, 1 - Real.sin (Real.pi * s) / 2)) ∧
      cup.planeDiagram.2 = ∅ ∧
      (∀ (j : Fin TangleSkeleton.bottomArc.arcs) (s : unitInterval),
        cap.planeDiagram.1 (.inr (j, s)) =
          (3 / 2 - Real.oddStep (Real.cos (Real.pi * s)) / 2, Real.sin (Real.pi * s) / 2)) ∧
      cap.planeDiagram.2 = ∅ := by
  refine ⟨fun j s => ?_, planeDiagram_snd_eq_empty_of_apply_one_eq_zero ?_, fun j s => ?_,
    planeDiagram_snd_eq_empty_of_apply_one_eq_zero ?_⟩
  · show (cupArc s 0, cupArc s 2) = _
    simp [cupArc]
  · rintro (⟨i, _⟩ | ⟨j, s⟩)
    · exact i.elim0
    · show cupArc s 1 = 0
      simp [cupArc]
  · show (capArc s 0, capArc s 2) = _
    simp [capArc]
  · rintro (⟨i, _⟩ | ⟨j, s⟩)
    · exact i.elim0
    · show capArc s 1 = 0
      simp [capArc]

/-- The points that the plane diagram of the three strands `s ↦ (1 + 2 s, s (1 - s), s)`,
`s ↦ (2 + 3/2 sin u · s (1 - s), 0, s)` and `s ↦ (3 - 2 s, - s (1 - s), s)` marks: the point at
`s` of the strand `k` is marked exactly when the picture of a strand `l < k` passes through its
picture, that is, when `1 - 2 s + 3/2 sin u · (2 - k - l) · s (1 - s) = 0`; a strand has a
smaller coordinate `y` than the strands before it. -/
theorem mem_planeDiagram_bowedTripleTangle_iff (u : ℝ) (k : Fin 3) (s : unitInterval) :
    (Sum.inr (k, s) : (TangleSkeleton.permStrands (Fin.revPerm : Equiv.Perm (Fin 3))).Point) ∈
        (bowedTripleTangle u).planeDiagram.2 ↔
      ∃ l : Fin 3, l < k ∧ 1 - 2 * (s : ℝ) +
        3 / 2 * Real.sin u * (2 - ((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * ((s : ℝ) * (1 - s)) = 0 := by
  constructor
  · rintro ⟨q, -, hq, hlt⟩
    obtain ⟨l, t, rfl⟩ := bowedTripleTangle_exists_eq_inr q
    obtain ⟨rfl, hkl⟩ := (projection_bowedTripleTangle_eq_iff u l k t s).1 hq
    have hlt' : (1 - ((k : ℕ) : ℝ)) * ((t : ℝ) * (1 - t)) <
        (1 - ((l : ℕ) : ℝ)) * ((t : ℝ) * (1 - t)) := hlt
    have hq0 : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)
    have hlk : ((l : ℕ) : ℝ) < ((k : ℕ) : ℝ) := by nlinarith
    refine ⟨l, Nat.cast_lt.1 hlk, ?_⟩
    rcases hkl with rfl | h
    · exact absurd hlk (lt_irrefl _)
    · linear_combination h
  · rintro ⟨l, hlk, h⟩
    have hq0 : 0 ≤ (s : ℝ) * (1 - s) := mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)
    have hq1 : (s : ℝ) * (1 - s) ≠ 0 := by
      intro e
      rw [e, mul_zero, add_zero] at h
      have hs : (s : ℝ) = 1 / 2 := by linarith
      rw [hs] at e
      norm_num at e
    have hlk' : ((l : ℕ) : ℝ) < ((k : ℕ) : ℝ) := Nat.cast_lt.2 hlk
    refine ⟨.inr (l, s), fun e => hlk.ne (congrArg Prod.fst (Sum.inr_injective e)),
      (projection_bowedTripleTangle_eq_iff u l k s s).2 ⟨rfl, .inr (by linear_combination h)⟩, ?_⟩
    show (1 - ((k : ℕ) : ℝ)) * ((s : ℝ) * (1 - s)) < (1 - ((l : ℕ) : ℝ)) * ((s : ℝ) * (1 - s))
    nlinarith [lt_of_le_of_ne hq0 hq1.symm]

/-- **The plane diagrams of the two diagrams of a triple point.** For `u = π/2` the picture of
the middle strand passes to the right of the crossing of the other two, and the diagram marks
the middle strand at `s = 2/3`, under the first, and the third strand at `s = 1/2`, under the
first, and at `s = 1/3`, under the middle one. For `u = -π/2` it passes to the left, and the
diagram marks the middle strand at `s = 1/3` and the third strand at `s = 1/2` and at
`s = 2/3`. -/
theorem planeDiagram_bowedTripleTangle (k : Fin 3) (s : unitInterval) :
    ((Sum.inr (k, s) : (TangleSkeleton.permStrands (Fin.revPerm : Equiv.Perm (Fin 3))).Point) ∈
        (bowedTripleTangle (Real.pi / 2)).planeDiagram.2 ↔
      k = 1 ∧ (s : ℝ) = 2 / 3 ∨ k = 2 ∧ ((s : ℝ) = 1 / 2 ∨ (s : ℝ) = 1 / 3)) ∧
    ((Sum.inr (k, s) : (TangleSkeleton.permStrands (Fin.revPerm : Equiv.Perm (Fin 3))).Point) ∈
        (bowedTripleTangle (-(Real.pi / 2))).planeDiagram.2 ↔
      k = 1 ∧ (s : ℝ) = 1 / 3 ∨ k = 2 ∧ ((s : ℝ) = 1 / 2 ∨ (s : ℝ) = 2 / 3)) := by
  have key : ∀ k l : Fin 3, l < k → k = 1 ∧ l = 0 ∨ k = 2 ∧ l = 0 ∨ k = 2 ∧ l = 1 := by decide
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  rw [mem_planeDiagram_bowedTripleTangle_iff, mem_planeDiagram_bowedTripleTangle_iff,
    Real.sin_neg, Real.sin_pi_div_two]
  constructor
  · constructor
    · rintro ⟨l, hlk, h⟩
      rcases key k l hlk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
          Nat.cast_ofNat] at h
      · have h' : ((s : ℝ) - 2 / 3) * ((s : ℝ) + 1) = 0 := by linear_combination (-2 / 3) * h
        rcases mul_eq_zero.1 h' with e | e
        · exact .inl ⟨rfl, by linarith⟩
        · linarith
      · exact .inr ⟨rfl, .inl (by linear_combination (-1 / 2) * h)⟩
      · have h' : ((s : ℝ) - 1 / 3) * ((s : ℝ) - 2) = 0 := by linear_combination (2 / 3) * h
        rcases mul_eq_zero.1 h' with e | e
        · exact .inr ⟨rfl, .inr (by linarith)⟩
        · linarith
    · rintro (⟨rfl, hs⟩ | ⟨rfl, hs | hs⟩)
      · exact ⟨0, by decide, by rw [hs]; norm_num⟩
      · exact ⟨0, by decide, by rw [hs]; norm_num⟩
      · exact ⟨1, by decide, by rw [hs]; norm_num⟩
  · constructor
    · rintro ⟨l, hlk, h⟩
      rcases key k l hlk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
          Nat.cast_ofNat] at h
      · have h' : ((s : ℝ) - 1 / 3) * ((s : ℝ) - 2) = 0 := by linear_combination (2 / 3) * h
        rcases mul_eq_zero.1 h' with e | e
        · exact .inl ⟨rfl, by linarith⟩
        · linarith
      · exact .inr ⟨rfl, .inl (by linear_combination (-1 / 2) * h)⟩
      · have h' : ((s : ℝ) - 2 / 3) * ((s : ℝ) + 1) = 0 := by linear_combination (-2 / 3) * h
        rcases mul_eq_zero.1 h' with e | e
        · exact .inr ⟨rfl, .inr (by linarith)⟩
        · linarith
    · rintro (⟨rfl, hs⟩ | ⟨rfl, hs | hs⟩)
      · exact ⟨0, by decide, by rw [hs]; norm_num⟩
      · exact ⟨0, by decide, by rw [hs]; norm_num⟩
      · exact ⟨1, by decide, by rw [hs]; norm_num⟩

/-- The two diagrams of a triple point have different plane diagrams: the point at `s = 2/3` of
the middle strand is marked in the first and not in the second. -/
theorem planeDiagram_bowedTripleTangle_ne :
    (bowedTripleTangle (Real.pi / 2)).planeDiagram ≠
      (bowedTripleTangle (-(Real.pi / 2))).planeDiagram := by
  intro e
  have h23 : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := (planeDiagram_bowedTripleTangle 1 ⟨2 / 3, h23⟩).1.2 (.inl ⟨rfl, rfl⟩)
  rw [e] at h1
  rcases (planeDiagram_bowedTripleTangle 1 ⟨2 / 3, h23⟩).2.1 h1 with ⟨-, h⟩ | ⟨h, -⟩
  · norm_num at h
  · exact absurd (congrArg Fin.val h) (by decide)

end Tangle

/-! ### Isotopies of diagrams move the tangle behind its picture and carry the crossing data -/

namespace Tangle

open Set
open scoped ContDiff

/-- Rescaling a tangle with a generic projection in the direction of the viewer gives a tangle
with a generic projection: the picture is the same. -/
theorem IsGeneric.scaleY {X : TangleSkeleton} {T : Tangle X} (hT : T.IsGeneric) (c : ℝ)
    (hc : c ≠ 0) (hc1 : |c| ≤ 1) : (T.scaleY c hc hc1).IsGeneric := by
  have hv : ∀ p, (T.scaleY c hc hc1).velocity p = yScale c (T.velocity p) := by
    rintro (⟨i, z⟩ | ⟨j, s⟩)
    · exact deriv_yScale_comp c
        (differentiableAt_of_deriv_ne_zero (T.deriv_circ_mul_exp_ne_zero i z))
    · exact T.scaleY_velocity_inr c hc hc1 j s
  have hp : (T.scaleY c hc hc1).projection = T.projection := projection_scaleY T c hc hc1
  refine ⟨fun p => ?_, ?_, fun p q hne hpq => ?_⟩
  · rw [hv, yScale_apply_zero, yScale_apply_two]
    exact hT.1 p
  · rw [hp]
    exact hT.2.1
  · rw [hv, hv, yScale_apply_zero, yScale_apply_two, yScale_apply_zero, yScale_apply_two]
    rw [hp] at hpq
    exact hT.2.2 p q hne hpq

end Tangle

/-! ### Isotopy of diagrams is a relation between plane diagrams -/

namespace Tangle

open Set
open scoped ContDiff

end Tangle

/-! ### The two diagrams of a triple point among vertical strands -/

namespace Tangle

open Set
open scoped ContDiff

/-- The strands of `triplePointTangle m i hi u`: of `m` strands, the strands `i`, `i + 1` and
`i + 2` (numbered from `0`) are `s ↦ (i + 1 + 2 s, s (1 - s), s)`,
`s ↦ (i + 2 + 3/2 sin u · s (1 - s), 0, s)` and `s ↦ (i + 3 - 2 s, - s (1 - s), s)`, and every
other strand `k` is the vertical segment `s ↦ (k + 1, 0, s)`. -/
theorem toFun_triplePointTangle {m i : ℕ} (hi : i + 3 ≤ m) (u : ℝ) (s : unitInterval) :
    (triplePointTangle m i hi u).toFun (.inr ((⟨i, by omega⟩ : Fin m), s)) =
        !₂[(i : ℝ) + 1 + 2 * s, (s : ℝ) * (1 - s), s] ∧
      (triplePointTangle m i hi u).toFun (.inr ((⟨i + 1, by omega⟩ : Fin m), s)) =
        !₂[(i : ℝ) + 2 + 3 / 2 * Real.sin u * ((s : ℝ) * (1 - s)), 0, s] ∧
      (triplePointTangle m i hi u).toFun (.inr ((⟨i + 2, by omega⟩ : Fin m), s)) =
        !₂[(i : ℝ) + 3 - 2 * s, -((s : ℝ) * (1 - s)), s] ∧
      ∀ k : Fin m, ¬ (i ≤ (k : ℕ) ∧ (k : ℕ) < i + 3) →
        (triplePointTangle m i hi u).toFun (.inr (k, s)) = !₂[((k : ℕ) : ℝ) + 1, 0, s] := by
  have h0 : i ≤ i ∧ i < i + 3 := ⟨le_rfl, by omega⟩
  have h1 : i ≤ i + 1 ∧ i + 1 < i + 3 := ⟨by omega, by omega⟩
  have h2 : i ≤ i + 2 ∧ i + 2 < i + 3 := ⟨by omega, by omega⟩
  refine ⟨?_, ?_, ?_, fun k hk => ?_⟩
  · show !₂[tripleX i (Real.sin u) i s, tripleY i i s, (s : ℝ)] = _
    rw [show tripleX i (Real.sin u) i s = (i : ℝ) + 1 + 2 * s by
        rw [tripleX_of_mem h0]
        ring,
      show tripleY i i s = (s : ℝ) * (1 - s) by
        rw [tripleY_of_mem h0]
        ring]
  · show !₂[tripleX i (Real.sin u) (i + 1) s, tripleY i (i + 1) s, (s : ℝ)] = _
    rw [show tripleX i (Real.sin u) (i + 1) s =
          (i : ℝ) + 2 + 3 / 2 * Real.sin u * ((s : ℝ) * (1 - s)) by
        rw [tripleX_of_mem h1]
        push_cast
        ring,
      show tripleY i (i + 1) s = 0 by
        rw [tripleY_of_mem h1]
        push_cast
        ring]
  · show !₂[tripleX i (Real.sin u) (i + 2) s, tripleY i (i + 2) s, (s : ℝ)] = _
    rw [show tripleX i (Real.sin u) (i + 2) s = (i : ℝ) + 3 - 2 * s by
        rw [tripleX_of_mem h2]
        push_cast
        ring,
      show tripleY i (i + 2) s = -((s : ℝ) * (1 - s)) by
        rw [tripleY_of_mem h2]
        push_cast
        ring]
  · rw [triplePointTangle_toFun, tripleX_of_notMem hk, tripleY_of_notMem hk]

/-- For three strands, `triplePointTangle 3 0` has the strands of `bowedTripleTangle`. -/
theorem toFun_triplePointTangle_three (u : ℝ) (k : Fin 3) (s : unitInterval) :
    (triplePointTangle 3 0 le_rfl u).toFun (.inr (k, s)) =
      (bowedTripleTangle u).toFun (.inr (k, s)) := by
  have hk : 0 ≤ (k : ℕ) ∧ (k : ℕ) < 0 + 3 := ⟨Nat.zero_le _, by omega⟩
  rw [triplePointTangle_toFun, (velocity_bowedTripleTangle u k s).1,
    show tripleX 0 (Real.sin u) k s = ((k : ℕ) : ℝ) + 1 + 2 * (1 - ((k : ℕ) : ℝ)) * (s : ℝ) +
        3 / 2 * Real.sin u * (((k : ℕ) : ℝ) * (2 - ((k : ℕ) : ℝ))) * ((s : ℝ) * (1 - s)) by
      rw [tripleX_of_mem hk]
      push_cast
      ring,
    show tripleY 0 k s = (1 - ((k : ℕ) : ℝ)) * ((s : ℝ) * (1 - s)) by
      rw [tripleY_of_mem hk]
      push_cast
      ring]

/-- Two points of the strands of `triplePointTangle m i hi u` have one projection exactly when
they have one parameter `s` and are equal or lie on two of the strands `i`, `i + 1`, `i + 2`,
say `k ≠ l`, with `1 - 2 s + 3/2 sin u · (2 - (k - i) - (l - i)) · s (1 - s) = 0`: the pictures
of the vertical strands meet no other picture. -/
theorem projection_triplePointTangle_eq_iff {m i : ℕ} (hi : i + 3 ≤ m) (u : ℝ) (k l : Fin m)
    (s t : unitInterval) :
    (triplePointTangle m i hi u).projection (.inr (k, s)) =
        (triplePointTangle m i hi u).projection (.inr (l, t)) ↔
      s = t ∧ (k = l ∨ ((i ≤ (k : ℕ) ∧ (k : ℕ) < i + 3) ∧ (i ≤ (l : ℕ) ∧ (l : ℕ) < i + 3) ∧
        1 - 2 * (s : ℝ) + 3 / 2 * Real.sin u *
          (2 - (((k : ℕ) : ℝ) - i) - (((l : ℕ) : ℝ) - i)) * ((s : ℝ) * (1 - s)) = 0)) :=
  Prod.ext_iff.trans (triplePointTangle_picture_eq_iff hi u k l s t)

/-- **The two diagrams of a triple point among `m` strands.** The tangle
`triplePointTangle m i hi u` has a generic projection exactly when `sin u ≠ 0`: for `sin u = 0`
the pictures of the strands `i`, `i + 1`, `i + 2` pass through `(i + 2, 1/2)`; otherwise the
picture of the middle strand passes to the right or to the left of the crossing of the other
two. -/
theorem isGeneric_triplePointTangle_iff {m i : ℕ} (hi : i + 3 ≤ m) (u : ℝ) :
    (triplePointTangle m i hi u).IsGeneric ↔ Real.sin u ≠ 0 := by
  constructor
  · intro h hu
    have e : ∀ a b : Fin 3, (triplePointTangle m i hi u).projection
          (.inr ((⟨i + a, by omega⟩ : Fin m), half)) =
        (triplePointTangle m i hi u).projection
          (.inr ((⟨i + b, by omega⟩ : Fin m), half)) := fun a b =>
      (projection_triplePointTangle_eq_iff hi u _ _ half half).2 ⟨rfl, .inr
        ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left a.isLt i⟩,
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left b.isLt i⟩, by
            rw [hu]
            norm_num [half]⟩⟩
    rcases h.2.1 _ _ _ (e 0 1) (e 0 2) with e' | e' | e' <;>
    exact absurd (congrArg (fun q : Fin m × unitInterval => (q.1 : ℕ)) (Sum.inr_injective e'))
      (by simp)
  · intro hu
    refine ⟨fun p hp => ?_, fun p q r hpq hpr => ?_, fun p q hne hpq => ?_⟩
    · obtain ⟨k, s, rfl⟩ := triplePointTangle_exists_eq_inr hi p
      have h2 : deriv ((triplePointTangle m i hi u).arc k) s 2 = 0 := congrArg Prod.snd hp
      rw [deriv_triplePointTangle_arc] at h2
      exact one_ne_zero h2
    · obtain ⟨k, s, rfl⟩ := triplePointTangle_exists_eq_inr hi p
      obtain ⟨l, t, rfl⟩ := triplePointTangle_exists_eq_inr hi q
      obtain ⟨n, r, rfl⟩ := triplePointTangle_exists_eq_inr hi r
      obtain ⟨rfl, hkl⟩ := (projection_triplePointTangle_eq_iff hi u k l s t).1 hpq
      obtain ⟨rfl, hkn⟩ := (projection_triplePointTangle_eq_iff hi u k n s r).1 hpr
      by_cases h1 : k = l
      · exact .inl (by rw [h1])
      by_cases h2 : k = n
      · exact .inr (.inl (by rw [h2]))
      by_cases h3 : l = n
      · exact .inr (.inr (by rw [h3]))
      exfalso
      have e1 := (hkl.resolve_left h1).2.2
      have e2 := (hkn.resolve_left h2).2.2
      have hnl : ((n : ℕ) : ℝ) - (l : ℕ) ≠ 0 := fun e =>
        h3 (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 e).symm))
      have hq : 3 / 2 * Real.sin u * (((n : ℕ) : ℝ) - (l : ℕ)) * ((s : ℝ) * (1 - s)) = 0 := by
        linear_combination e1 - e2
      have hq0 : (s : ℝ) * (1 - s) = 0 :=
        (mul_eq_zero.1 hq).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hu) hnl)
      rw [hq0, mul_zero, add_zero] at e1
      have hs : (s : ℝ) = 1 / 2 := by linarith
      rw [hs] at hq0
      norm_num at hq0
    · obtain ⟨k, s, rfl⟩ := triplePointTangle_exists_eq_inr hi p
      obtain ⟨l, t, rfl⟩ := triplePointTangle_exists_eq_inr hi q
      obtain ⟨rfl, hkl⟩ := (projection_triplePointTangle_eq_iff hi u k l s t).1 hpq
      have hkl' : k ≠ l := fun e => hne (by rw [e])
      obtain ⟨hk, hl, h⟩ := hkl.resolve_left hkl'
      exact triplePointTangle_transverse hi u hkl' hk hl s h

end Tangle

/-! ### The velocity along the cup, the cap and the strands of a triple point -/

namespace Tangle

open Set
open scoped ContDiff

/-- The velocity along the cup `s ↦ (3/2 + b (cos (π s)) / 2, 0, 1 - sin (π s) / 2)` and along
the cap `s ↦ (3/2 - b (cos (π s)) / 2, 0, sin (π s) / 2)`: it has no component in the direction
of `y`, the component `- π cos (π s) / 2` on the cup and `π cos (π s) / 2` on the cap in the
direction of `z`, and no component in the direction of `x` on the first and on the last third
of the arc. -/
theorem velocity_cup_cap (s : unitInterval) (j : Fin TangleSkeleton.topArc.arcs)
    (j' : Fin TangleSkeleton.bottomArc.arcs) :
    (cup.velocity (.inr (j, s)) 1 = 0 ∧
        cup.velocity (.inr (j, s)) 2 = -(Real.pi * Real.cos (Real.pi * s)) / 2 ∧
        ((s : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (s : ℝ) → cup.velocity (.inr (j, s)) 0 = 0)) ∧
      (cap.velocity (.inr (j', s)) 1 = 0 ∧
        cap.velocity (.inr (j', s)) 2 = Real.pi * Real.cos (Real.pi * s) / 2 ∧
        ((s : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (s : ℝ) → cap.velocity (.inr (j', s)) 0 = 0)) := by
  have hcup : cup.velocity (.inr (j, s)) = deriv cupArc s := rfl
  have hcap : cap.velocity (.inr (j', s)) = deriv capArc s := rfl
  have dcup : DifferentiableAt ℝ cupArc s := (contDiff_cupArc.differentiable (by simp)) s
  have dcap : DifferentiableAt ℝ capArc s := (contDiff_capArc.differentiable (by simp)) s
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi s := by
    simpa using (hasDerivAt_id' (s : ℝ)).const_mul Real.pi
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
      (Real.cos (Real.pi * s) * Real.pi) s := (Real.hasDerivAt_sin (Real.pi * s)).comp (s : ℝ) h1
  have hs' : (s : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (s : ℝ) →
      (s : ℝ) ∈ Icc (0 : ℝ) (1 / 3) ∪ Icc (1 - 1 / 3) 1 := by
    rintro (h | h)
    · exact .inl ⟨s.2.1, h⟩
    · exact .inr ⟨by linarith, s.2.2⟩
  rw [hcup, hcap]
  refine ⟨⟨?_, ?_, fun h => (deriv_cupArc_near_ends (hs' h)).1⟩, ?_, ?_,
    fun h => (deriv_capArc_near_ends (hs' h)).1⟩
  · rw [deriv_apply_eq_deriv dcup 1, show (fun t => cupArc t 1) = fun _ => (0 : ℝ) from
      funext fun t => by simp [cupArc]]
    exact deriv_const (s : ℝ) 0
  · rw [deriv_apply_eq_deriv dcup 2, show (fun t => cupArc t 2) =
      fun t => 1 - Real.sin (Real.pi * t) / 2 from funext fun t => by simp [cupArc]]
    exact ((h2.div_const 2).const_sub 1).deriv.trans (by ring)
  · rw [deriv_apply_eq_deriv dcap 1, show (fun t => capArc t 1) = fun _ => (0 : ℝ) from
      funext fun t => by simp [capArc]]
    exact deriv_const (s : ℝ) 0
  · rw [deriv_apply_eq_deriv dcap 2, show (fun t => capArc t 2) =
      fun t => Real.sin (Real.pi * t) / 2 from funext fun t => by simp [capArc]]
    exact (h2.div_const 2).deriv.trans (by ring)

/-- The velocity along the strands of `triplePointTangle m i hi u`: `(2, 1 - 2 s, 1)` on the
strand `i`, `(3/2 sin u · (1 - 2 s), 0, 1)` on the strand `i + 1`, `(-2, - (1 - 2 s), 1)` on
the strand `i + 2`, and `(0, 0, 1)` on the vertical strands. -/
theorem velocity_triplePointTangle {m i : ℕ} (hi : i + 3 ≤ m) (u : ℝ) (s : unitInterval) :
    (triplePointTangle m i hi u).velocity (.inr ((⟨i, by omega⟩ : Fin m), s)) =
        !₂[2, 1 - 2 * (s : ℝ), 1] ∧
      (triplePointTangle m i hi u).velocity (.inr ((⟨i + 1, by omega⟩ : Fin m), s)) =
        !₂[3 / 2 * Real.sin u * (1 - 2 * (s : ℝ)), 0, 1] ∧
      (triplePointTangle m i hi u).velocity (.inr ((⟨i + 2, by omega⟩ : Fin m), s)) =
        !₂[-2, -(1 - 2 * (s : ℝ)), 1] ∧
      ∀ k : Fin m, ¬ (i ≤ (k : ℕ) ∧ (k : ℕ) < i + 3) →
        (triplePointTangle m i hi u).velocity (.inr (k, s)) = !₂[0, 0, 1] := by
  have key : ∀ (k : Fin m) (a : ℝ), i ≤ (k : ℕ) ∧ (k : ℕ) < i + 3 → ((k : ℕ) : ℝ) - i = a →
      ∀ A B : ℝ, A = 2 * (1 - a) + 3 / 2 * Real.sin u * (a * (2 - a)) * (1 - 2 * (s : ℝ)) →
        B = (1 - a) * (1 - 2 * (s : ℝ)) →
        (triplePointTangle m i hi u).velocity (.inr (k, s)) = !₂[A, B, 1] := by
    intro k a hk ha A B hA hB
    show deriv ((triplePointTangle m i hi u).arc k) s = _
    rw [deriv_triplePointTangle_arc, if_pos hk, if_pos hk, ha, hA, hB]
  refine ⟨key _ 0 ⟨le_rfl, Nat.lt_add_of_pos_right (by norm_num)⟩ (by simp) _ _ (by ring)
      (by ring),
    key _ 1 ⟨Nat.le_add_right i 1, Nat.add_lt_add_left (by norm_num) i⟩ (by simp) _ _ (by ring)
      (by ring),
    key _ 2 ⟨Nat.le_add_right i 2, Nat.add_lt_add_left (by norm_num) i⟩ (by simp) _ _ (by ring)
      (by ring), fun k hk => ?_⟩
  show deriv ((triplePointTangle m i hi u).arc k) s = _
  rw [deriv_triplePointTangle_arc, if_neg hk, if_neg hk]

end Tangle

/-! ### An isotopy of diagrams does not fix the width of the box -/

namespace Tangle

open Set

end Tangle

/-! ### Elementary tangles -/

namespace TangleGenerator

open Set

/-- The model arcs of an elementary tangle have, counted with both ends, as many end points as
the two faces together, they end at the points `(k + 1 / 2, 0, 0)` of the bottom face and
`(k + 1 / 2, 0, 1)` of the top face, and each of these points is the end of an arc. -/
theorem endPoints_arcs (g : TangleGenerator) :
    2 * g.arcs.length = g.bottom + g.top ∧
      (∀ f ∈ g.arcs, ∀ e : Bool,
        (∃ k < g.bottom, f (if e then 1 else 0) = !₂[(k : ℝ) + 1 / 2, 0, 0]) ∨
          ∃ k < g.top, f (if e then 1 else 0) = !₂[(k : ℝ) + 1 / 2, 0, 1]) ∧
      (∀ k < g.bottom, ∃ f ∈ g.arcs, ∃ e : Bool,
        f (if e then 1 else 0) = !₂[(k : ℝ) + 1 / 2, 0, 0]) ∧
      ∀ k < g.top, ∃ f ∈ g.arcs, ∃ e : Bool,
        f (if e then 1 else 0) = !₂[(k : ℝ) + 1 / 2, 0, 1] := by
  have h0 : Real.smoothTransition (2 * 0 - 1 / 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h1 : Real.smoothTransition (2 * 1 - 1 / 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  cases g <;> simp only [bottom, top, arcs, List.length_cons, List.length_nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left,
    Bool.forall_bool, Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, Nat.forall_lt_succ_right,
    Nat.exists_lt_succ_right, Nat.not_lt_zero, IsEmpty.forall_iff, forall_const, false_and,
    exists_false, or_false, false_or, h0, h1] <;>
    norm_num

/-- The elementary tangles are one column wide for `id` and two for the others, and every end
point lies inside the box. -/
theorem width_values :
    TangleGenerator.id.width = 1 ∧ pos.width = 2 ∧ neg.width = 2 ∧ TangleGenerator.max.width = 2 ∧
      TangleGenerator.min.width = 2 := by
  simp [width, bottom, top]

/-- In the separating case `σ₂ ∈ B₃`, one strand stands to the left of the crossing and none to
the right: the word has three end points on each face and fills a box of width `3`. -/
theorem padded_sigma_two_of_three :
    pos.padded 1 0 = [(TangleGenerator.id, false), (pos, false)] ∧
      ((pos.padded 1 0).map fun g => g.1.bottom).sum = 3 ∧
      ((pos.padded 1 0).map fun g => g.1.top).sum = 3 ∧
      ((pos.padded 1 0).map fun g => g.1.width).sum = 3 := by
  simp [padded, width, bottom, top]
  norm_num

/-- In `pos` the strand from the left bottom end point to the right top end point passes over the
other one, seen from the side of negative `y`; in `neg` it passes under. -/
theorem arcs_crossing :
    (∃ a b, pos.arcs = [a, b] ∧ a 0 = !₂[1 / 2, 0, 0] ∧ a 1 = !₂[3 / 2, 0, 1] ∧
      a (1 / 2) 0 = b (1 / 2) 0 ∧ a (1 / 2) 2 = b (1 / 2) 2 ∧ a (1 / 2) 1 < b (1 / 2) 1) ∧
    ∃ a b, neg.arcs = [a, b] ∧ a 0 = !₂[1 / 2, 0, 0] ∧ a 1 = !₂[3 / 2, 0, 1] ∧
      a (1 / 2) 0 = b (1 / 2) 0 ∧ a (1 / 2) 2 = b (1 / 2) 2 ∧ b (1 / 2) 1 < a (1 / 2) 1 := by
  have h0 : Real.smoothTransition (2 * 0 - 1 / 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h1 : Real.smoothTransition (2 * 1 - 1 / 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hh : Real.smoothTransition (2 * (1 / 2) - 1 / 2) = 1 / 2 := by
    rw [show (2 : ℝ) * (1 / 2) - 1 / 2 = 1 / 2 by norm_num]
    exact TangleUnknotModel.smoothTransition_half
  constructor <;>
  · refine ⟨_, _, rfl, ?_, ?_, ?_, rfl, ?_⟩ <;> simp only [h0, h1, hh] <;> norm_num

/-- The model arcs are embedded curves in the box of their elementary tangle: their inner points
lie strictly between the two faces, each is a regular injective smooth curve and two of them are
disjoint. -/
theorem arcs_embedded (g : TangleGenerator) :
    (∀ f ∈ g.arcs, (∀ s ∈ Icc (0 : ℝ) 1,
        f s 0 ∈ Ioo 0 g.width ∧ f s 1 ∈ Ioo (-1 : ℝ) 1 ∧ f s 2 ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, f s 2 ∈ Ioo (0 : ℝ) 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ s, deriv f s ≠ 0) ∧ InjOn f (Icc 0 1)) ∧
    g.arcs.Pairwise fun a b => Disjoint (a '' Icc 0 1) (b '' Icc 0 1) :=
  ⟨fun _ hf => ⟨fun _ hs => g.arcs_mem_box hf hs, fun _ hs => g.arcs_height_mem_Ioo hf hs,
    g.arcs_contDiff hf, fun s => g.arcs_deriv_ne_zero hf s, g.arcs_injOn hf⟩,
    g.arcs_pairwise_disjoint⟩

/-- The strands of `id`, `pos` and `neg` rise monotonically; the cap has a single extremum, a
maximum in the middle, and the cup a single one, a minimum. -/
theorem arcs_extrema :
    (∀ g : TangleGenerator, g = TangleGenerator.id ∨ g = pos ∨ g = neg →
      ∀ f ∈ g.arcs, StrictMono fun s => f s 2) ∧
    (∀ f ∈ TangleGenerator.max.arcs,
      StrictMonoOn (fun s => f s 2) (Iic (1 / 2)) ∧ StrictAntiOn (fun s => f s 2) (Ici (1 / 2))) ∧
    ∀ f ∈ TangleGenerator.min.arcs,
      StrictAntiOn (fun s => f s 2) (Iic (1 / 2)) ∧ StrictMonoOn (fun s => f s 2) (Ici (1 / 2)) :=
  ⟨fun _ hg _ hf => arcs_height_strictMono hg hf, fun _ hf => arcs_max_height hf,
    fun _ hf => arcs_min_height hf⟩

/-- The end points on the two faces: a strand has one on each, a crossing two on each, the cap two
on the bottom face alone and the cup two on the top face alone. -/
theorem faces_values :
    (TangleGenerator.id.bottom = 1 ∧ TangleGenerator.id.top = 1) ∧
    (pos.bottom = 2 ∧ pos.top = 2) ∧ (neg.bottom = 2 ∧ neg.top = 2) ∧
    (TangleGenerator.max.bottom = 2 ∧ TangleGenerator.max.top = 0) ∧
    (TangleGenerator.min.bottom = 0 ∧ TangleGenerator.min.top = 2) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The reversed strand starts on the top face; the reversed cap starts at the right. -/
theorem orientedArcs_reversed :
    (∃ a, TangleGenerator.id.orientedArcs true = [a] ∧ a 0 = !₂[1 / 2, 0, 1] ∧
      a 1 = !₂[1 / 2, 0, 0]) ∧
    ∃ a, TangleGenerator.max.orientedArcs true = [a] ∧ a 0 = !₂[3 / 2, 0, 0] := by
  have h1 : Real.smoothTransition (2 * 1 - 1 / 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  refine ⟨⟨_, rfl, ?_, ?_⟩, _, rfl, ?_⟩ <;> simp only [sub_zero, sub_self, h1]
  norm_num

/-- The only oriented crossings are those of upward strands: for either direction the arcs of a
crossing climb from the bottom face to the top face. -/
theorem orientedArcs_crossing_up :
    ∀ g ∈ [pos, neg], ∀ rev, ∀ f ∈ orientedArcs g rev, f 0 2 = 0 ∧ f 1 2 = 1 := by
  intro g hg rev f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;>
    simp [orientedArcs, arcs] at hf <;>
    rcases hf with rfl | rfl <;> simp

/-- The second strand of a pair of vertical strands starts at `(3 / 2, 0, 0)` upward. -/
theorem tensorImage_two_strands :
    ((!₂[3 / 2, 0, 0], !₂[0, 0, 1]) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∈
      tensorImage [(TangleGenerator.id, false), (TangleGenerator.id, false)] := by
  refine .inr ⟨(!₂[1 / 2, 0, 0], !₂[0, 0, 1]), .inl ?_, ?_⟩
  · simp only [orientedArcs, Bool.false_eq_true, false_and, ↓reduceIte, arcs, mem_iUnion,
      List.mem_singleton, exists_prop, exists_eq_left]
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hd : HasDerivAt (fun s : ℝ => !₂[(1 / 2 : ℝ), 0, s]) !₂[0, 0, 1] 0 :=
      TangleUnknotModel.hasDerivAt_triple (hasDerivAt_const _ _) (hasDerivAt_const _ _)
        (hasDerivAt_id' _)
    unfold Tangle.unitTangent
    rw [hd.deriv]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> norm_num [width, bottom, top]

/-- In the word `max ⊗ id` the strand of `id` is the right-hand one, two columns to the right of
the left end of the word: its upper end is `(5 / 2, 0, 1)`, with upward tangent. -/
theorem tensorImage_max_id :
    ((!₂[5 / 2, 0, 1], !₂[0, 0, 1]) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∈
      tensorImage [(TangleGenerator.max, false), (TangleGenerator.id, false)] := by
  refine .inr ⟨(!₂[1 / 2, 0, 1], !₂[0, 0, 1]), .inl ?_, ?_⟩
  · simp only [orientedArcs, Bool.false_eq_true, false_and, ↓reduceIte, arcs, mem_iUnion,
      List.mem_singleton, exists_prop, exists_eq_left]
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    have hd : HasDerivAt (fun s : ℝ => !₂[(1 / 2 : ℝ), 0, s]) !₂[0, 0, 1] 1 :=
      TangleUnknotModel.hasDerivAt_triple (hasDerivAt_const _ _) (hasDerivAt_const _ _)
        (hasDerivAt_id' _)
    unfold Tangle.unitTangent
    rw [hd.deriv]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> norm_num [width, bottom, top]

/-- The downward strand passes its upper end with downward tangent. -/
theorem tensorImage_down :
    ((!₂[1 / 2, 0, 1], !₂[0, 0, -1]) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∈
      tensorImage [(TangleGenerator.id, true)] := by
  refine .inl ?_
  simp only [orientedArcs, ne_eq, reduceCtorEq, not_false_eq_true, and_self, ↓reduceIte,
    arcs, List.map_cons, List.map_nil, mem_iUnion, List.mem_singleton, exists_prop, exists_eq_left]
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  have hd : HasDerivAt (fun s : ℝ => !₂[(1 / 2 : ℝ), 0, 1 - s]) !₂[0, 0, -1] 0 :=
    TangleUnknotModel.hasDerivAt_triple (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      ((hasDerivAt_id' _).const_sub 1)
  unfold Tangle.unitTangent
  rw [hd.deriv]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

end TangleGenerator

namespace Tangle

open Set
open scoped ContDiff

/-- Tangles that a smooth family with fixed end points joins are related without a rescaling. -/
theorem FixedEndIsotopic.rescaledIsotopic {X : TangleSkeleton} {T T' : Tangle X}
    (h : T.FixedEndIsotopic T') : T.RescaledIsotopic T' := by
  obtain ⟨H, h0, h1, hH, hc⟩ := h
  refine ⟨_root_.id, _root_.id, contDiff_id, by simp, contDiff_id, by simp, rfl, ?_, rfl, ?_, T,
    fun p => (vec_apply_eq (T.toFun p)).symm, H, h0, h1, hH, hc⟩
  · rw [← h1, (hH 1).1]; rfl
  · rw [← h1, (hH 1).2.1]; rfl

/-- Tangles with the same box, curves and end points are equal. -/
theorem eq_of_curves {X : TangleSkeleton} {T T' : Tangle X} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.circ = T'.circ) (ha : T.arc = T'.arc)
    (ht : T.topX = T'.topX) (hb : T.bottomX = T'.bottomX) : T = T' := by
  cases T; cases T'
  simp only at hw hh hc ha ht hb
  subst hw hh hc ha ht hb
  rfl

/-- The rescalings between the identity of a box and a given rescaling of it. -/
def BoxMap.between {w h w' h' : ℝ} (m : BoxMap w h w' h') (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    BoxMap w h ((1 - a) * w + a * w') ((1 - a) * h + a * h') where
  φ x := (1 - a) * x + a * m.φ x
  γ z := (1 - a) * z + a * m.γ z
  contDiff_φ := (contDiff_const.mul contDiff_id).add (contDiff_const.mul m.contDiff_φ)
  contDiff_γ := (contDiff_const.mul contDiff_id).add (contDiff_const.mul m.contDiff_γ)
  deriv_φ_pos x := by
    have hd := ((hasDerivAt_id' x).const_mul (1 - a)).fun_add
      (((m.contDiff_φ.differentiable (by simp)) x).hasDerivAt.const_mul a)
    rw [hd.deriv]
    have := m.deriv_φ_pos x
    rcases ha.1.eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · have := mul_pos h0 this
      have := ha.2
      linarith
  deriv_γ_pos x := by
    have hd := ((hasDerivAt_id' x).const_mul (1 - a)).fun_add
      (((m.contDiff_γ.differentiable (by simp)) x).hasDerivAt.const_mul a)
    rw [hd.deriv]
    have := m.deriv_γ_pos x
    rcases ha.1.eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · have := mul_pos h0 this
      have := ha.2
      linarith
  φ_zero := by
    rw [mul_zero, zero_add]
    exact mul_nonneg ha.1 m.φ_zero
  φ_width := by
    have := mul_le_mul_of_nonneg_left m.φ_width ha.1
    linarith
  γ_zero := by rw [m.γ_zero, mul_zero, mul_zero, add_zero]
  γ_height := by rw [m.γ_height]

/-- A rescaling of the box can be reached by a smooth family of rescalings. -/
theorem equivalent_rescale {X : TangleSkeleton} (T : Tangle X) {w' h' : ℝ}
    (m : BoxMap T.width T.height w' h') : T.Equivalent (T.rescale m rfl rfl) := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have key : ∀ {c : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      rescaleVec (fun x => (1 - Real.smoothTransition p.1) * x + Real.smoothTransition p.1 * m.φ x)
        (fun z => (1 - Real.smoothTransition p.1) * z + Real.smoothTransition p.1 * m.γ z)
        (c p.2) := by
    intro c hc
    have hi : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.2 i := fun i =>
      (contDiff_euclidean.1 hc i).comp contDiff_snd
    exact contDiff_vec3
      (((contDiff_const.sub hx).mul (hi 0)).add (hx.mul (m.contDiff_φ.comp (hi 0)))) (hi 1)
      (((contDiff_const.sub hx).mul (hi 2)).add (hx.mul (m.contDiff_γ.comp (hi 2))))
  have e0 : ∀ a b : ℝ, (1 - Real.smoothTransition 0) * a + Real.smoothTransition 0 * b = a :=
    fun a b => by rw [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
  have e1 : ∀ a b : ℝ, (1 - Real.smoothTransition 1) * a + Real.smoothTransition 1 * b = b :=
    fun a b => by rw [Real.smoothTransition.one, sub_self, one_mul, zero_mul, zero_add]
  refine ⟨fun u => T.rescale (m.between (Real.smoothTransition u)
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩) rfl rfl, ?_, ?_,
    fun i => key (T.circ_contDiff i), fun j => key (T.arc_contDiff j)⟩
  · refine eq_of_curves ?_ ?_ (funext fun i => funext fun z => ?_)
      (funext fun j => funext fun s => ?_) (funext fun k => ?_) (funext fun k => ?_)
    · exact e0 _ _
    · exact e0 _ _
    · exact (vec_congr (e0 _ _) rfl (e0 _ _)).trans (vec_apply_eq _)
    · exact (vec_congr (e0 _ _) rfl (e0 _ _)).trans (vec_apply_eq _)
    · exact e0 _ _
    · exact e0 _ _
  · refine eq_of_curves ?_ ?_ (funext fun i => funext fun z => ?_)
      (funext fun j => funext fun s => ?_) (funext fun k => ?_) (funext fun k => ?_)
    · exact e1 _ _
    · exact e1 _ _
    · exact vec_congr (e1 _ _) rfl (e1 _ _)
    · exact vec_congr (e1 _ _) rfl (e1 _ _)
    · exact e1 _ _
    · exact e1 _ _

/-- Tangles of one box with the same points are joined by a smooth family: only the continuations of
the arcs outside of the parameter interval differ. -/
theorem equivalent_of_toFun_eq {X : TangleSkeleton} {T S : Tangle X} (hw : T.width = S.width)
    (hh : T.height = S.height) (h : T.toFun = S.toFun) : T.Equivalent S := by
  have hD : ∀ j, ContDiff ℝ ∞ fun s => S.arc j s - T.arc j s := fun j =>
    (S.arc_contDiff j).sub (T.arc_contDiff j)
  have hD0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, S.arc j s - T.arc j s = 0 := fun j s hs =>
    sub_eq_zero.2 (congrFun h (.inr (j, ⟨s, hs⟩))).symm
  have hS : ∀ p, S.toFun p = rescaleVec id id (T.toFun p) := fun p => by
    rw [h]; exact (vec_apply_eq (S.toFun p)).symm
  refine ⟨fun u => T.shiftArcs (fun j s => u • (S.arc j s - T.arc j s))
    (fun j => (hD j).const_smul u) fun j s hs => by rw [hD0 j s hs, smul_zero], ?_, ?_,
    fun i => (T.circ_contDiff i).comp contDiff_snd, fun j =>
      ((T.arc_contDiff j).comp contDiff_snd).add (contDiff_fst.smul ((hD j).comp contDiff_snd))⟩
  · refine eq_of_curves rfl rfl rfl (funext fun j => funext fun s => ?_) rfl rfl
    show T.arc j s + (0 : ℝ) • (S.arc j s - T.arc j s) = _
    rw [zero_smul, add_zero]
  · refine eq_of_curves hw hh (funext fun i => funext fun z => congrFun h (.inl (i, z)))
      (funext fun j => funext fun s => ?_) (funext fun k => (topX_eq_of_toFun hS k).symm)
      (funext fun k => (bottomX_eq_of_toFun hS k).symm)
    show T.arc j s + (1 : ℝ) • (S.arc j s - T.arc j s) = _
    rw [one_smul, add_sub_cancel]

/-- Equivalent tangles are equivalent for the coarser relation of `TangleClass`, in which the end
points of the family may move along the faces. -/
theorem RescaledIsotopic.mk_eq {X : TangleSkeleton} {T T' : Tangle X} (h : T.RescaledIsotopic T') :
    (Quot.mk _ T : TangleClass X) = Quot.mk _ T' := by
  obtain ⟨f, g, hf, hf', hg, hg', -, -, -, -, S, hS, H, h0, h1, -, hc, ha⟩ := h
  obtain ⟨m, -, hm, -⟩ := exists_boxMap hf hf' hg hg' hS
  have e : (T.rescale m rfl rfl).Equivalent S :=
    equivalent_of_toFun_eq rfl rfl (funext fun p => (T.rescale_toFun m rfl rfl p).trans (hm p))
  exact (Quot.sound (equivalent_rescale T m)).trans
    ((Quot.sound e).trans (Quot.sound ⟨H, h0, h1, hc, ha⟩))

/-- The model cap and the half-ellipse cap are joined by a family with fixed end points. -/
theorem rescaledIsotopic_capModel :
    TangleUnknotModel.capModel.RescaledIsotopic TangleUnknotModel.capTangle := by
  refine FixedEndIsotopic.rescaledIsotopic ⟨fun u => TangleUnknotModel.capFamily
      (Real.smoothTransition u) ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩,
    TangleUnknotModel.capFamily_congr Real.smoothTransition.zero _ _,
    TangleUnknotModel.capFamily_congr Real.smoothTransition.one _ _, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun i => i.elim0, fun _ => ?_⟩
  exact contDiff_vec3 TangleUnknotModel.capXZ_contDiff_family.1 contDiff_const
    TangleUnknotModel.capXZ_contDiff_family.2

/-- A rescaling moves the end points of the two faces alike: of an arc from the bottom to the top,
equivalence keeps whether its upper end lies over its lower one. -/
theorem topX_eq_bottomX_iff_of_eqvGen {X : TangleSkeleton} {T T' : Tangle X}
    (h : Relation.EqvGen RescaledIsotopic T T') (k : Fin X.top) (l : Fin X.bottom) :
    T.topX k = T.bottomX l ↔ T'.topX k = T'.bottomX l := by
  induction h with
  | rel T T' h =>
    obtain ⟨f, g, hf, hf', -, -, -, -, -, -, S, hS, H, h0, h1, hH, -⟩ := h
    rw [← h1, (hH 1).2.2.1, (hH 1).2.2.2, topX_eq_of_toFun hS, bottomX_eq_of_toFun hS]
    exact (strictMono_of_deriv_pos hf').injective.eq_iff.symm
  | refl T => exact Iff.rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

/-- A rescaling that takes the box onto the box relates a tangle to the rescaled one. -/
theorem rescaledIsotopic_rescale {X : TangleSkeleton} (T : Tangle X) {w h w' h' : ℝ}
    (m : BoxMap w h w' h') (hw : T.width = w) (hh : T.height = h) (h0 : m.φ 0 = 0)
    (h1 : m.φ w = w') : T.RescaledIsotopic (T.rescale m hw hh) :=
  ⟨m.φ, m.γ, m.contDiff_φ, m.deriv_φ_pos, m.contDiff_γ, m.deriv_γ_pos, h0, by rw [hw, h1]; rfl,
    m.γ_zero, by rw [hh, m.γ_height]; rfl, T.rescale m hw hh, T.rescale_toFun m hw hh,
    fun _ => T.rescale m hw hh, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun i => ((T.rescale m hw hh).circ_contDiff i).comp contDiff_snd,
    fun j => ((T.rescale m hw hh).arc_contDiff j).comp contDiff_snd⟩

/-- Every point of a tangle with the points of the model strand lies over the middle of the box. -/
theorem apply_zero_of_image_eq {X : TangleSkeleton} {T : Tangle X}
    (h : T.image = Prod.fst '' TangleGenerator.tensorImage [(TangleGenerator.id, false)])
    (p : X.Point) : T.toFun p 0 = 1 / 2 := by
  have hp : T.toFun p ∈ T.image := ⟨p, rfl⟩
  rw [h] at hp
  simp only [TangleGenerator.tensorImage, TangleGenerator.orientedArcs, TangleGenerator.arcs,
    image_empty, union_empty] at hp
  obtain ⟨_, hq, hp⟩ := hp
  simp at hq
  obtain ⟨s, -, rfl⟩ := hq
  rw [← hp]
  exact (one_div (2 : ℝ)).symm

/-- A strand whose end points do not lie over each other is not equivalent to a tangle with the
points of the model strand. -/
theorem eq_of_eqvGen_slantedStrand {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 3) (hb : b ∈ Ioo (0 : ℝ) 3)
    {T : Tangle _} (hT : Relation.EqvGen RescaledIsotopic (slantedStrand a b ha hb) T)
    (h : T.image = Prod.fst '' TangleGenerator.tensorImage [(TangleGenerator.id, false)]) :
    a = b := by
  refine ((topX_eq_bottomX_iff_of_eqvGen hT (0 : Fin 1) (0 : Fin 1)).2 ?_).symm
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (T.toFun_endPoint (0 : Fin 1) false)
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (T.toFun_endPoint (0 : Fin 1) true)
  exact (h1.symm.trans (apply_zero_of_image_eq h _)).trans
    ((apply_zero_of_image_eq h _).symm.trans h0)

/-- The strand from the bottom point `a` to the top point `b` is the simple tangle `id` exactly when
it is vertical. -/
theorem isSimple_slantedStrand_iff {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 3) (hb : b ∈ Ioo (0 : ℝ) 3) :
    (slantedStrand a b ha hb).IsSimple [(TangleGenerator.id, false)] ↔ a = b := by
  refine ⟨fun ⟨T, hT, h⟩ => eq_of_eqvGen_slantedStrand ha hb hT
    (by rw [T.image_eq_fst_image_orientedImage, h.2.2]), ?_⟩
  · rintro rfl
    have hd : ∀ x : ℝ, HasDerivAt (fun x => x - a + 1 / 2) 1 x := fun x =>
      ((hasDerivAt_id' x).sub_const a).add_const _
    obtain ⟨F, hF, hF', hFa, hF0, hF3, -⟩ := RescalingAdjust.exists_adjust
      (f := fun x => x - a + 1 / 2) (by fun_prop) (fun x => by rw [(hd x).deriv]; exact one_pos)
      (le_refl a) (w := 3) (w' := 1) (Or.inr ⟨ha.1, by simp⟩) (Or.inr ⟨ha.2, by norm_num⟩)
    have hFa : F a = 1 / 2 := by
      rw [hFa ⟨le_rfl, le_rfl⟩]
      simp only [sub_self, zero_add]
    let m : BoxMap 3 1 1 1 := ⟨F, id, hF, contDiff_id, hF', by simp, hF0.ge, hF3.le, rfl, rfl⟩
    refine ⟨(slantedStrand a a ha hb).rescale m rfl rfl,
      .rel _ _ (rescaledIsotopic_rescale _ m rfl rfl hF0 hF3), rfl, fun _ => ?_, ?_⟩
    · show (1 : ℝ) = _
      simp [TangleGenerator.width, TangleGenerator.bottom, TangleGenerator.top]
    · have e : ∀ j, ((slantedStrand a a ha hb).rescale m rfl rfl).arc j =
          fun s : ℝ => !₂[1 / 2, 0, s] := fun j => funext fun s =>
        vec_congr ((congrArg F (slantedX_self a s)).trans hFa) rfl rfl
      unfold orientedImage
      simp only [e]
      refine (congrArg₂ (· ∪ ·) (iUnion_of_empty (ι := Fin 0) _)
        (iUnion_const (ι := Fin 1) _)).trans ?_
      simp [TangleGenerator.tensorImage, TangleGenerator.orientedArcs, TangleGenerator.arcs]

end Tangle

namespace TangleGenerator

open Set

/-- The points of the model of a word do not depend on the directions of its letters. -/
theorem fst_tensorImage (w : List (TangleGenerator × Bool)) :
    Prod.fst '' tensorImage w = Prod.fst '' tensorImage (w.map fun g => (g.1, false)) := by
  have h0 : ∀ l : List (ℝ → EuclideanSpace ℝ (Fin 3)), Prod.fst ''
      (⋃ f ∈ l, Tangle.unitTangent f '' Icc (0 : ℝ) 1) = ⋃ f ∈ l, f '' Icc (0 : ℝ) 1 := by
    intro l
    simp only [image_iUnion, image_image, Tangle.unitTangent]
  have h1 : ∀ f : ℝ → EuclideanSpace ℝ (Fin 3),
      (fun s => f (1 - s)) '' Icc (0 : ℝ) 1 = f '' Icc (0 : ℝ) 1 := by
    intro f
    rw [← image_image f (fun s : ℝ => 1 - s), image_const_sub_Icc, sub_self, sub_zero]
  induction w with
  | nil => rfl
  | cons g w ih =>
    have ih' : ∀ c : EuclideanSpace ℝ (Fin 3),
        Prod.fst '' ((fun q => (q.1 + c, q.2)) '' tensorImage w) =
          Prod.fst '' ((fun q => (q.1 + c, q.2)) '' tensorImage (w.map fun g => (g.1, false))) := by
      intro c
      rw [image_image, image_image, ← image_image (fun x => x + c) Prod.fst, ih, image_image]
    simp only [tensorImage, List.map_cons, image_union, h0, ih']
    congr 1
    unfold orientedArcs
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    split_ifs
    · simp only [List.mem_map, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right, h1]
    · rfl

end TangleGenerator

namespace TangleClass

open Set

/-- The class of a tangle is simple exactly when the tangle is. -/
theorem isSimple_mk_iff {X : TangleSkeleton} (w : List (TangleGenerator × Bool)) (T : Tangle X) :
    TangleClass.IsSimple true w (Quot.mk _ T) ↔ T.IsSimple w :=
  ⟨fun ⟨T', h, hT'⟩ => ⟨T', (Quot.eqvGen_exact h).symm _ _, hT'⟩,
    fun ⟨T', h, hT'⟩ => ⟨T', Quot.eqvGen_sound (h.symm _ _), hT'⟩⟩

/-- Without orientation the directions of the letters do not matter. -/
theorem isSimple_false_map {X : TangleSkeleton} (w : List (TangleGenerator × Bool))
    (c : Quot (Tangle.RescaledIsotopic (X := X))) :
    TangleClass.IsSimple false (w.map fun g => (g.1, false)) c ↔
      TangleClass.IsSimple false w c := by
  simp only [TangleClass.IsSimple, Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff, ne_eq,
    List.map_map, Function.comp_def, ← TangleGenerator.fst_tensorImage]

/-- The class of a simple tangle is simple without orientation too. -/
theorem isSimple_false_of_true {X : TangleSkeleton} {w : List (TangleGenerator × Bool)}
    {c : Quot (Tangle.RescaledIsotopic (X := X))} (h : TangleClass.IsSimple true w c) :
    TangleClass.IsSimple false w c := by
  obtain ⟨T, hT, h1, h2, h3⟩ := h
  refine ⟨T, hT, h1, h2, ?_⟩
  rw [if_pos rfl] at h3
  rw [if_neg Bool.false_ne_true, T.image_eq_fst_image_orientedImage, h3]

/-- The cup that runs from right to left is the simple tangle of the word `min` with this direction
only. -/
theorem isSimple_cupModel_iff (rev : Bool) :
    TangleClass.IsSimple true [(TangleGenerator.min, rev)]
      (Quot.mk _ TangleUnknotModel.cupModel) ↔ rev = true := by
  refine ⟨fun ⟨T, _, h1, _, h⟩ => ?_, fun h =>
    (isSimple_mk_iff _ _).2 ⟨_, .refl _, h ▸ TangleUnknotModel.cupModel_isSimple⟩⟩
  by_contra hr
  obtain rfl : rev = false := Bool.eq_false_iff.2 hr
  set f : ℝ → EuclideanSpace ℝ (Fin 3) := fun s =>
    !₂[1 / 2 + Real.smoothTransition (2 * s - 1 / 2), 0, 1 - 2 * s * (1 - s)] with hf
  have hmem : ∀ b : Bool, ∃ s ∈ Icc (0 : ℝ) 1,
      Tangle.unitTangent f s = Tangle.unitTangent (T.arc (0 : Fin 1)) (if b then 1 else 0) := by
    intro b
    have hb : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
    have hm : Tangle.unitTangent (T.arc (0 : Fin 1)) (if b then 1 else 0) ∈ T.orientedImage :=
      .inr (mem_iUnion.2 ⟨(0 : Fin 1), mem_image_of_mem _ hb⟩)
    rw [h] at hm
    simp only [TangleGenerator.tensorImage, TangleGenerator.orientedArcs, TangleGenerator.arcs,
      Bool.false_eq_true, false_and, ↓reduceIte, List.mem_singleton, iUnion_iUnion_eq_left,
      image_empty, union_empty] at hm
    exact hm
  have hend : ∀ b : Bool, ∃ s : ℝ, (s = 0 ∨ s = 1) ∧
      Tangle.unitTangent f s = Tangle.unitTangent (T.arc (0 : Fin 1)) (if b then 1 else 0) := by
    intro b
    obtain ⟨s, -, hs⟩ := hmem b
    refine ⟨s, ?_, hs⟩
    have hz : 1 - 2 * s * (1 - s) = T.height := by
      have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => q.1 2) hs
      refine this.trans ((congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
        (T.arc_end (0 : Fin 1) b)).trans ?_)
      cases b <;> rfl
    rw [h1] at hz
    rcases mul_eq_zero.1 (show s * (1 - s) = 0 by linarith) with h0 | h0
    · exact .inl h0
    · exact .inr (by linarith)
  have hlt : T.topX (0 : Fin 2) < T.topX (1 : Fin 2) := T.topX_strictMono (by decide)
  have hx : ∀ b : Bool, ∀ s : ℝ,
      Tangle.unitTangent f s = Tangle.unitTangent (T.arc (0 : Fin 1)) (if b then 1 else 0) →
        1 / 2 + Real.smoothTransition (2 * s - 1 / 2) =
          if b then T.topX (0 : Fin 2) else T.topX (1 : Fin 2) := by
    intro b s hs
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => q.1 0) hs
    refine this.trans ((congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
      (T.arc_end (0 : Fin 1) b)).trans ?_)
    cases b <;> rfl
  obtain ⟨s, hs, es⟩ := hend false
  obtain ⟨t, ht, et⟩ := hend true
  have xs := hx false s es
  have xt := hx true t et
  simp only [Bool.false_eq_true, ↓reduceIte] at xs xt es
  have s0 : Real.smoothTransition (2 * 0 - 1 / 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  obtain rfl : s = 1 := by
    refine hs.resolve_left fun h0 => ?_
    rw [h0, s0] at xs
    have := Real.smoothTransition.nonneg (2 * t - 1 / 2)
    linarith
  have hd : HasDerivAt f !₂[deriv (fun s => 1 / 2 + Real.smoothTransition (2 * s - 1 / 2)) 1, 0, 2]
      1 := by
    refine TangleUnknotModel.hasDerivAt_triple ?_ (hasDerivAt_const _ _) ?_
    · have : ContDiff ℝ 1 fun s : ℝ => 1 / 2 + Real.smoothTransition (2 * s - 1 / 2) :=
        contDiff_const.add (Real.smoothTransition.contDiff.comp (by fun_prop))
      exact (this.differentiable (by simp) 1).hasDerivAt
    · have h2 : HasDerivAt (fun s : ℝ => 2 * s * (1 - s)) (-2) 1 := by
        refine (((hasDerivAt_id' (1 : ℝ)).const_mul 2).fun_mul
          ((hasDerivAt_id' (1 : ℝ)).const_sub 1)).congr_deriv ?_
        norm_num
      exact (h2.const_sub 1).congr_deriv (neg_neg 2)
  have hv := congrArg (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => q.2 2) es
  have hu := T.deriv_arc_apply_two_top (0 : Fin 1) false (k := (1 : Fin 2)) rfl
  have hn : 0 < ‖deriv f 1‖⁻¹ := by
    refine inv_pos.2 (norm_pos_iff.2 fun h0 => two_ne_zero (α := ℝ) ?_)
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hd.deriv.symm.trans h0)
  have hl : ‖deriv f 1‖⁻¹ * 2 =
      ‖deriv (T.arc (0 : Fin 1)) 0‖⁻¹ * deriv (T.arc (0 : Fin 1)) 0 2 := by
    refine Eq.trans ?_ hv
    show _ = ‖deriv f 1‖⁻¹ * deriv f 1 2
    rw [hd.deriv]
    rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at hu
  have := mul_nonneg (inv_nonneg.2 (norm_nonneg (deriv (T.arc (0 : Fin 1)) 0))) hu
  linarith [mul_pos hn two_pos]

/-- Without orientation the same cup is the simple tangle of the word `min` for both directions. -/
theorem isSimple_false_cupModel (rev : Bool) :
    TangleClass.IsSimple false [(TangleGenerator.min, rev)]
      (Quot.mk _ TangleUnknotModel.cupModel) :=
  (isSimple_false_map [(.min, rev)] _).1 ((isSimple_false_map [(.min, true)] _).2
    (isSimple_false_of_true ((isSimple_cupModel_iff true).2 rfl)))

/-- The strand from the bottom point `a` to the top point `b` is the simple tangle `id` without
orientation exactly when it is vertical. -/
theorem isSimple_false_slantedStrand_iff {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 3)
    (hb : b ∈ Ioo (0 : ℝ) 3) :
    TangleClass.IsSimple false [(TangleGenerator.id, false)]
      (Quot.mk _ (Tangle.slantedStrand a b ha hb)) ↔ a = b :=
  ⟨fun ⟨_, h, _, _, hT⟩ => Tangle.eq_of_eqvGen_slantedStrand ha hb
    ((Quot.eqvGen_exact h).symm _ _) (by rwa [if_neg Bool.false_ne_true] at hT),
    fun h => isSimple_false_of_true ((isSimple_mk_iff _ _).2
      ((Tangle.isSimple_slantedStrand_iff ha hb).2 h))⟩

/-- The classes of the model cap and of the half-ellipse cap are the simple class of the word
`max`. -/
theorem isSimple_cap :
    TangleClass.IsSimple true [(TangleGenerator.max, false)]
        (Quot.mk _ TangleUnknotModel.capModel) ∧
      TangleClass.IsSimple true [(TangleGenerator.max, false)]
        (Quot.mk _ TangleUnknotModel.capTangle) :=
  ⟨⟨_, rfl, TangleUnknotModel.capModel_isSimple⟩,
    ⟨_, Quot.sound Tangle.rescaledIsotopic_capModel, TangleUnknotModel.capModel_isSimple⟩⟩

/-- No class of a tangle with an arc is the simple class of the empty word. -/
theorem not_isSimple_nil {X : TangleSkeleton} (c : Quot (Tangle.RescaledIsotopic (X := X)))
    (j : Fin X.arcs) : ¬ TangleClass.IsSimple true [] c := by
  rintro ⟨T, -, -, -, h⟩
  have hm : Tangle.unitTangent (T.arc j) 0 ∈ T.orientedImage :=
    .inr (Set.mem_iUnion.2 ⟨j, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  rw [h] at hm
  exact hm

/-- **Every word of elementary tangles has a simple class**: the two crossings have one, and so has
every juxtaposition. -/
theorem exists_isSimple (w : List (TangleGenerator × Bool)) :
    ∃ (X : TangleSkeleton) (c : Quot (Tangle.RescaledIsotopic (X := X))),
      TangleClass.IsSimple true w c :=
  exists_simple w

end TangleClass

namespace Tangle

/-- The half-ellipse cap, which is equivalent to the model cap, is simple of the word `max`. -/
theorem isSimple_capTangle :
    TangleUnknotModel.capTangle.IsSimple [(TangleGenerator.max, false)] :=
  (TangleClass.isSimple_mk_iff _ _).1 TangleClass.isSimple_cap.2

/-- No tangle with an arc is simple of the empty word. -/
theorem not_isSimple_nil {X : TangleSkeleton} (T : Tangle X) (j : Fin X.arcs) :
    ¬ T.IsSimple [] := fun h =>
  TangleClass.not_isSimple_nil _ j ((TangleClass.isSimple_mk_iff _ _).2 h)

/-- The model cap is the simple tangle of the word `max`. -/
theorem isSimple_capModel :
    TangleUnknotModel.capModel.IsSimpleModel [(TangleGenerator.max, false)] :=
  TangleUnknotModel.capModel_isSimple

end Tangle

namespace ComplementaryLemmas.TuraevMoves

open Relation TangleGenerator Diagram Diagram.Sliced Published2 Published2.SlicedTangle.Test

/-! ### Turaev moves -/

/-- Property: two products of simple tangles are joined by Turaev moves exactly when their sliced
diagrams are isotopic, for the isotopy `Published2.SlicedTangle.IsIsotopic`. -/
theorem eqvGen_turaevMove_iff_isIsotopic {w w' : List (List TangleGenerator)} (h0 : w ≠ [])
    (h0' : w' ≠ []) {b t : ℕ} (h : IsSliced (draw w) b t) (h' : IsSliced (draw w') b t) :
    EqvGen TuraevMove w w' ↔ SlicedTangle.IsIsotopic ⟨draw w, h⟩ ⟨draw w', h'⟩ :=
  eqvGen_iff_isIsotopic h0 h0' h h'

/-- Example: a crossing is the same crossing above two vertical strands, or below them. -/
theorem eqvGen_crossing_row :
    EqvGen TuraevMove [[pos], [id, id]] [[pos]] ∧ EqvGen TuraevMove [[id, id], [pos]] [[pos]] :=
  ⟨eqvGen_row_below [pos], eqvGen_row_above [pos]⟩

/-- Example: two crossings at one height are the two crossings at different heights. -/
theorem eqvGen_two_crossings :
    EqvGen TuraevMove [[pos, id, id], [id, id, neg]] [[pos, neg]] ∧
      EqvGen TuraevMove [[id, id, neg], [pos, id, id]] [[pos, neg]] :=
  ⟨.rel _ _ (.level [pos] [neg]),
    (EqvGen.rel _ _ (.t0 [pos] [neg])).symm.trans _ _ _ (.rel _ _ (.level [pos] [neg]))⟩

/-- Example: a crossing above a pair of opposite crossings is the crossing alone. -/
theorem eqvGen_crossing_pair : EqvGen TuraevMove [[pos], [pos], [neg]] [[pos]] :=
  (EqvGen.rel _ _ (.pad 0 0 [[pos]] [] .t2)).trans _ _ _ (eqvGen_row_below [pos])

/-- Non-example: no chain of Turaev moves leads from a crossing to the opposite crossing. -/
theorem not_eqvGen_pos_neg : ¬ EqvGen TuraevMove [[pos]] [[neg]] := fun h =>
  crossings ((isIsotopic_of_eqvGen h 2 2).2 (by decide) (by decide))

/-- Non-example: no chain of Turaev moves leads from the trefoil to a circle. -/
theorem not_eqvGen_trefoil : ¬ EqvGen TuraevMove
    [[max], [id, max, id], [pos, id, id], [pos, id, id], [pos, id, id], [id, min, id], [min]]
    [[max], [min]] := fun h =>
  trefoil ((isIsotopic_of_eqvGen h 0 0).2 (by decide) (by decide))

/-! ### Oriented Turaev moves -/

/-- Property: two products of oriented simple tangles with the same signs at their ends are joined
by oriented Turaev moves exactly when their layered diagrams, with a label for the direction of each
strand, are isotopic for the isotopy `Published2.LayeredTangle.IsIsotopic`. -/
theorem eqvGen_orientedTuraevMove_iff_isIsotopic {w w' : List (List (TangleGenerator × Bool))}
    (h0 : w ≠ []) (h0' : w' ≠ []) {e e' : List ℤˣ} (h : OrientedTuraevMoves.Fits e w e')
    (h' : OrientedTuraevMoves.Fits e w' e') : EqvGen OrientedTuraevMove w w' ↔
      LayeredTangle.IsIsotopic (τ := not)
        ⟨OrientedTuraevMoves.diagram w, OrientedTuraevMoves.isDiagram_diagram h⟩
        ⟨OrientedTuraevMoves.diagram w', OrientedTuraevMoves.isDiagram_diagram h'⟩ :=
  OrientedTuraevMoves.eqvGen_iff_isIsotopic h0 h0' h h'

/-- A crossing is the other crossing turned by a quarter to the left. -/
theorem quarter_left (o : Bool) : Same 2 2 [[crossing o]]
    [[.max, .id, .id], [.id, crossing (!o), .id], [.id, .id, .min]] := by
  refine .symm (.trans ((turn (!o)).symm.inside [] [[.id, .id, .min]] 0 1
    (w' := [[.id, .max, .id], [crossing o, .id, .id], [.id, .id, .min]])) ?_)
  refine .trans (Same.inside (Same.exchange [crossing o] [.min]) [[.id, .max, .id]] [] 0 0
    (w' := [[.id, .max, .id], [.id, .id, .min], [crossing o]])) ?_
  exact Same.zigzag'.inside [] [[crossing o]] 1 0

/-- A crossing is the same crossing turned upside down to the left, and to the right. -/
theorem half (o : Bool) :
    Same 2 2 [[crossing o]] [[.max, .id, .id], [.id, .max, .id, .id, .id],
        [.id, .id, crossing o, .id, .id], [.id, .id, .id, .min, .id], [.id, .id, .min]] ∧
      Same 2 2 [[crossing o]] [[.id, .id, .max], [.id, .id, .id, .max, .id],
        [.id, .id, crossing o, .id, .id], [.id, .min, .id, .id, .id], [.min, .id, .id]] :=
  ⟨.trans (quarter_left o)
      (Same.inside (quarter_left !o) [[.max, .id, .id]] [[.id, .id, .min]] 1 1),
    .trans (quarter o) (Same.inside (quarter !o) [[.id, .id, .max]] [[.min, .id, .id]] 1 1)⟩

/-- Two opposite crossings cancel when one is turned to the left and the other one to the right. -/
theorem quarter_pair (o : Bool) :
    Same 2 2 [[.max, .id, .id], [.id, crossing (!o), .id], [.id, .id, .min], [.id, .id, .max],
        [.id, crossing o, .id], [.min, .id, .id]] [[.id, .id]] ∧
      Same 2 2 [[.id, .id, .max], [.id, crossing o, .id], [.min, .id, .id], [.max, .id, .id],
        [.id, crossing (!o), .id], [.id, .id, .min]] [[.id, .id]] := by
  constructor
  · refine .trans ((quarter_left o).symm.inside [] [[.id, .id, .max], [.id, crossing o, .id],
      [.min, .id, .id]] 0 0 (w' := [[crossing o], [.id, .id, .max], [.id, crossing o, .id],
      [.min, .id, .id]])) ?_
    refine .trans ((quarter !o).symm.inside [[crossing o]] [] 0 0
      (w' := [[crossing o], [crossing !o]])) ?_
    exact (second o).trans (Same.strands 2).symm
  · refine .trans ((quarter !o).symm.inside [] [[.max, .id, .id], [.id, crossing (!o), .id],
      [.id, .id, .min]] 0 0 (w' := [[crossing !o], [.max, .id, .id], [.id, crossing (!o), .id],
      [.id, .id, .min]])) ?_
    refine .trans ((quarter_left o).symm.inside [[crossing !o]] [] 0 0
      (w' := [[crossing !o], [crossing o]])) ?_
    exact .trans ((second !o).inside [] [] 0 0 (w' := [])) (Same.strands 2).symm

/-- Two words of rows that draw isotopic diagrams are joined by Turaev moves. -/
theorem eqvGen_of_same {w w' : List (List TangleGenerator)} {b t : ℕ} (h0 : w ≠ []) (h0' : w' ≠ [])
    (h : Same b t (draw w) (draw w')) : EqvGen TuraevMove w w' :=
  let ⟨hw, hw', e⟩ := h
  (eqvGen_iff_isIsotopic h0 h0' hw hw').2 e

/-- Property: forgetting the directions of a chain of oriented Turaev moves leaves a chain of Turaev
moves. -/
theorem eqvGen_forget {w w' : List (List (TangleGenerator × Bool))}
    (h : EqvGen OrientedTuraevMove w w') :
    EqvGen TuraevMove (w.map (List.map Prod.fst)) (w'.map (List.map Prod.fst)) := by
  have hid (e : List ℤˣ) : (idWord e).map Prod.fst = idPow e.length := by
    simp [idWord, idPow, Function.comp_def]
  have hS (S : List (TangleGenerator × Bool)) :
      (S.flatMap topSigns).length = ((S.map Prod.fst).map top).sum ∧
        (S.flatMap bottomSigns).length = ((S.map Prod.fst).map bottom).sum := by
    have h (g : TangleGenerator × Bool) :
        (topSigns g).length = top g.1 ∧ (bottomSigns g).length = bottom g.1 := by
      obtain ⟨_ | _ | _ | _ | _, _ | _⟩ := g <;> exact ⟨rfl, rfl⟩
    simp [List.length_flatMap, h, Function.comp_def]
  induction h with
  | rel w w' h =>
    induction h with
    | t0 S₁ S₂ =>
      simpa [hid, hS] using EqvGen.rel _ _ (TuraevMove.t0 (S₁.map Prod.fst) (S₂.map Prod.fst))
    | level S₁ S₂ =>
      simpa [hid, hS] using EqvGen.rel _ _ (TuraevMove.level (S₁.map Prod.fst) (S₂.map Prod.fst))
    | rev g hg => exact .refl _
    | t1 => exact .rel _ _ .t1
    | t1' => exact .rel _ _ .t1'
    | t2 => exact .rel _ _ .t2
    | t2' => exact .rel _ _ .t2'
    | t3 => exact .rel _ _ .t3
    | t4 => exact .rel _ _ .t4
    | t4' => exact .rel _ _ .t4'
    | t5 => exact eqvGen_of_same (by simp) (by simp) (quarter_pair true).1
    | t5' => exact eqvGen_of_same (by simp) (by simp) (quarter_pair true).2
    | t6 =>
      exact eqvGen_of_same (by simp) (by simp) ((half true).1.symm.trans (half true).2)
    | t6' =>
      exact eqvGen_of_same (by simp) (by simp) ((half false).1.symm.trans (half false).2)
    | pad a b u v _ ih =>
      simpa [Function.comp_def, hid] using eqvGen_pad ih a.length b.length
        (u.map (List.map Prod.fst)) (v.map (List.map Prod.fst))
  | refl w => exact .refl _
  | symm w w' _ ih => exact ih.symm
  | trans w w' w'' _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Example: a crossing of upward strands is the same crossing above two upward strands, or below
them, and it is that crossing above a pair of opposite crossings. -/
theorem eqvGen_oriented_crossing_row :
    EqvGen OrientedTuraevMove [[(pos, false)], [(id, false), (id, false)]] [[(pos, false)]] ∧
      EqvGen OrientedTuraevMove [[(id, false), (id, false)], [(pos, false)]] [[(pos, false)]] ∧
      EqvGen OrientedTuraevMove [[(pos, false)], [(pos, false)], [(neg, false)]]
        [[(pos, false)]] := by
  have h : EqvGen OrientedTuraevMove [[(pos, false)], [(id, false), (id, false)]]
      [[(pos, false)]] := .rel _ _ (.level [(pos, false)] [])
  exact ⟨h, (EqvGen.rel _ _ (.t0 [(pos, false)] [])).symm.trans _ _ _ h,
    (EqvGen.rel _ _ (.pad [] [] [[(pos, false)]] [] .t2)).trans _ _ _ h⟩

/-- Example: in every row the two letters of a crossing of upward strands may be exchanged. -/
theorem eqvGen_oriented_letters : EqvGen OrientedTuraevMove [[(pos, true), (neg, true)]]
    [[(pos, false), (neg, false)]] := by
  refine (EqvGen.rel _ _ (.level [(pos, true)] [(neg, true)])).symm.trans _ _ _ ?_
  refine .trans _ _ _ (.rel _ _ (.pad [] [1, 1] [] [[(id, false), (id, false), (neg, true)]]
    (.rev pos (.inl rfl)))) ?_
  refine .trans _ _ _ (.rel _ _ (.pad [1, 1] [] [[(pos, false), (id, false), (id, false)]] []
    (.rev neg (.inr rfl)))) ?_
  exact .rel _ _ (.level [(pos, false)] [(neg, false)])

/-- Non-example: no chain of oriented Turaev moves leads from a crossing to the opposite
crossing. -/
theorem not_eqvGen_oriented_pos_neg :
    ¬ EqvGen OrientedTuraevMove [[(pos, false)]] [[(neg, false)]] := fun h =>
  not_eqvGen_pos_neg (eqvGen_forget h)

end ComplementaryLemmas.TuraevMoves
