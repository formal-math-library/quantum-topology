import Canon.Published2.PlanarDiagram
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram
import Canon.Lemmas.TemperleyLieb.MarkovTrace
import Canon.Lemmas.TemperleyLieb.TensorLaws

/-!
# Tests for the elementary planar diagrams and the circles

Examples: the cup and the cap as matchings; the four composites of the two crossingless matchings of
four points on the top edge form two, one, one and two circles; the trace closure of the generator
on three strands has two circles. Non-example: the diagram on two strands with a cap below a cup is
not the identity. Properties: the identity is a unit for composition and forms no circles; a cap
above a cup is one circle; the two zigzags are straight; every diagram with two points on one edge
and none on the other is the cup or the cap; the number of circles is associative, and it is the
exponent of the loop value in the composition of the Temperley–Lieb category; the trace closure does
not see the order of two factors, is additive for diagrams side by side, and is the exponent of the
Markov trace; the number of circles of a meander is symmetric, and the meander with the identity is
the trace closure.
-/

namespace Published2.PlanarDiagramSanity

open PlanarDiagram TemperleyLiebB

variable {l m n p q : ℕ}

section identity

/-- The arcs of the identity diagram run from each bottom point to the top point above it. -/
theorem identity_bottom (i : Fin n) : (identity n).1 (Sum.inl i) = Sum.inr i :=
  rfl

/-- The identity diagram is a unit for composition, on both sides. -/
theorem identity_comp_comp_identity (a : Diagram m n) :
    ((identity m).comp a).comp (identity n) = a := by
  rw [identity, identity, Diagram.id_comp, Diagram.comp_id]

/-- Composition with the identity diagram forms no circles. -/
theorem circles_identity (a : Diagram m n) :
    circles (identity m) a = 0 ∧ circles a (identity n) = 0 :=
  ⟨Diagram.loops_id_left a, Diagram.loops_id_right a⟩

/-- The diagram on two strands that has a cap below a cup is not the identity diagram. -/
theorem comp_cap_cup_ne_identity : cap.comp cup ≠ identity 2 := by
  decide

/-- The unit of the Temperley–Lieb algebra is the identity diagram. -/
theorem single_identity (k : Type*) [CommRing k] (δ : k) :
    (Finsupp.single (identity n) 1 : Diagram n n →₀ k) = (1 : TL k δ n) :=
  rfl

end identity

section arcs

/-- The cup joins the two top points. -/
theorem cup_top : cup.1 (Sum.inr 0) = Sum.inr 1 := by
  decide

/-- The cap joins the two bottom points. -/
theorem cap_bottom : cap.1 (Sum.inl 0) = Sum.inl 1 := by
  decide

/-- The cup is the only diagram from no point to two points. -/
theorem eq_cup (a : Diagram 0 2) : a = cup := by
  revert a
  decide

/-- The cap is the only diagram from two points to no point. -/
theorem eq_cap (a : Diagram 2 0) : a = cap := by
  revert a
  decide

/-- The reflection of the cup is the cap. -/
theorem flip_cup : cup.flip = cap :=
  eq_cap _

/-- A cap above a cup is a circle. -/
theorem circles_cup_cap : circles cup cap = 1 := by
  decide

/-- The two zigzags of a cup and a cap are straight strands. -/
theorem zigzag :
    ((identity 1).tensor cup).comp (cap.tensor (identity 1)) = identity 1 ∧
      (cup.tensor (identity 1)).comp ((identity 1).tensor cap) = identity 1 := by
  decide

/-- The generator on two strands is a cup above a cap. -/
theorem comp_cap_cup : cap.comp cup = Diagram.cupCap 0 (by decide) := by
  decide

end arcs

section circles

/-- The circles formed by three diagrams do not depend on the order in which they are glued. -/
theorem circles_assoc (a : Diagram l m) (b : Diagram m p) (c : Diagram p q) :
    circles a b + circles (a.comp b) c = circles b c + circles a (b.comp c) :=
  Diagram.loops_assoc a b c

/-- In the Temperley–Lieb category each circle of a composite is replaced by the loop value. -/
theorem compose_single {k : Type*} [CommRing k] (δ : k) (a : Diagram l m) (b : Diagram m p) :
    compose δ (Finsupp.single a 1) (Finsupp.single b 1) =
      Finsupp.single (a.comp b) (δ ^ circles a b) := by
  rw [compose_single_single, mul_one, one_mul, circles]

/-- Circles of diagrams placed side by side are counted separately. -/
theorem circles_cup_tensor_cup : circles (cup.tensor cup) (cap.tensor cap) = 2 := by
  decide

end circles

section closure

/-- The trace closure of `n` vertical strands consists of `n` circles. -/
theorem traceCircles_identity (n : ℕ) : traceCircles (identity n) = n :=
  Diagram.closureLoops_id n

/-- The trace closure of the first generator on three strands has two circles. -/
theorem traceCircles_cupCap :
    traceCircles (Diagram.cupCap 0 (by decide) : Diagram 3 3) = 2 := by
  decide

/-- The trace closure of a composite does not see the order of the factors. -/
theorem traceCircles_comm (a : Diagram m n) (b : Diagram n m) :
    circles a b + traceCircles (a.comp b) = circles b a + traceCircles (b.comp a) :=
  Diagram.loops_add_closureLoops_comm a b

/-- The circles of the trace closures of two diagrams side by side add up. -/
theorem traceCircles_tensor (a : Diagram m m) (b : Diagram n n) :
    traceCircles (a.tensor b) = traceCircles a + traceCircles b :=
  Diagram.closureLoops_tensor a b

/-- The number of circles of the trace closure is the exponent of the Markov trace. -/
theorem markovTrace_single {k : Type*} [CommRing k] (δ : k) (a : Diagram n n) :
    markovTrace k δ n (Finsupp.single a 1 : Diagram n n →₀ k) = δ ^ traceCircles a := by
  have h : (Finsupp.lift k k (Diagram n n) fun a => δ ^ a.closureLoops) (Finsupp.single a 1) =
      δ ^ a.closureLoops := by
    simp
  exact h

end closure

section meander

/-- For diagrams with all points on the top edge the circles are those of the composite of one with
the mirror image of the other. -/
theorem meanderCircles_top (a b : Diagram 0 n) : meanderCircles a b = circles a b.flip := by
  rw [meanderCircles]
  suffices h : a.comp b.flip = identity 0 by rw [h, traceCircles_identity, Nat.add_zero]
  exact (by decide : ∀ c : Diagram 0 0, c = identity 0) _

/-- The two diagrams of a meander may be interchanged. -/
theorem meanderCircles_comm (a b : Diagram m n) : meanderCircles a b = meanderCircles b a := by
  have h := Diagram.flip_comp a b.flip
  rw [Diagram.flip_flip] at h
  rw [meanderCircles, meanderCircles, circles, circles, ← h, traceCircles, traceCircles,
    Diagram.closureLoops_flip, ← Diagram.loops_flip a b.flip, Diagram.flip_flip]

/-- The meander of a diagram and the identity diagram is the trace closure. -/
theorem meanderCircles_identity (a : Diagram n n) :
    meanderCircles a (identity n) = traceCircles a := by
  rw [meanderCircles, identity, Diagram.flip_id, circles, Diagram.loops_id_right, Diagram.comp_id,
    Nat.zero_add]

/-- The two crossingless matchings of four points, two neighbouring arcs and two nested arcs, form
two circles with themselves and one circle with each other. -/
theorem meanderCircles_four :
    let a : Diagram 0 4 := cup.tensor cup
    let b : Diagram 0 4 := cup.comp (((identity 1).tensor cup).tensor (identity 1))
    meanderCircles a a = 2 ∧ meanderCircles a b = 1 ∧ meanderCircles b b = 2 := by
  decide

end meander

end Published2.PlanarDiagramSanity
