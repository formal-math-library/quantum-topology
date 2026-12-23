/-
The blackboard framing of planar sets, and the framing of a link against its blackboard framing.
-/
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.FramedComponent

/-!
# The blackboard framing

A link diagram in the plane `z = 0` of `ℝ³` carries a framing, its blackboard framing: the field of
vectors perpendicular to the plane.  A framed link with the same projection differs from it by a
number of full twists.

## Main definitions

* `Published2.BlackboardFraming.planarLift X`: the points of the planar set `X`, placed in the plane
  `z = 0` with the vertical framing vector.
* `Published2.BlackboardFraming.IsFramingShift K t`: the framing of the link `K` has `t` more
  positive twists than the blackboard framing.
-/

noncomputable section

namespace Published2

namespace BlackboardFraming

/-- The **blackboard framing of a crossingless diagram** `X` in the plane, for instance of a family
of disjoint simple closed curves: the set of the framed points `((x, y, 0), (0, 0, 1))` for `(x, y)`
in `X`.  A framed point of `ℝ³` is a point with a framing vector there; here the points lie in the
plane `z = 0` and the vectors are perpendicular to it.

See more: frohman-kb-structure p.4
See more: le-murakami-universal-vk p.6
See more: cdm-vassiliev-book p.268
Convention: diagrams lie in the plane `z = 0` and the framing vector is `(0, 0, 1)`; the first source draws them in the plane `y = 0` and takes `(0, -1, 0)`. The set `X` stands for a diagram away from its double points; near them the lift of a diagram leaves the plane. -/
def planarLift (X : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  (fun x => (!₂[x 0, x 1, 0], EuclideanSpace.single 2 1)) '' X

variable {n : ℕ}

/-- The integer `t` is the **number of positive twists by which the framing of `K` exceeds the
blackboard framing**.  The framed link `K` of `ℝ³` is projected along the third axis, and `B` is the
same link with the blackboard framing of the projection, the constant vertical field.  A positive
full twist of the field about a component raises the self-linking number of this component by one,
so `t` is the sum over the components of the self-linking number for the field of `K` minus the one
for the field of `B`.  There is such a `t` only if `K` has no vertical tangent line.

See more: przytycki-skein-modules-handbook p.30
Convention: here the surface is the plane and a framing is a field of vectors, so that the number is an integer; the projection is an immersion and need not be generic. -/
def IsFramingShift (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (t : ℤ) : Prop :=
  ∃ (B : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (k b : Fin n → ℤ),
    B.IsBlackboard ∧ B.toLink = K.toLink ∧ (∀ i, (K.component i).IsSelfLinkingNumber (k i)) ∧
      (∀ i, (B.component i).IsSelfLinkingNumber (b i)) ∧ t = ∑ i, (k i - b i)

end BlackboardFraming

end Published2
