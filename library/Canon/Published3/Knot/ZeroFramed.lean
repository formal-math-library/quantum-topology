/-
Framed links in Euclidean 3-space whose components all have framing number zero.
-/
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.FramedComponent

/-!
# Zero-framed links

The framing number of a component of a framed link in `ℝ³` is its self-linking number, the linking
number of the component with its copy pushed a little along the field.

## Main definitions

* `Published3.FramedLink.IsZeroFramed L`: every component of the framed link `L` has framing
  number `0`.
-/

namespace Published3.FramedLink

/-- The framed link `L` in `ℝ³` is 0-framed: each of its components, taken with its own field as a
framed knot, has self-linking number `0`.  The linking numbers of different components do not
matter.  The empty link is 0-framed.

See more: cdm-vassiliev-book p.32
See more: habiro-unified-wrt p.5
Convention: a framing is a field as in `Knot.FramedLink`, and its integer is the self-linking number of the component; a link is 0-framed when all of its components are. -/
def IsZeroFramed {n : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ i, (L.component i).IsSelfLinkingNumber 0

end Published3.FramedLink
