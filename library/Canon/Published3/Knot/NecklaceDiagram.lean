/-
The surgery diagrams of torus bundles in the form of a necklace.
-/
import Canon.Braid.LabelledClosure
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.FramedComponent
import Canon.Published3.Braid.NecklaceBraid

/-!
# Necklace diagrams

A torus bundle over the circle has a surgery diagram in the form of a necklace: a closed chain of
framed rings around an axis.  With two rings and framings `0` the diagram is that of the Borromean
rings and the manifold is the three-dimensional torus.

## Main definitions

* `Published3.FramedLink.IsNecklaceDiagram m ε δ a L`: the framed link `L` is a necklace.
-/

namespace Published3.FramedLink

/-- The framed link `L` in `ℝ³` is a necklace of `2 m` rings around an axis, the closure of the
necklace braid.  The component `0` is the axis and the components `1, …, 2 m` are the rings, whose
clasps have the signs `ε` and `-ε` in turn; the last clasp is led around the axis `δ` times.  The
framing of the component `i` is the integer `a i`, its self-linking number.

When `m ≥ 1`, `ε` and `δ` are `1` or `-1` and the axis has framing `0`, this is the framed link of a
plumbing of disc bundles along a cycle, with the framings of the rings as Euler numbers, and so the
surgery diagram of a torus bundle over the circle.

See more: standard notion (R. E. Gompf and A. I. Stipsicz, 4-Manifolds and Kirby Calculus, Section 6.1, for the link; W. D. Neumann, A calculus for plumbing, Section 6, for the torus bundles)
Convention: the clasps and the axis are those of `Published3.necklaceBraid`. The framing curves are only asked to have the given linking numbers with the components. -/
def IsNecklaceDiagram (m : ℕ) (ε δ : ℤ) (a : Fin (2 * m + 1) → ℤ)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) (2 * m + 1)) : Prop :=
  (∃ w, Braid.BraidGroup.mk (2 * m + 1) (FreeGroup.mk w) = necklaceBraid m ε δ ∧
    Braid.IsLabelledClosure w id L.toLink) ∧
    ∀ i, (L.component i).IsSelfLinkingNumber (a i)

end Published3.FramedLink
