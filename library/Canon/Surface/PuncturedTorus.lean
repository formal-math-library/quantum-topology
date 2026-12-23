/-
The once-punctured torus as an open subset of the torus `Circle × Circle`.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Sets.Opens

/-!
# The once-punctured torus

The closed torus is `Circle × Circle`, the product of two copies of the unit circle of `ℂ`.
Removing one point gives the once-punctured torus.  The point removed here is `(1, 1)`, the image
of the four corners of the unit square under `(s, t) ↦ (exp (2πis), exp (2πit))`, so the surface
is the square without its corners with opposite sides glued.

## Main definitions

* `Surface.puncturedTorus`: the once-punctured torus, an open subset of `Circle × Circle`.

As an open subset of a manifold it carries Mathlib's charts of an open submanifold.  The
inclusion into `Circle × Circle` fills the puncture back in.  An orientation is separate data:
every orientation of the torus restricts to exactly one orientation of the punctured torus.
-/

namespace Surface

/-- The once-punctured torus: the open subset of the torus `Circle × Circle` consisting of all
points other than `(1, 1)`, the neutral element of the group `Circle × Circle`.  It is a surface
without a chosen orientation.

See more: hiatt-quantum-traces p.14
See more: takenov-small-surfaces p.4
See more: bullock-przytycki-multiplicative p.2
Convention: the hole is a puncture, one removed point; this is the interior of the torus with one boundary circle of Bullock and Przytycki. The surface is given without an orientation: where a source orients it, the orientation is separate data, restricted from an orientation of the torus. -/
def puncturedTorus : TopologicalSpace.Opens (Circle × Circle) :=
  ⟨{x | x ≠ 1}, isOpen_ne⟩

end Surface
