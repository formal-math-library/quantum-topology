/-
The framed link algebra of a surface with boundary, in the form of Bonahon and Wong: the free
module on the isotopy classes of framed links, multiplied by superposition.
-/
import Canon.Skein.TangleMonoid
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The framed link algebra of a surface

Take a surface `S`, possibly with boundary, and a commutative ring `k` of coefficients.  The
framed links of the thickened surface are its framed tangles whose end points lie over the
boundary of `S`, with vertical upward framing there and distinct heights over each boundary
component; they carry no state.  Their isotopy classes form a monoid under superposition, in
which the first factor is placed below the second, with the class of the empty link as unit.
The framed link algebra `K(S)` of Bonahon and Wong is the monoid algebra of this monoid: the free
`k`-module on the isotopy classes, with the product that extends superposition bilinearly.  Here
it is an object of Mathlib's category of `k`-algebras.  No relation between links is imposed:
the Kauffman skein algebra `Skein.BonahonWongSkeinAlgebra` is a quotient of it.

## Main definitions

* `Skein.FramedLinkAlgebra I S k`: the framed link algebra of the surface `S`, an algebra over
  `k`.
* `Skein.FramedLinkAlgebra.mk I S k K`: the basis element `[K]` of a framed link `K`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The **framed link algebra** `K(S)` of the surface `S`, with or without boundary, over the
commutative ring `k`, in the form of Bonahon and Wong.  A framed link is a compact framed
unoriented one-dimensional submanifold of the thickened surface `S × ℝ` whose end points lie
over the boundary of `S`, with vertical upward framing there and pairwise distinct heights over
each component of the boundary: an element of `Skein.StatedTangle I (I.boundary S) Unit`, the
ends carrying no state.  Two framed links are identified when an isotopy through framed links
joins them.  The algebra is the free `k`-module on the isotopy classes, and its product is
superposition, extended bilinearly: the basis element of `K₁` times the basis element of `K₂` is
the basis element of the link made of `K₁` below `K₂`.  The isotopy classes form a monoid under
stacking, which puts its first factor above; superposition is the opposite product, and the
algebra is the monoid algebra of the opposite monoid.  Its unit is the basis element of the
empty link.

See more: bonahon-wong-quantum-traces p.9
See more: bonahon-wong-quantum-traces p.10
Convention: framed links are bands whose width is the framing; `S × ℝ` replaces `S × (0, 1)`; `k` is any commutative ring, the complex numbers in the source; `S` is any manifold with boundary, not only a punctured surface of the source, and needs no orientation. -/
def FramedLinkAlgebra (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (k : Type*) [CommRing k] : AlgCat k :=
  AlgCat.of k (MonoidAlgebra k (StatedTangle.Class I (I.boundary S) Unit)ᵐᵒᵖ)

/-- The basis element `[K]` of the framed link algebra given by a framed link `K` of the
thickened surface: the isotopy class of `K`. -/
def FramedLinkAlgebra.mk (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (k : Type*) [CommRing k]
    (K : StatedTangle I (I.boundary S) Unit) : FramedLinkAlgebra I S k :=
  MonoidAlgebra.of k (StatedTangle.Class I (I.boundary S) Unit)ᵐᵒᵖ (MulOpposite.op (Quot.mk _ K))

end Skein
