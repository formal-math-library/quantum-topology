/-
The Kauffman skein algebra of a surface with boundary, in the form of Bonahon and Wong: framed
tangles without states, multiplied by superposition.
-/
import Canon.Skein.TangleAlgebra
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# The Kauffman skein algebra of a surface with boundary

Take a surface `S` with an orientation, possibly with boundary, a commutative ring `k` of
coefficients and a unit `A` of `k`.  The framed tangles of the thickened surface whose end points
lie over the boundary of `S`, with vertical framing there and distinct heights over each
boundary component, taken up to isotopy and modulo the relation of Kauffman triples and the
trivial loop relation, form a `k`-module: `Skein.TangleSkein`, for the boundary as end locus and
the one-point type of labels, so that the ends carry no state.  Superposition, in which the first
factor lies below the second, makes it an algebra with the class of the empty tangle as unit:
the Kauffman skein algebra `S^A(S)` of Bonahon and Wong.  Here the module and this product are
put together as one object of Mathlib's category of `k`-algebras.

## Main definitions

* `Skein.BonahonWongSkeinAlgebra o k A`: the Kauffman skein algebra of the surface, an algebra
  over `k`.
* `Skein.BonahonWongSkeinAlgebra.mk o k A K`: the class `[K]` of a framed tangle `K` of the
  thickened surface with ends over the boundary.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The **Kauffman skein algebra** `S^A(S)` of the oriented surface `S`, with or without
boundary, over the commutative ring `k` at the unit `A`, in the form of Bonahon and Wong.  Its
underlying `k`-module is `Skein.TangleSkein o (I.boundary S) Unit k A`: the free module on the
isotopy classes of the framed tangles of the thickened surface `S × ℝ` whose end points lie over
the boundary of `S`, with vertical upward framing there and pairwise distinct heights over each
component of the boundary, the ends carrying no state, divided by the relations
`[K₁] = A⁻¹ [K₀] + A [K∞]`, one for each Kauffman triple (a crossing `K₁`, its smoothing `K∞`
which merges the two regions that the upper strand sweeps when it turns counterclockwise onto
the lower one, and its other smoothing `K₀`), and `[K ⊔ O] = -(A² + A⁻²) [K]`, one for each
tangle `K` and each union of `K` with a trivial loop `O`.  Its product is superposition: the
class of `K₁` times the class of `K₂` is the class of the tangle made of `K₁` below `K₂`,
extended bilinearly; this is the opposite of the stacking product of `Skein.TangleSkein`, which
puts its first factor above.  Its unit is the class of the empty tangle.

See more: bonahon-wong-quantum-traces p.9
See more: bonahon-wong-quantum-traces p.10
Convention: framed tangles are bands whose width is the framing; `S × ℝ` replaces `S × (0, 1)`; the loop relation is imposed on every union of a tangle with a trivial loop, the source's generator being the case of the empty tangle; `k` is any commutative ring, `A` a unit; `S` any oriented manifold. -/
def BonahonWongSkeinAlgebra (o : Manifold.Orientation I S) (k : Type*) [CommRing k] (A : kˣ) :
    AlgCat k :=
  AlgCat.of k (TangleSkein o (I.boundary S) Unit k A)ᵐᵒᵖ

/-- The class `[K]` of a framed tangle `K` of the thickened surface, with ends over the boundary
and without states, in the Kauffman skein algebra of Bonahon and Wong. -/
def BonahonWongSkeinAlgebra.mk (o : Manifold.Orientation I S) (k : Type*) [CommRing k] (A : kˣ)
    (K : StatedTangle I (I.boundary S) Unit) : BonahonWongSkeinAlgebra o k A :=
  MulOpposite.op (TangleSkein.mk o (I.boundary S) Unit k A K)

end Skein
