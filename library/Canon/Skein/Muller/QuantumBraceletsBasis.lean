/-
The quantum bracelets basis of the skein algebra of a marked surface.
-/
import Canon.Skein.Muller.QuantumBracelet

/-!
# The quantum bracelets basis

Let `(S, P)` be a marked surface and `Sk_q(S, P)` its skein algebra, in the sense of Muller, at
a parameter `q = v ^ 2` with a given square root `v`.  A simple diagram of the surface is, up to
isotopy, an integer lamination: its curves are the curves of the diagram up to parallelism, and
the weight of a curve counts its parallel copies.  Each simple diagram has one bracelet element
in `Sk_q(S, P)`, and the quantum bracelets basis is the set of these elements.

## Main definitions

* `Skein.MullerSkein.quantumBraceletsBasis o P R v`: the set of the bracelet elements of the
  simple diagrams of `(S, P)` in the skein algebra over `R` at `q = v ^ 2`.
-/

open scoped Manifold ContDiff

namespace Skein

namespace MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- The *quantum bracelets basis* of the skein algebra of the marked surface `(S, P)`, over `R`
at the parameter `q = v ^ 2`: the set of the bracelet elements of the simple diagrams of
`(S, P)`.

A simple diagram is recorded, up to isotopy, by the integer lamination `μ` of its curves
(`MarkedSurface.IsIntegerLamination`): the curves of `μ` are the loops and the arcs of the
diagram, one for each family of parallel copies, and the weight `μ C` is the number of copies
of `C`.  The bracelet element of the diagram is the class of Muller of the bracelet of `μ`
(`Skein.MullerSkein.IsBraceletClass`).  It is the product of

* the class `⟨A⟩` of the part `A` of the diagram that consists of its arcs, and
* the elements `T_k(⟨C⟩)`, for the loops `C` of the diagram with their numbers `k` of copies,

where `T_k` is the Chebyshev polynomial with `T_0 = 2`, `T_1 = z`, `T_(k+1) = z T_k - T_(k-1)`.
The class `⟨A⟩` is the class of Muller of the diagram `A`, with all its ends at a marked point
at one height: it is `v ^ n` times the product of the classes of the arcs of `A`, each to the
power of its number of copies, where `n` is the exponent of Muller of this product.

The basis is given as a set of elements of the skein algebra, and not as a family: the
diagrams that index the family of the source are the integer laminations `μ` of the
definition, and a lamination has at most one bracelet element.  That the set is a basis of the
skein algebra is asserted in the source; the definition does not use it.

See more: thurston-positive-basis-skein p.6
See more: thurston-positive-basis-skein p.5
See more: thurston-positive-basis-skein p.6
See more: muller-skein-cluster-marked-surfaces p.14
Convention: Muller's ground ring contains `q ^ (1/2)`: it is the unit `v`, and the algebra is at `q = v ^ 2`; the basis is the set of its members, one for each simple diagram, given by its integer lamination of parallel copies; the class `⟨A⟩` of the arcs is Muller's, `v ^ n` times their ordered product. -/
def quantumBraceletsBasis (R : Type*) [CommRing R] (v : Rˣ) : Set (MullerSkein o P R (v ^ 2)) :=
  {x | ∃ μ : Set S →₀ ℕ, IsBraceletClass o P R v μ x}

end MullerSkein

end Skein
