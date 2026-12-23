/-
The quantum representations of the fundamental group of a surface, through point pushing.
-/
import Canon.QuantumRep.Basic
import Canon.Surface.PointPush.Map
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Quantum representations of surface groups

Let `S` be an oriented surface with a base point `x₀`.  Pushing the point `x₀` around loops
is a homomorphism from the fundamental group of `S` to the mapping class group of `S` with the
marked point `x₀`, and composing it with the quantum representations of that mapping class
group, for each colour of the marked point, gives the quantum representation of the surface
group studied by Koberda and Santharoubane and by Marché and Santharoubane.

The SU(2) theory at level `p = 2 r` is the theory at a primitive `2 p`-th root of unity `A`,
with the colours `0, …, r - 2`.  The representation at level `p` exists only at such a
parameter, so the parameter is taken among the primitive `4 r`-th roots of unity.

## Main definition

* `QuantumRep.surfaceGroupRep o x₀ r A γ`: the image of the class `γ` of the fundamental group
  under the quantum representation at level `p = 2 r`, at the primitive `4 r`-th root of unity
  `A`, one operator for each of the colours `0, …, r - 2` of the marked point.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S]

/-- The quantum representation of the fundamental group of the oriented surface `S` at level
`p = 2 r`, at a primitive `4 r`-th root of unity `A`.  The class `γ` of the fundamental group at
`x₀` is sent to the family, indexed by the colours `i = 0, …, r - 2` of the marked point `x₀`, of
the images of the point push of `γ` under the quantum representations, at the parameter `A`, of
the mapping class group of `S` with the marked point `x₀` coloured by `i`.  It is an element of
the product of the groups of automorphisms of the operator spaces.

The definition is kept for every manifold `S` without boundary.  Where the dimension of `S` is
not two, every factor is the identity; the spaces on which the factors act are then zero, unless
`x₀` is the only point of `S`.

See more: marche-santharoubane-asymptotics p.4
Convention: level p = 2r: A is any primitive 2p-th root of unity; i is the BHMV colour from 0, the source's n − 1; each factor acts by conjugation on operators, as `QuantumRep.rep`; no factor if r ≤ 1. S is any manifold without boundary: if dim S ≠ 2, each factor is the identity, of the zero space if S ≠ {x₀}.
-/
def surfaceGroupRep (o : Manifold.Orientation I S) (x₀ : S) (r : ℕ)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)}) (γ : FundamentalGroup S x₀) (i : Fin (r - 1)) :
    OperatorSpace o {x₀} A 0 (fun _ => (i : ℕ)) ≃ₗ[ℂ] OperatorSpace o {x₀} A 0 (fun _ => (i : ℕ)) :=
  rep o {x₀} A 0 (fun _ => (i : ℕ))
    (Surface.Mod.pointPush o x₀ BoundarylessManifold.isInteriorPoint γ)

end QuantumRep
