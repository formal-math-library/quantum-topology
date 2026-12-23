/-
The cellular chain complex of the universal covering of the circle.
-/
import Canon.Lemmas.CWComplex.CircleTorsion

/-!
# The cellular chain complex of the universal covering of the circle

The circle has a cell structure with one vertex and one edge.  The cells of its universal covering
are the translates of one vertex and of the edge from this vertex to its translate by the generator
`t` of the fundamental group.

## Main definitions

* `Published2.CircleCovering.chainComplex t`: the chain complex `ℤ[G] → ℤ[G]`, whose differential
  is the multiplication by `t - 1`.
* `Published2.CircleCovering.basis t`: its basis, one cell in degree `0` and one in degree `1`.
-/

open CategoryTheory UnitAddCircle

namespace Published2.CircleCovering

universe u

variable {G : Type u} [Group G]

/-- The boundary map from the chains of degree `n + 1` to those of degree `n`: the edge goes to
`t - 1` times the vertex. -/
noncomputable def boundary (t : G) : ∀ n, (Fin (cellCount (n + 1)) → MonoidAlgebra ℤ G)
    →ₗ[MonoidAlgebra ℤ G] (Fin (cellCount n) → MonoidAlgebra ℤ G)
  | 0 => Matrix.vecMulLinear !![MonoidAlgebra.of ℤ G t - 1]
  | _ + 1 => 0

/-- The **cellular chain complex of the circle with coefficients in a group ring** `ℤ[G]`, for the
cell structure with one vertex and one edge and the homomorphism from `π₁(S¹)` to `G` that sends the
generator to `t`: the complex `0 → ℤ[G] → ℤ[G] → 0` in the degrees `1` and `0`, whose differential
is the multiplication by `t - 1`.  When `G` is infinite cyclic with generator `t`, this is the
cellular chain complex of the universal covering of the circle, a complex over `ℤ[t, t⁻¹]`.

See more: chl-knot-concordance-higher p.11
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.113.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, Section 5.2, Example (the circle)
Convention: the chains are left modules over `ℤ[G]`, so the differential is `x ↦ x (t - 1)`; Cochran, Harvey and Leidy, whose chains are right modules, multiply on the left. -/
noncomputable def chainComplex (t : G) : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ :=
  ChainComplex.of
    (fun n => ModuleCat.of (MonoidAlgebra ℤ G) (Fin (cellCount n) → MonoidAlgebra ℤ G))
    (fun n => ModuleCat.ofHom (boundary t n)) (fun _ => Limits.zero_comp)

/-- The **cellular basis** of the chain complex of the circle, which makes it a based chain complex:
a lift of the vertex in degree `0`, and in degree `1` the lift of the edge that starts there.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.113.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, Section 5.2, Example (the circle) -/
noncomputable def basis (t : G) (n : ℕ) :
    Module.Basis (Fin (cellCount n)) (MonoidAlgebra ℤ G) ((chainComplex t).X n) :=
  Pi.basisFun (MonoidAlgebra ℤ G) (Fin (cellCount n))

end Published2.CircleCovering
