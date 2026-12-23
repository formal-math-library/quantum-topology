/-
The Turaev–Viro invariant of a triangulated 3-manifold at an odd level, with the factor of the
Betti numbers.
-/
import Canon.TuraevViro.Colouring
import Canon.QuantumGroup.QNumber
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Turaev–Viro invariant at an odd level

For an odd level `r ≥ 3` and `q = e^(2πi/r)`, the Turaev–Viro invariant `TV_r(M)` of a compact
3-manifold `M` is computed from a triangulation `T` of `M`, which may be partially ideal: it is
the state sum over the admissible colourings of the edges of `T` by the even colours
`0, 2, …, r - 3`, the tetrahedra being weighted by quantum `6j`-symbols, times a power of `2`
given by the second Betti number of `M` with coefficients `ℤ/2` and the number of the components
of `M` without boundary.

## Main definitions

* `TuraevViro.GluedTetrahedra.invariantOdd`: the number `TV_r(M)` computed on the triangulation
  `T`.

The helpers `TuraevViro.GluedTetrahedra.truncationTriangles` and
`TuraevViro.GluedTetrahedra.numClosedComponents` give the boundary that the truncation triangles
of `T` form in `M` and the number of the components of `M` that do not meet it.
-/

open QuantumGroup

namespace TuraevViro

namespace GluedTetrahedra

/-- The union of the truncation triangles of the triangulation `T` of `M`: the points of `M`
coming from a point of a tetrahedron on the cut `x a = 2 / 3` at one of its ideal vertices `a`.
When `M` is a manifold this is its boundary. -/
def truncationTriangles {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) : Set M :=
  {x | ∃ (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) (a : Fin 4),
    T.ideal t a ∧ (p : Fin 4 → ℝ) a = 2 / 3 ∧ T.homeo (Quot.mk _ ⟨t, p⟩) = x}

/-- The number of the connected components of `M` that contain no point of a truncation triangle
of the triangulation `T`: the components of `M` without boundary.  It is `0` if there are
infinitely many. -/
noncomputable def numClosedComponents {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) :
    ℕ :=
  Nat.card {C : ConnectedComponents M //
    ∀ x : M, ConnectedComponents.mk x = C → x ∉ T.truncationTriangles}

/-- The Turaev–Viro invariant `TV_r(M)` of odd level `r` of a space `M` with a triangulation `T`
by glued tetrahedra, which may be ideal or partially ideal, at `q = e^(2πi/r)`:

`TV_r(M) = 2^(b₂ - b₀) η_r^(2|V|) ∑_{c ∈ A_r} ∏_{e ∈ E} |e|_c ∏_Δ |Δ|_c`.

Here `b₂` is the dimension of `H₂(M; ℤ/2)`, `b₀` the number of the components of `M` that meet no
truncation triangle, `V` the set of the vertices that are not ideal and `η_r = 2 sin(2π/r) / √r`.
The sum is over the colourings `c : E → {0, 2, …, r - 3}` of the edges that are admissible on every
tetrahedron; an edge has the weight `(-1)^(c e) [c e + 1]`, a tetrahedron the quantum `6j`-symbol of
the colours of its edges `e₀₁, e₀₂, e₁₂, e₂₃, e₁₃, e₀₃`.

Two values in the source, `(r - 1)/2` for the interval bundle over the Klein bottle and `η_r²` for
the 3-sphere, come from an identity that holds only without the factor `2^(b₂ - b₀)`, which
`invariantSO3` lacks; the source's formula, followed here, gives `r - 1` and `η_r² / 2`.

See more: detcherry-kalfagianni-gromov-norm p.7
See more: detcherry-kalfagianni-gromov-norm p.8
See more: kirillov-balsam-turaev-viro-extended-tqft p.17
Convention: where the source's formula and its list of values differ (the interval bundle over the Klein bottle) the formula is followed; `b₂` is the `finrank`, `0` if infinite; computed on the given triangulation; outside the source's domain (even `r`, `M` not an orientable 3-manifold) the formula is kept; a component has no boundary when it meets no truncation triangle; that the number depends on `M` only is a theorem. -/
noncomputable def invariantOdd {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M) (r : ℕ) :
    ℂ :=
  2 ^ ((Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) : ℤ) -
        T.numClosedComponents) *
    ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ^ (2 * Nat.card T.Vertex) *
      ∑ c ∈ (T.admissibleColourings r).filter fun c => ∀ e, Even (c e),
        (∏ e : T.Edge, (-1 : ℂ) ^ c e * QuantumGroup.qInt (turaevViroRoot r) (c e + 1)) *
          ∏ t : T.Tet, turaevViroSixJSymbol r (T.colour c t 0 1 (by decide))
            (T.colour c t 0 2 (by decide)) (T.colour c t 1 2 (by decide))
            (T.colour c t 2 3 (by decide)) (T.colour c t 1 3 (by decide))
            (T.colour c t 0 3 (by decide))

end GluedTetrahedra

end TuraevViro
