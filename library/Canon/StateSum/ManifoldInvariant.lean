/-
The state sum invariant of a closed oriented 3-manifold, through a triangulation.
-/
import Canon.Manifold.FundamentalCycle
import Canon.StateSum.SingularManifoldInvariant
import Canon.Triangulation.FundamentalClass

/-!
# The state sum invariant of a closed oriented 3-manifold

The invariant of Barrett and Westbury is an invariant of oriented singular 3-manifolds,
complexes with ordered vertices and a set of positively ordered tetrahedra
(`StateSum.IsSingularManifoldInvariant`).  A closed oriented 3-manifold gets a value through a
simplicial decomposition: the vertices of a triangulation are numbered, which orders them, and
the orientation of the manifold singles out the orderings of the vertices of each tetrahedron
that are positive.  The state sum invariant of the manifold is the invariant of the oriented
singular manifold so obtained.  It is given here as a relation between an oriented manifold
and a scalar, as the Reshetikhin–Turaev invariant is.

## Main definitions

* `TriangulationB.Orientation.positiveOrderings`: the positively ordered tetrahedra of an
  oriented triangulation of dimension three.
* `TriangulationB.Orientation.singularChain`: the singular chain `∑ sign Δ • Δ` of an oriented
  triangulation.
* `StateSum.IsManifoldInvariant k C M o z`: the scalar `z` is the state sum invariant of the
  oriented manifold `(M, o)` for the finite semisimple spherical category `C` over `k`.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold

universe u u₁ v₁ w

namespace TriangulationB

variable {X : Type w} [TopologicalSpace X] {T : TriangulationB X}

/-- The positively ordered tetrahedra of an oriented triangulation of dimension three: the
orderings of the four vertices of a tetrahedron `Δ` that arise from the increasing order by a
permutation whose sign is the sign of `Δ`.  So the increasing order of the vertices of `Δ` is
positive exactly when `sign Δ = 1`, and the positive orderings of `Δ` form one class under even
permutations. -/
def Orientation.positiveOrderings (o : T.Orientation 3) : Set (Fin 4 → Fin T.numVertices) :=
  {p | ∃ (s : T.Simplex 3) (π : Equiv.Perm (Fin 4)),
    p = s.vertex ∘ π ∧ Equiv.Perm.sign π = o.sign s}

/-- The integral singular chain `∑ sign Δ • Δ` of an oriented triangulation of dimension `d`, a
finite integer combination of singular simplices: the sum over the `d`-simplices `Δ`, each taken
as a singular simplex in the increasing order of its vertices, with its sign as coefficient. -/
noncomputable def Orientation.singularChain {d : ℕ} (o : T.Orientation d) :
    AlgebraicTopology.singularChain X d :=
  ∑ s : T.Simplex d, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ)

end TriangulationB

namespace StateSum

variable (k : Type u) [Field k]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The scalar `z` is the state sum invariant (the Turaev–Viro invariant in the form of Barrett
and Westbury) of the closed oriented 3-manifold `(M, o)` for the spherical category `C` over the
field `k`, defined through the simplicial decompositions of `M`.

An oriented triangulation of `(M, o)` is a triangulation `T` of `M` with signs `ε(Δ) = ±1` on its
tetrahedra such that the chain `∑ ε(Δ) Δ`, each tetrahedron taken in the increasing order of its
vertices, is a fundamental cycle of `(M, o)`.  Its complex, with the `v` vertices ordered by
their numbering and an ordering of the vertices of `Δ` positive when it arises from the
increasing one by a permutation of sign `ε(Δ)`, may have an invariant of Barrett and Westbury
(`StateSum.IsSingularManifoldInvariant`), the state sum
`K⁻ᵛ ∑_ℓ Z(T, ℓ) ∏_e dim ℓ(e)` for a finite semisimple spherical category of dimension `K ≠ 0`.
The relation says that `z` is the one and only scalar obtained in this way: some oriented
triangulation of `(M, o)` gives `z`, and none gives another scalar.  So a manifold has at most
one invariant, whatever triangulation, numbering or simple objects one computes with.  That each
closed oriented 3-manifold has one is the theorem of Moise together with that of Barrett and
Westbury.  The normalisation is that of Barrett and Westbury: the 3-sphere has the invariant
`K⁻¹`.

See more: ohtsuki-problems-invariants p.136 ; ohtsuki-problems-invariants p.137
See more: kirillov-balsam-turaev-viro-extended-tqft p.1
Convention: Barrett and Westbury's basis-free form of the 6j state sum for a spherical category, on an oriented manifold; `z` is the one value of all decompositions, so no choice is made, and none exists unless `M` is compact of dimension three. -/
def IsManifoldInvariant (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (M : Type w) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) (z : k) : Prop :=
  ∀ z' : k, (∃ (T : TriangulationB M) (oT : T.Orientation 3),
    Manifold.IsFundamentalCycle o oT.singularChain ∧
      IsSingularManifoldInvariant k C T.complex.toPreAbstractSimplicialComplex
        oT.positiveOrderings z') ↔ z' = z

end StateSum
