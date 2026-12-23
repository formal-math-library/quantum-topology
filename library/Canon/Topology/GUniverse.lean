import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.SetTheory.Cardinal.Basic

/-!
# `G`-universes

For a topological group `G`, a `G`-universe is a real inner product space `U` of countably
infinite dimension on which `G` acts by linear isometries, which is the union of its
finite-dimensional `G`-invariant subspaces and carries the colimit topology over them, which
contains a nonzero trivial representation, and which contains every nonzero finite-dimensional
subrepresentation infinitely often. Universes index the spectra of equivariant stable homotopy
theory.

## Main definitions

* `Topology.GUniverse G U`: the structures of a `G`-universe on the inner product space `U`.
-/

open scoped RealInnerProductSpace

namespace Topology

/-- A `G`-universe, for a topological group `G`: a real inner product space `U` of countably
infinite dimension with an action of `G` by linear isometries such that

* every vector of `U` lies in a finite-dimensional `G`-invariant subspace, on which `G` acts
  continuously, so that `U` is the union of its finite-dimensional subrepresentations;
* `U` carries the topology `topology`, the colimit topology over its finite-dimensional
  `G`-invariant subspaces: a subset of `U` is open when its intersection with every such
  subspace `V` is open in `V`;
* some nonzero subspace of `U` consists of vectors fixed by `G`, a nonzero trivial
  subrepresentation;
* for every nonzero finite-dimensional `G`-invariant subspace `V` of `U` there are infinitely
  many pairwise orthogonal `G`-invariant subspaces `W 0`, `W 1`, … of `U`, each isomorphic to `V`
  by a `G`-equivariant linear isomorphism.

Convention: `G` is any group with a topology, not only a compact Lie group; continuity of the action on the finite-dimensional invariant subspaces is stated as continuity of every orbit map `g ↦ g u` for the norm of `U`, and the type `U` keeps the norm topology of its inner product as its instance, the colimit topology being the field `topology`.

See more: lms-equivariant-stable p.11
See more: lms-equivariant-stable p.11 -/
structure GUniverse (G : Type*) [Group G] [TopologicalSpace G]
    (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] where
  /-- The action of `G` on `U` by linear isometries. -/
  act : G →* (U ≃ₗᵢ[ℝ] U)
  /-- Every orbit map `g ↦ g u` is continuous. -/
  continuous_act : ∀ u, Continuous fun g => act g u
  /-- The dimension of `U` is countably infinite. -/
  rank_eq : Module.rank ℝ U = Cardinal.aleph0
  /-- Every vector lies in a finite-dimensional `G`-invariant subspace. -/
  exists_mem : ∀ u : U, ∃ V : Submodule ℝ U, FiniteDimensional ℝ V ∧
    (∀ g, ∀ v ∈ V, act g v ∈ V) ∧ u ∈ V
  /-- The colimit topology of `U`. -/
  topology : TopologicalSpace U
  /-- The topology of `U` is the colimit topology over the finite-dimensional `G`-invariant
  subspaces, each with its topology as a subspace of the normed space `U`. -/
  topology_eq : topology = ⨆ (V : Submodule ℝ U) (_ : FiniteDimensional ℝ V)
    (_ : ∀ g, ∀ v ∈ V, act g v ∈ V), TopologicalSpace.coinduced V.subtype
      (TopologicalSpace.induced V.subtype UniformSpace.toTopologicalSpace)
  /-- Some nonzero subspace consists of fixed vectors. -/
  exists_trivial : ∃ V : Submodule ℝ U, V ≠ ⊥ ∧ ∀ g, ∀ v ∈ V, act g v = v
  /-- Every nonzero finite-dimensional invariant subspace has infinitely many pairwise
  orthogonal invariant copies. -/
  exists_copies : ∀ V : Submodule ℝ U, V ≠ ⊥ → FiniteDimensional ℝ V →
    (∀ g, ∀ v ∈ V, act g v ∈ V) →
    ∃ W : ℕ → Submodule ℝ U, (∀ n g, ∀ w ∈ W n, act g w ∈ W n) ∧
      Pairwise (fun m n => W m ⟂ W n) ∧
      ∀ n, ∃ e : V ≃ₗ[ℝ] W n, ∀ g (v : V) (hv : act g v ∈ V),
        (e ⟨act g v, hv⟩ : U) = act g (e v)

end Topology
