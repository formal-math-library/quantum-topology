import Canon.Lemmas.CWComplex.SingularComparison

/-!
# Singular chains over the group ring

A group that acts on a space acts on its singular chains, which so become modules over the group
ring.  The main case is a covering space with its covering transformations.
-/

universe u v w

namespace Published2.EquivariantChains

/-- **The singular chain complex of a space `E` over the group ring.**  The group `G` acts on `E` by
homeomorphisms, for instance as the group of covering transformations of a covering.  An element `g`
of `G` sends a singular simplex `σ` to `g ∘ σ`.  By linearity the singular chains of `E` with
coefficients in `R` become modules over `R[G]`, and the boundary maps are linear over `R[G]`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.110.
See more: May, A Concise Course in Algebraic Topology; Löh, Group Cohomology & Bounded Cohomology;
Friedl–Nagel–Orson–Powell, A survey of the foundations of four-manifold theory in the topological
category, arXiv:1910.07372, Definition A.2
Convention: left modules, for every action by homeomorphisms; a standard treatment has the right action of the fundamental group on the universal covering. -/
noncomputable def singularChainComplex (R : Type v) [CommRing R] (E : Type u) [TopologicalSpace E]
    (G : Type w) [Group G] [MulAction G E] [ContinuousConstSMul G E] :
    ChainComplex (ModuleCat.{max u v} (MonoidAlgebra R G)) ℕ :=
  Topology.RelCWComplex.equivariantSingularComplex R E G

end Published2.EquivariantChains
