/-
The maps of Floer groups that belong to the moves between Heegaard pairs.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.FloerAnalysis.Naturality.SmallPerturbation

/-!
# The maps of moves

Any two Heegaard pairs of a based three-manifold, diagrams with their analytic data, are joined by a
sequence of moves, and each move has an isomorphism of Floer groups.  The composites of these
isomorphisms are the canonical isomorphisms of naturality.

The map of a move is defined by counts of holomorphic curves for a choice of further data, so it is
a theorem that there is one and that it does not depend on the choice.  Here a move has a set of
maps, those for all choices.

## Main definitions

* `StatementNotions.IsMoveMaps n n' M`: the set `M` consists of the maps of one move from `n` to `n'`.
-/

open FloerAnalysis HeegaardFloer

open scoped Manifold ContDiff Polynomial

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The set `M` consists of *the maps of a move*: there is a single move from the Heegaard pair at
the vertex `n` to the one at `n'`, and `M` is the set of the maps of Floer groups assigned to it.
These maps `Ψ` are the ones that the chain maps `Φ` between the Floer complexes of the two pairs
induce on homology (`StatementNotions.IsMoveMaps.eq_setOf_inducesOnHomology`).  This relation keeps
nothing else of the chain maps, as it is made for the naturality of the groups.  Involutive Floer
homology needs their classes up to chain homotopy, for which there is
`StatementNotions.IsNaturalityMap`.  The moves and their maps are:

* a diffeomorphism isotopic to the identity, with its tautological map;
* with the diagram fixed, another path of almost complex structures, with its continuation maps, or
  a change of the complex structure and the path through regular choices, under which the complex
  remains unchanged, with the map `[x, i] ↦ [x, i]`;
* isotopies and handleslides of the upper or of the lower circles, with their triangle maps;
* a stabilisation of a strongly admissible diagram with a long neck, with the map that a
  stabilisation map `φ` of complexes induces: `x ↦ x × {p}`, for the common point `p` of the two new
  circles, followed by the map of a family from the stretched path to that of `n'`.

A move made backwards, as a destabilisation, has the inverse isomorphisms.

See more: hendricks-manolescu-involutive-heegaard-floer p.10 ; ozsvath-szabo-holomorphic-disks p.50 ; ozsvath-szabo-holomorphic-disks p.91 ; jtz-naturality-mapping-class p.98 ; jtz-naturality-mapping-class p.113
Convention: maps Ψ of F₂-homology; stabilised diagrams are strongly admissible (p.91), others after isotopies; regular choices join all complex structures, keeping the complex (p.50); isotopies have triangle maps (JTZ p.100); nearly symmetric families continue stretched paths (p.95); a theorem: one map per move -/
inductive IsMoveMaps : ∀ n n' : FloerVertex X f s,
    Set (n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) → Prop
  /-- A diffeomorphism isotopic to the identity. -/
  | diffeomorphism {n n' : FloerVertex X f s} (d : BasedDiffeomorphism X X)
      (hd : d.IsIsotopicToId) (image : n.IsImage d n') :
      IsMoveMaps n n' {m | IsTautologicalMap d f s s n.diagram n.path n'.diagram n'.path m}
  /-- A change of the path of almost complex structures. -/
  | continuation {n : FloerVertex X f s} {J : n.diagram.StructurePath}
      (hJ : J ∈ GenericPaths n.diagram) :
      IsMoveMaps n { n with path := J, mem_generic := hJ }
        {m | IsContinuationMap n.diagram Set.univ f s n.path J m}
  /-- A change of the complex structure of the surface and of the path through regular choices. -/
  | perturbation {n n' : FloerVertex X f s}
      (hs : AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface)
      (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h) :
      IsMoveMaps n n' {m | InducesOnHomology (sameGenerators f s h) m}
  /-- Isotopies and handleslides of the upper circles. -/
  | upper {n n' : FloerVertex X f s}
      (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path) :
      IsMoveMaps n n' {m | σ.IsMap m}
  /-- Isotopies and handleslides of the lower circles. -/
  | lower {n n' : FloerVertex X f s}
      (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path) :
      IsMoveMaps n n' {m | σ.IsMap m}
  /-- A stabilisation with a long neck. -/
  | stabilisation {n n' : FloerVertex X f s} (K : StabilisationDatum n.diagram n.path)
      (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s) (ε : ℝ)
      (J' : n'.diagram.StructurePath) (stretched : IsStretchedStabilisation K ε n'.diagram J')
      (long : IsLongNeck K ε s J') (φ : n.Chains →ₗ[ZMod 2] n'.Chains)
      (hφ : IsStabilisationChainMap n n' K ε J' φ) :
      IsMoveMaps n n' {m | InducesOnHomology φ m}
  /-- A move made backwards. -/
  | symm {n n' : FloerVertex X f s} {M : Set (n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup)}
      (h : IsMoveMaps n n' M) :
      IsMoveMaps n' n {m | ∃ e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup,
        e.toLinearMap ∈ M ∧ m = e.symm.toLinearMap}

end StatementNotions
