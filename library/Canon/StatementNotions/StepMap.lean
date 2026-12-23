/-
The maps of Floer groups that belong to the moves between Heegaard pairs.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.FloerAnalysis.Naturality.System

/-!
# The maps of moves

Any two Heegaard pairs of a based three-manifold, diagrams with their analytic data, are joined by a
sequence of moves, and each move has an isomorphism of Floer groups.  The composites of these
isomorphisms are the canonical isomorphisms of naturality.

## Main definitions

* `StatementNotions.IsStepMap n n' m`: the map `m` is that of one move from `n` to `n'`.
-/

open FloerAnalysis HeegaardFloer

open scoped Manifold ContDiff Polynomial

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The map `m` of Floer groups is *the map of a step*, a single move from the Heegaard pair at the
vertex `n` to the one at `n'`.  The moves and their maps are:

* a diffeomorphism isotopic to the identity, with its tautological map;
* with the diagram fixed, another path of almost complex structures, with its continuation map, or a
  change of the complex structure and the path through regular choices, under which the complex
  remains unchanged, with the map `[x, i] ↦ [x, i]`;
* isotopies and handleslides of the upper or of the lower circles, with their triangle map;
* a stabilisation of a strongly admissible diagram with a long neck, with the stabilisation map.

A move made backwards, as a destabilisation, has the inverse isomorphism.

See more: hendricks-manolescu-involutive-heegaard-floer p.10 ; jtz-naturality-mapping-class p.98 ; jtz-naturality-mapping-class p.113
Convention: maps of homology over F₂, a relation; regular choices reach any complex structure, as small changes do (Ozsváth–Szabó p.50); isotopies have triangle maps (JTZ p.100); weakly admissible diagrams are stabilised after isotopies; stabilisation maps are continued from the stretched path to the given one. -/
inductive IsStepMap : ∀ n n' : FloerVertex X f s,
    (n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) → Prop
  /-- A diffeomorphism isotopic to the identity. -/
  | diffeomorphism {n n' : FloerVertex X f s} (d : BasedDiffeomorphism X X)
      (hd : d.IsIsotopicToId) (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup)
      (hm : IsTautologicalMap d f s s n.diagram n.path n'.diagram n'.path m) : IsStepMap n n' m
  /-- A change of the path of almost complex structures. -/
  | continuation {n : FloerVertex X f s} {J : n.diagram.StructurePath}
      {hJ : J ∈ GenericPaths n.diagram}
      (m : n.floerGroup →ₗ[(ZMod 2)[X]]
        FloerVertex.floerGroup { n with path := J, mem_generic := hJ })
      (hm : IsContinuationMap n.diagram Set.univ f s n.path J m) :
      IsStepMap n { n with path := J, mem_generic := hJ } m
  /-- A change of the complex structure of the surface and of the path through regular choices. -/
  | perturbation {n n' : FloerVertex X f s}
      (hs : AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface)
      (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h)
      (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup)
      (hm : InducesOnHomology (sameGenerators f s h) m) : IsStepMap n n' m
  /-- Isotopies and handleslides of the upper circles. -/
  | upper {n n' : FloerVertex X f s}
      (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)
      (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) (hm : σ.IsMap m) : IsStepMap n n' m
  /-- Isotopies and handleslides of the lower circles. -/
  | lower {n n' : FloerVertex X f s}
      (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)
      (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) (hm : σ.IsMap m) : IsStepMap n n' m
  /-- A stabilisation with a long neck. -/
  | stabilisation {n n' : FloerVertex X f s} (K : StabilisationDatum n.diagram n.path)
      (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s) (ε : ℝ)
      (J' : n'.diagram.StructurePath) (stretched : IsStretchedStabilisation K ε n'.diagram J')
      (long : IsLongNeck K ε s J') (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup)
      (hm : IsStabilisationEdgeMap n n' K ε J' m) : IsStepMap n n' m
  /-- A move made backwards. -/
  | symm {n n' : FloerVertex X f s} (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup)
      (h : IsStepMap n n' m.toLinearMap) : IsStepMap n' n m.symm.toLinearMap

end StatementNotions
