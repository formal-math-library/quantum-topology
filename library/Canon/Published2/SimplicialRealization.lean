/-
The geometric realisation of an abstract simplicial complex as a topological space.
-/
import Canon.SimplicialComplex.SimplicialMap
import Canon.Topology.PiecewiseLinear.LabelledComplex
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Geometric realisations

The geometric realisation of an abstract simplicial complex has one geometric simplex for every
simplex of the complex, and common faces are glued.  A point is given by its barycentric
coordinates, a weight for every vertex.

## Main definitions

* `Published2.SimplicialRealization K`: the geometric realisation `|K|`.
* `Published2.SimplicialRealization.vertexPoint v`: the point of `|K|` at a vertex `v`.
* `Published2.SimplicialRealization.map f`: the continuous map `|K| → |L|` of a combinatorial map.
* `Published2.SimplicialRealization.characteristicMap σ`: the continuous map of the standard
  simplex onto the closed simplex `σ` of an ordered simplicial complex.
-/

namespace Published2

open Convexity

variable {V W : Type*}

/-- The *geometric realisation* `|K|` of an abstract simplicial complex `K`.  Its points are the
families of non-negative weights of the vertices with sum one, such that the vertices of positive
weight form a simplex of `K`.  It has the weak topology: a set is open when it meets every closed
simplex in an open set.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.18.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §61.3
See more: lurie-ha p.1434 -/
def SimplicialRealization (K : PreAbstractSimplicialComplex V) : Type _ :=
  {x : StdSimplex ℝ V // x.weights.support ∈ K.faces}

namespace SimplicialRealization

variable {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}

theorem support_mapDomain_mem {ι : Type*} {φ : ι → V} (hφ : ∃ s ∈ K.faces, ∀ i, φ i ∈ s)
    (x : StdSimplex ℝ ι) : (x.map φ).weights.support ∈ K.faces := by
  classical
  obtain ⟨s, hs, h⟩ := hφ
  refine (K.isRelLowerSet_faces hs).2 ?_ (StdSimplex.support_weights_nonempty _)
  exact Finsupp.mapDomain_support.trans (Finset.image_subset_iff.2 fun i _ => h i)

/-- The map of the standard simplex to `|K|` given by vertices `φ i` of one simplex.  It is affine
and sends the vertex number `i` to `φ i`. -/
noncomputable def affineMap {ι : Type*} [Fintype ι] (φ : ι → V) (hφ : ∃ s ∈ K.faces, ∀ i, φ i ∈ s)
    (x : stdSimplex ℝ ι) : SimplicialRealization K :=
  ⟨.map φ ⟨Finsupp.equivFunOnFinite.symm x.1, x.2.1,
    (Finsupp.sum_fintype _ _ fun _ => rfl).trans x.2.2⟩, support_mapDomain_mem hφ _⟩

/-- The affine map is compatible with the functoriality of the standard simplex. -/
theorem affineMap_map {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : κ → V)
    (hφ : ∃ s ∈ K.faces, ∀ i, φ i ∈ s) (f : ι → κ) (x : stdSimplex ℝ ι) :
    affineMap φ hφ (stdSimplex.map f x) =
      affineMap (φ ∘ f) (hφ.imp fun _ h => ⟨h.1, fun i => h.2 (f i)⟩) x := by
  refine Subtype.ext (StdSimplex.ext ?_)
  refine Eq.trans ?_ Finsupp.mapDomain_comp.symm
  exact congrArg (Finsupp.mapDomain φ) (Finsupp.equivFunOnFinite.symm_apply_apply _)

/-- The weak topology, given by the closed simplices. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (SimplicialRealization K) :=
  ⨆ s : K.faces, .coinduced (affineMap (Subtype.val : s.1 → V) ⟨s.1, s.2, Subtype.prop⟩)
    inferInstance

theorem continuous_affineMap {ι : Type*} [Fintype ι] (φ : ι → V)
    (hφ : ∃ s ∈ K.faces, ∀ i, φ i ∈ s) : Continuous (affineMap φ hφ) := by
  obtain ⟨s, hs, h⟩ := hφ
  have key : Continuous (affineMap (Subtype.val : s → V) ⟨s, hs, Subtype.prop⟩) :=
    continuous_iSup_rng (i := (⟨s, hs⟩ : K.faces)) continuous_coinduced_rng
  refine (key.comp (stdSimplex.continuous_map fun i => ⟨φ i, h i⟩)).congr fun x => ?_
  exact affineMap_map _ _ _ _

theorem support_single_mem {v : V} (hv : {v} ∈ K.faces) :
    (StdSimplex.single (R := ℝ) v).weights.support ∈ K.faces := by
  rwa [StdSimplex.support_weights_eq_singleton.2 rfl]

/-- The *point of a vertex* `v` in `|K|`, with the weight one at `v` and zero elsewhere.

See more: lurie-ha p.1434 -/
noncomputable def vertexPoint (v : V) (hv : {v} ∈ K.faces) : SimplicialRealization K :=
  ⟨.single v, support_single_mem hv⟩

theorem support_map_mem [DecidableEq W] {f : V → W} (hf : K.IsCombinatorial L f)
    (x : SimplicialRealization K) : (x.1.map f).weights.support ∈ L.faces :=
  (L.isRelLowerSet_faces (hf _ x.2)).2 Finsupp.mapDomain_support
    (StdSimplex.support_weights_nonempty _)

/-- The continuous map `|f| : |K| → |L|` of a combinatorial map `f : K → L`.  It is affine on every
simplex: the weight of a vertex `w` of `L` is the sum of the weights of the vertices `v` of `K` with
`f v = w`.

See more: standard textbooks -/
noncomputable def map [DecidableEq W] (f : V → W) (hf : K.IsCombinatorial L f) :
    C(SimplicialRealization K, SimplicialRealization L) where
  toFun x := ⟨x.1.map f, support_map_mem hf x⟩
  continuous_toFun := by
    refine continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2 ?_
    refine (continuous_affineMap (f ∘ (Subtype.val : s.1 → V)) ⟨_, hf _ s.2, fun i =>
      Finset.mem_image_of_mem f i.2⟩).congr fun x => ?_
    exact Subtype.ext (StdSimplex.map_comp _ _ _)

/-- The *characteristic map* of an ordered simplex `σ` with vertices `v₀ < ⋯ < vₙ`: the affine map
of the standard simplex to `|K|` that sends the vertex number `i` to `vᵢ`.

See more: standard textbooks -/
noncomputable def characteristicMap {K : OrderedSimplicialComplex V} {n : ℕ}
    (σ : K.OrderedSimplex n) :
    C(stdSimplex ℝ (Fin (n + 1)), SimplicialRealization K.toPreAbstractSimplicialComplex) :=
  ⟨affineMap σ.1 σ.2.2, continuous_affineMap _ _⟩

end SimplicialRealization

end Published2
