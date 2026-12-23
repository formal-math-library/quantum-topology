import Canon.AlgebraicTopology.LoopSpace.Recognition
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Coordinate-free prespectra and Ω-spectra

A coordinate-free prespectrum indexed on a real inner product space `U` gives a based space
`X(V)` for every finite-dimensional subspace `V` of `U` and, for `V ⊆ W`, a based map
`σ : Σ^{W-V} X(V) → X(W)` from the suspension of `X(V)` by the one-point compactification
`S^{W-V}` of the orthogonal complement `W - V` of `V` in `W`; these maps form a transitive
system. The adjoint structure map `σ̃ : X(V) → Ω^{W-V} X(W)` sends a point `x` to the based map
`a ↦ σ (x ∧ a)` on `S^{W-V}`. The prespectrum is an Ω-spectrum when all the maps `σ̃` are weak
homotopy equivalences, and a positive Ω-spectrum when those with `V ≠ 0` are.

## Main definitions

* `Topology.CoordinateFreePrespectrum U`: the coordinate-free prespectra indexed on `U`.
* `Topology.CoordinateFreePrespectrum.IsOmegaSpectrum`: the Ω-spectra.
* `Topology.CoordinateFreePrespectrum.IsPositiveOmegaSpectrum`: the positive Ω-spectra.
-/

universe u v

open scoped OnePoint

namespace Topology

variable (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The indexing spaces of the universe `U`: its finite-dimensional subspaces, ordered by
inclusion. -/
abbrev IndexingSpace : Type u := {V : Submodule ℝ U // FiniteDimensional ℝ V}

/-- A coordinate-free prespectrum `X` indexed on a real inner product space `U`: a based
topological space `X(V)` for every finite-dimensional subspace `V` of `U` and, for every pair
`V ⊆ W` of such subspaces, a based map `σ : Σ^{W-V} X(V) → X(W)`, where `W - V` is the
orthogonal complement of `V` in `W` and `Σ^{W-V} X(V) = X(V) ∧ S^{W-V}` is the suspension of
`X(V)` by the one-point compactification `S^{W-V}` of `W - V`. The maps form a transitive
system: for `V = W` the map `σ` is the identification `X(V) ∧ S^0 = X(V)`, and for
`V ⊆ W ⊆ Z` the map `σ` of `V ⊆ Z` is the composite of the suspension by `S^{Z-W}` of the map
`σ` of `V ⊆ W` with the map `σ` of `W ⊆ Z`, under the identification
`S^{W-V} ∧ S^{Z-W} = S^{Z-V}` that adds the two vectors.

Convention: `U` is any real inner product space, not only one of countably infinite dimension; a based map out of `Σ^{W-V} X(V) = X(V) ∧ S^{W-V}` is given as a map on the product `X(V) × S^{W-V}` that sends the points `(x, ∞)` and `(base point, a)` to the base point.

See more: mandell-may-equivariant-orthogonal p.16 -/
structure CoordinateFreePrespectrum where
  /-- The space `X(V)`. -/
  space : IndexingSpace U → Type v
  /-- The topology of the space `X(V)`. -/
  [topologicalSpace : ∀ V, TopologicalSpace (space V)]
  /-- The base point of the space `X(V)`. -/
  base : ∀ V, space V
  /-- The structure map `σ : Σ^{W-V} X(V) → X(W)`, as a map on `X(V) × S^{W-V}`. -/
  map : ∀ {V W : IndexingSpace U}, V ≤ W → C(space V × OnePoint ↥(V.1ᗮ ⊓ W.1), space W)
  /-- The structure map sends the points `(base point, a)` to the base point. -/
  map_base : ∀ {V W : IndexingSpace U} (h : V ≤ W) (a : OnePoint ↥(V.1ᗮ ⊓ W.1)),
    map h (base V, a) = base W
  /-- The structure map sends the points `(x, ∞)` to the base point. -/
  map_infty : ∀ {V W : IndexingSpace U} (h : V ≤ W) (x : space V), map h (x, ∞) = base W
  /-- For `V = W` the structure map is the identification of `X(V) ∧ S^0` with `X(V)`. -/
  map_zero : ∀ (V : IndexingSpace U) (x : space V),
    map (le_refl V) (x, ((0 : ↥(V.1ᗮ ⊓ V.1)) : OnePoint ↥(V.1ᗮ ⊓ V.1))) = x
  /-- The structure maps are transitive: `σ (σ (x ∧ a) ∧ b) = σ (x ∧ (a + b))` for `a` in
  `W - V` and `b` in `Z - W`. -/
  map_map : ∀ {V W Z : IndexingSpace U} (hVW : V ≤ W) (hWZ : W ≤ Z) (x : space V)
    (a : ↥(V.1ᗮ ⊓ W.1)) (b : ↥(W.1ᗮ ⊓ Z.1)) (c : ↥(V.1ᗮ ⊓ Z.1)), (c : U) = a + b →
    map hWZ (map hVW (x, (a : OnePoint ↥(V.1ᗮ ⊓ W.1))), (b : OnePoint ↥(W.1ᗮ ⊓ Z.1))) =
      map (hVW.trans hWZ) (x, (c : OnePoint ↥(V.1ᗮ ⊓ Z.1)))

namespace CoordinateFreePrespectrum

variable {U}

instance (X : CoordinateFreePrespectrum.{u, v} U) (V : IndexingSpace U) :
    TopologicalSpace (X.space V) := X.topologicalSpace V

/-- The space `Ω^{W-V} X(W)` of the based maps from the one-point compactification `S^{W-V}` of
the orthogonal complement of `V` in `W` to `X(W)`, with the topology of a subspace of the space
of all maps with the compact-open topology. -/
abbrev Loops (X : CoordinateFreePrespectrum.{u, v} U) (V W : IndexingSpace U) : Type (max u v) :=
  {f : C(OnePoint ↥(V.1ᗮ ⊓ W.1), X.space W) // f ∞ = X.base W}

/-- The adjoint structure map `σ̃ : X(V) → Ω^{W-V} X(W)` of a coordinate-free prespectrum, for
`V ⊆ W`: it sends `x` to the based map `a ↦ σ (x ∧ a)` on `S^{W-V}`. -/
def adjoint (X : CoordinateFreePrespectrum.{u, v} U) {V W : IndexingSpace U} (h : V ≤ W) :
    C(X.space V, X.Loops V W) where
  toFun x := ⟨(X.map h).curry x, X.map_infty h x⟩
  continuous_toFun := (X.map h).curry.continuous.subtype_mk _

/-- A coordinate-free prespectrum `X` indexed on `U`, that is, based spaces `X(V)` for the
finite-dimensional subspaces `V` of `U` with a transitive system of based maps
`σ : Σ^{W-V} X(V) → X(W)` for `V ⊆ W` (the structure `CoordinateFreePrespectrum`), is an
Ω-spectrum when, for every pair `V ⊆ W` of finite-dimensional subspaces of `U`, the adjoint
structure map `σ̃ : X(V) → Ω^{W-V} X(W)`, which sends `x` to the based map `a ↦ σ (x ∧ a)` on
the one-point compactification `S^{W-V}` of the orthogonal complement of `V` in `W`, is a weak
homotopy equivalence.

Convention: `U` is any real inner product space, not only one of countably infinite dimension; a based map out of `Σ^{W-V} X(V) = X(V) ∧ S^{W-V}` is given as a map on the product `X(V) × S^{W-V}` that sends the points `(x, ∞)` and `(base point, a)` to the base point; a weak equivalence is a weak homotopy equivalence, a map that induces bijections of the sets of path components and of all homotopy groups at all base points.

See more: mandell-may-equivariant-orthogonal p.16
See more: mandell-may-equivariant-orthogonal p.16 -/
def IsOmegaSpectrum (X : CoordinateFreePrespectrum.{u, v} U) : Prop :=
  ∀ (V W : IndexingSpace U) (h : V ≤ W), (X.adjoint h).IsWeakHomotopyEquiv

/-- A coordinate-free prespectrum `X` indexed on `U` is a positive Ω-spectrum when, for every
pair `V ⊆ W` of finite-dimensional subspaces of `U` with `V ≠ 0`, the adjoint structure map
`σ̃ : X(V) → Ω^{W-V} X(W)` is a weak homotopy equivalence.

Convention: `U` is any real inner product space, not only one of countably infinite dimension; a weak equivalence is a weak homotopy equivalence, a map that induces bijections of the sets of path components and of all homotopy groups at all base points.

See more: mandell-may-equivariant-orthogonal p.16 -/
def IsPositiveOmegaSpectrum (X : CoordinateFreePrespectrum.{u, v} U) : Prop :=
  ∀ (V W : IndexingSpace U) (h : V ≤ W), V.1 ≠ ⊥ → (X.adjoint h).IsWeakHomotopyEquiv

end CoordinateFreePrespectrum

end Topology
