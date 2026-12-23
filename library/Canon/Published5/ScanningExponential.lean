import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Scanning exponentials

A scanning exponential of a manifold gives each interior point a view of its surroundings, which
is spread out over the tangent space of the point.

## Main definitions

* `Published5.ScanningExponential I M`: the scanning exponentials of the manifold `M`.
-/

open Manifold Set
open scoped ContDiff

namespace Published5

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]

/-- A **scanning exponential** of a manifold `M`, which may have a boundary: a smooth map
`e : TM → M` that is the identity on the zero section and embeds the tangent space of each interior
point as an open neighbourhood of the point. Near the boundary it degenerates: for each open
neighbourhood `U` of the boundary, `e` maps the tangent spaces of all points of a smaller one to
`U`.

See more: schommer-pries-invertible-tft p.23
Convention: the manifold may have corners and any dimension, also an infinite one. -/
structure ScanningExponential (I : ModelWithCorners ℝ V H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The map `e : TM → M`. -/
  toFun : TangentBundle I M → M
  contMDiff_toFun : ContMDiff I.tangent I ∞ toFun
  toFun_zero (m : M) : toFun ⟨m, 0⟩ = m
  isSmoothEmbedding (m : M) (hm : m ∈ I.interior M) :
    IsSmoothEmbedding 𝓘(ℝ, V) I ∞ fun v : V => toFun ⟨m, v⟩
  isOpen_range (m : M) (hm : m ∈ I.interior M) : IsOpen (range fun v : V => toFun ⟨m, v⟩)
  exists_isOpen (U : Set M) (hU : IsOpen U) (h : I.boundary M ⊆ U) : ∃ O : Set M, IsOpen O ∧
    I.boundary M ⊆ O ∧ O ⊆ U ∧ ∀ m ∈ O, ∀ v : V, toFun ⟨m, v⟩ ∈ U

end Published5
