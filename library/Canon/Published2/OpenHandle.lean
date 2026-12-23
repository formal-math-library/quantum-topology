import Canon.Surface.MappingClassGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Straightening of handles

To smooth a topological manifold of dimension `k + n` one works with handles `h : ℝᵏ × ℝⁿ → M` in a
smooth manifold `M`.  The handle is a topological embedding which is already smooth near the end of
the factor `ℝᵏ`, where it meets the handles of smaller index, and the problem is to make it smooth
along its core `ℝᵏ × 0` by an isotopy that moves only a compact part of it.

## Main definitions

* `Published2.OpenHandle.core k n`: the core `ℝᵏ × 0` of the open `k`-handle `ℝᵏ × ℝⁿ`.
* `Published2.OpenHandle.IsProblem I h`: the embedding `h` of the handle is smooth near its end.
* `Published2.OpenHandle.IsStraightenable I h`: the handle `h` can be straightened.
-/

open Filter Topology
open scoped Manifold ContDiff

namespace Published2.OpenHandle

/-- The **core** `ℝᵏ × 0` of the open `k`-handle `ℝᵏ × ℝⁿ` of dimension `k + n`.

See more: beke-hayden-tour-dimension-four p.2
Convention: the handle is the open one, `ℝᵏ × ℝⁿ`; it meets the closed handle `Dᵏ × Dⁿ` of the source, for the unit discs, in the core `Dᵏ × 0` of that handle. -/
def core (k n : ℕ) : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) :=
  {x | x.2 = 0}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k n : ℕ}

/-- The map `h : ℝᵏ × ℝⁿ → M` into a smooth manifold is a **handle problem** of index `k`: it is a
homeomorphism onto an open subset of `M`, and it is a diffeomorphism near the end of the factor
`ℝᵏ`, which means, for every `y` in `ℝⁿ`, near all points `(x, y')` with `x` outside some compact
set and `y'` close to `y`.

Original citation: Kirby, Siebenmann, Foundational Essays on Topological Manifolds, Smoothings, and Triangulations.
See more: Ananthakrishna, Conway, Ergen, Kosanović, Kremer, Nonino, Powell, Ray and Ruppik, Topological
manifolds, Section 19.1.
Convention: the handle is open, with `ℝᵏ` for the usual ball `Bᵏ` and the end of `ℝᵏ` for the sphere `∂Bᵏ`; the category of smooth manifolds is meant; for `k = 0` there is no end, and nothing but an open embedding is asked. -/
structure IsProblem (h : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → M) : Prop where
  /-- The handle is embedded onto an open subset. -/
  isOpenEmbedding : IsOpenEmbedding h
  /-- The embedding is smooth near the end of the first factor. -/
  eventually_isLocalDiffeomorphAt (y : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin k)) ×ˢ 𝓝 y,
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I ∞ h x

/-- The handle `h : ℝᵏ × ℝⁿ → M` in a smooth manifold **can be straightened**: a homeomorphism `φ`
of `ℝᵏ × ℝⁿ`, isotopic to the identity by an isotopy that fixes every point outside a compact set,
makes `h ∘ φ` a diffeomorphism near every point of the core `ℝᵏ × 0`.  So the isotopy `h ∘ φₜ` leads
from `h` to an embedding that is smooth near the core, and never moves the handle outside the
compact set.

Original citation: Kirby, Siebenmann, Foundational Essays on Topological Manifolds, Smoothings, and Triangulations.
See more: Ananthakrishna, Conway, Ergen, Kosanović, Kremer, Nonino, Powell, Ray and Ruppik, Topological
manifolds, Section 19.1.
Convention: the handle is open, as in `IsProblem`, so an isotopy with compact support in it rests near the end of `ℝᵏ`, the usual `∂Bᵏ`; the isotopy is written on the handle, `hₜ = h ∘ φₜ`, the embeddings `hₜ` having one image. -/
def IsStraightenable (h : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → M) : Prop :=
  ∃ K : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)), IsCompact K ∧
    ∃ φ ∈ Homeomorph.isotopicToOne (Homeomorph.fixing Kᶜ),
      IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I ∞
        (h ∘ φ.1) (core k n)

end Published2.OpenHandle
