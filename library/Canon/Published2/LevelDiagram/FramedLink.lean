import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Framed links given by embedded solid tori

The attaching maps of the 2-handles of a four-manifold are disjoint embeddings of `S¹ × D²` into a
three-manifold, a level of the four-manifold. Their cores `S¹ × 0` form a link, and the embeddings
frame it: they trivialise the normal bundles of the circles.

## Main definitions

* `Published2.LevelDiagram.IsFramedLink I Y T`: the maps `T i` are disjoint embedded solid tori in the
  subset `Y` of a manifold.
* `Published2.LevelDiagram.AreIsotopic I Y T T'`: two such framed links are isotopic in `Y`.
* `Published2.LevelDiagram.IsTrivialisedLink T`: the maps `T i` are local diffeomorphisms to a
  three-manifold near the circles `S¹ × 0`, and embed these circles disjointly.
-/

open scoped Manifold ContDiff

namespace Published2.LevelDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The maps `T i` form a **framed link in the subset `Y`** of the manifold `M`: disjoint embedded
solid tori `S¹ × D²` in `Y`. The `i`-th one is parametrised by `T i : ℝ × ℂ → M`, a smooth map with
injective differential and with the period `2π` in the first variable, along the circle, which is
injective otherwise; the tori of distinct indices are disjoint.

See more: zemke-link-cobordisms-functoriality p.41
Convention: each map is defined on `S¹ × ℂ`, so the source's solid torus, the part over the closed unit disc, has a collar; the circle is `ℝ` modulo `2π`; the source's three-manifold is the subset `Y` of `M`, for instance a level of a four-manifold, or all of a three-manifold `M`. There may be no torus. -/
structure IsFramedLink (Y : Set M) (T : Fin n → ℝ × ℂ → M) : Prop where
  /-- Each map is smooth. -/
  contMDiff : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I ∞ (T i)
  /-- Each map has the period `2π` along the circle. -/
  periodic : ∀ i t w, T i (t + 2 * Real.pi, w) = T i (t, w)
  /-- The differential of each map is injective. -/
  mfderiv_injective : ∀ i p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I (T i) p)
  /-- Distinct points of the solid tori have distinct images. -/
  injective : ∀ i j s t w w', T i (s, w) = T j (t, w') →
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)
  /-- The solid tori lie in the subset. -/
  mem : ∀ i p, T i p ∈ Y

/-- The framed links `T` and `T'` are **isotopic in `Y`**: there is a family of framed links in `Y`,
depending smoothly on a real parameter jointly with the points of the solid tori, that is `T` at `0`
and `T'` at `1`. The tori keep their numbers and their parametrisations.

See more: zemke-link-cobordisms-functoriality p.82
Convention: the parameter runs over the real line; a smooth family over `[0, 1]` reduces to this by a change of the parameter. -/
def AreIsotopic (Y : Set M) (T T' : Fin n → ℝ × ℂ → M) : Prop :=
  ∃ F : ℝ → Fin n → ℝ × ℂ → M, (∀ u, IsFramedLink I Y (F u)) ∧
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) I ∞ fun p : ℝ × ℝ × ℂ => F p.1 i p.2) ∧
    F 0 = T ∧ F 1 = T'

/-- The maps `T i` form a **link with trivialised normal bundles** in a three-manifold: the curves
`t ↦ T i (t, 0)` are disjoint embedded circles, and along them each `T i`, a smooth map with the
period `2π` in the first variable, is a local diffeomorphism. So the derivatives of `T i` in the
directions of `ℂ` identify the normal bundle of the `i`-th circle with the product bundle: they frame
the link.

See more: blanchet-hecke-algebras-modular p.3
Convention: the trivialisation is given by a map of the product bundle `S¹ × ℂ`, of which only the derivative along the zero section matters; away from this section it need not be injective. -/
structure IsTrivialisedLink {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (T : Fin n → ℝ × ℂ → M) : Prop where
  /-- Each map is smooth. -/
  contMDiff : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i)
  /-- Each map has the period `2π` along the circle. -/
  periodic : ∀ i t w, T i (t + 2 * Real.pi, w) = T i (t, w)
  /-- Each map is a local diffeomorphism along the circle. -/
  isLocalDiffeomorphAt : ∀ i t,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i) (t, 0)
  /-- Distinct points of the circles have distinct images. -/
  injective_core : ∀ i j s t, T i (s, 0) = T j (t, 0) →
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)

end Published2.LevelDiagram
