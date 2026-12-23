/-
Heegaard splittings of the 3-sphere along an oriented surface, with a two-sided collar of the
Heegaard surface.
-/
import Canon.Skein.Algebra
import Canon.Manifold3.Heegaard
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.HeegaardEmbedding
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Heegaard splittings of the 3-sphere with a collar

A Heegaard splitting of genus `g` of the 3-sphere presents the sphere as two copies of the
standard handlebody `H_g` glued by a homeomorphism `S` of their boundary surface, that is, by
two embeddings `φ₁`, `φ₂` of `H_g` whose images cover the sphere and meet exactly along the
boundary surface, where `φ₂ ∘ S = φ₁`.  For skein modules the common boundary is moreover
identified with an oriented surface `F` and has a collar `i` in the first handlebody, which is
one half of a smooth two-sided collar `F × ℝ → S³`.

## Main definitions

* `WRT.HeegaardSplitting oF g`: the gluing map, the two embeddings, and the collar.
* `WRT.HeegaardSplitting.lowerOrientation`, `WRT.HeegaardSplitting.upperOrientation`: the
  orientations of the interiors of the two handlebodies, as parts of the sphere.
* `WRT.HeegaardSplitting.collar`: the collar of the boundary inside the first handlebody.

## Main statements

* `WRT.HeegaardSplitting.isHeegaardSplitting`: the two images form a Heegaard splitting in the
  sense of `Manifold3.IsHeegaardSplitting`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]

/-- A genus `g` Heegaard splitting of the oriented 3-sphere with a tubular neighbourhood of the
splitting surface identified with the thickening of the oriented surface `F`.

The splitting consists of the gluing map `S = gluing`, a homeomorphism of the boundary surface
of the standard handlebody `H_g`, and of a homeomorphism onto the sphere of two copies of `H_g`
glued by `S`; the latter is given by its restrictions to the two factors, the embeddings
`φ₁ = fstEmbedding` and `φ₂ = sndEmbedding`, which cover the sphere and have `φ₂ ∘ S = φ₁` as
the only coincidence between their values.  The skein modules of the two copies are read on
their interiors `lower` and `upper`, the complements of the images of `φ₂` and of `φ₁`.
The two copies get their orientations through `φ₁` and `φ₂` from the sphere, the first that of
`WRT.HeegaardSplitting.lowerOrientation` and the second the opposite of
`WRT.HeegaardSplitting.upperOrientation`; no orientation of the model `H_g` is fixed, and
reparametrising either copy by a symmetry of `H_g` changes neither the open sides nor the collar.

The tubular neighbourhood gives the oriented embedding `i` of the thickened surface in the first
copy, `WRT.HeegaardSplitting.collar`.  It is recorded as the negative half of a smooth
orientation-preserving collar `bicollar : F × ℝ → S³` on both sides of the splitting surface,
whose level `0` is that surface; `F` is then a closed surface of genus `g`.

See more: korinman-stated-skein-survey p.39
Convention: `∂H_g` is the frontier in `ℂ × ℝ`; skein theory being smooth, the tubular identification `i` is given as `φ₁ ∘ i`, the half `F × (-1, 0]` of a smooth bicollar in `S³ ⊆ ℝ⁴`; `Σ_g` is `F`, `oF`; `S³` has the one orientation making `i` oriented, each `H_g` the pullback by its `φ`. -/
structure HeegaardSplitting (oF : Manifold.Orientation J F) (g : ℕ) where
  /-- The gluing map `S` of the boundary surfaces of the two copies of the handlebody. -/
  gluing : {x : Manifold3.handlebody g // (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)} ≃ₜ
    {x : Manifold3.handlebody g // (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)}
  /-- The embedding `φ₁` of the first copy of the handlebody. -/
  fstEmbedding : Manifold3.handlebody g → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  /-- The embedding `φ₂` of the second copy of the handlebody. -/
  sndEmbedding : Manifold3.handlebody g → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  /-- The map `φ₁` is an embedding. -/
  isEmbedding_fstEmbedding : Topology.IsEmbedding fstEmbedding
  /-- The map `φ₂` is an embedding. -/
  isEmbedding_sndEmbedding : Topology.IsEmbedding sndEmbedding
  /-- The two copies cover the sphere. -/
  range_union_range : Set.range fstEmbedding ∪ Set.range sndEmbedding = Set.univ
  /-- The first copy meets the second exactly in its boundary surface. -/
  fstEmbedding_mem_range_iff : ∀ x,
    fstEmbedding x ∈ Set.range sndEmbedding ↔ (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)
  /-- The second copy meets the first exactly in its boundary surface. -/
  sndEmbedding_mem_range_iff : ∀ x,
    sndEmbedding x ∈ Set.range fstEmbedding ↔ (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)
  /-- The boundary surfaces are glued by `S`. -/
  sndEmbedding_gluing : ∀ x, sndEmbedding (gluing x) = fstEmbedding x
  /-- The interior of the first copy. -/
  lower : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  /-- The interior of the second copy. -/
  upper : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  /-- The image of `φ₁` is the complement of the interior of the second copy. -/
  range_fstEmbedding : Set.range fstEmbedding =
    (upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
  /-- The image of `φ₂` is the complement of the interior of the first copy. -/
  range_sndEmbedding : Set.range sndEmbedding =
    (lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
  /-- The orientation of the sphere. -/
  orientation : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  /-- The two-sided collar of the Heegaard surface. -/
  bicollar : F × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  /-- The collar is a smooth local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ bicollar
  /-- The collar is injective. -/
  injective : Function.Injective bicollar
  /-- The collar preserves orientation, for the orientation of the thickened surface. -/
  preserves : (thickenedOrientation oF).Preserves orientation bicollar
  /-- The collar sends the level `0` onto the Heegaard surface. -/
  image_zero : bicollar '' (Set.univ ×ˢ {0}) = ((lower : Set _) ∪ upper)ᶜ
  /-- The negative heights go into the first handlebody. -/
  mem_lower : ∀ p t, t < 0 → bicollar (p, t) ∈ lower
  /-- The positive heights go into the second handlebody. -/
  mem_upper : ∀ p t, 0 < t → bicollar (p, t) ∈ upper

namespace HeegaardSplitting

variable {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

/-- The images of the two embeddings, the complements of `upper` and of `lower`, form a Heegaard
splitting of genus `g` of the sphere. -/
theorem isHeegaardSplitting : Manifold3.IsHeegaardSplitting g
    (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
    (s.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ := by
  rw [← s.range_fstEmbedding, ← s.range_sndEmbedding]
  exact Manifold3.IsHeegaardSplitting.of_isEmbedding s.isEmbedding_fstEmbedding
    s.isEmbedding_sndEmbedding s.range_union_range s.fstEmbedding_mem_range_iff
    s.sndEmbedding_mem_range_iff

/-- The orientation of the interior of the first handlebody, as a part of the sphere. -/
def lowerOrientation : Manifold.Orientation (𝓡 3) s.lower :=
  s.orientation.restrictOpens s.lower

/-- The orientation of the interior of the second handlebody, as a part of the sphere. -/
def upperOrientation : Manifold.Orientation (𝓡 3) s.upper :=
  s.orientation.restrictOpens s.upper

/-- The collar of the boundary inside the first handlebody: the thickened surface is sent to
the part of the two-sided collar between the heights `-1` and `0`, the point `(p, t)` to
`bicollar (p, -1 / (1 + eᵗ))`, so that increasing heights approach the boundary. -/
def collar (q : F × ℝ) : s.lower :=
  ⟨s.bicollar (q.1, -1 / (1 + Real.exp q.2)),
    s.mem_lower _ _ (div_neg_of_neg_of_pos (by norm_num) (by positivity))⟩

end HeegaardSplitting

end WRT
