/-
Maximal systems of disjoint circles that do not separate a surface.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Maximal cut systems of smooth circles

On a closed connected surface of genus `g` a maximal family of disjoint circles with connected
complement has `g` members, and cutting along it leaves a sphere with holes.

## Main definition

* `Surface.IsMaximalCutSystem J γ`: the circles `γ i` form a maximal cut system of the surface.
-/

open scoped Manifold ContDiff
open Set Function

namespace Surface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The smooth simple closed curves `γ i` form a **maximal cut system** of `S`: they are smoothly
embedded circles, pairwise disjoint, whose union has connected complement, and no smoothly
embedded circle missing them all can be added so that the complement stays connected.

See more: standard textbooks
See more: A. Hatcher and W. Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), 221-237, §1
Convention: the curves are parametrised, no isotopy classes are taken, and maximality is meant among cut systems in the sense of Hatcher and Thurston, those with connected complement. -/
def IsMaximalCutSystem {ι : Type*} (γ : ι → Circle → S) : Prop :=
  (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) J ∞ (γ i)) ∧
    Pairwise (Disjoint on fun i => range (γ i)) ∧ IsConnected (⋃ i, range (γ i))ᶜ ∧
    ∀ δ : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) J ∞ δ →
      Disjoint (range δ) (⋃ i, range (γ i)) →
      ¬ IsConnected ((⋃ i, range (γ i)) ∪ range δ)ᶜ

end Surface
