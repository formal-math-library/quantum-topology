/-
Tori dual to discs that are attached to surfaces in a 4-manifold.
-/
import Canon.Published3.FourManifold.GeometricDual
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homotopy.Contractible

/-!
# Dual tori

Surfaces in a 4-manifold cross at a double point.  In coordinates in which the two sheets are the
axes of `ℂ²`, the Clifford torus `S¹ × S¹` lies around this point, in the complement of the
surfaces, and the radii of its two circles frame it.  A disc that is attached to the surfaces and
leaves the double point between the two sheets, as a Whitney disc does, meets the torus in one
point.  The two standard circles of the torus are meridians of the sheets.  When the surfaces have
dual spheres, these circles are null-homotopic in the complement of the surfaces.

## Main definition

* `Published3.IsDualTori IA I f D T`: off the surfaces `f j`, the tori `T i` are dual to the discs
  `D i`.
-/

open Set
open scoped Manifold ContDiff

namespace Published3

/-- Let the discs `D i` be attached to the surfaces `f j` in a 4-manifold, as Whitney discs are.
The tori `T i` are **dual tori** of the discs.  They are smoothly embedded and framed, disjoint from
one another and from the surfaces.  The torus `T i` meets the disc `D i` in exactly one point,
transversally, and misses the other discs.  The two standard circles of each torus are
null-homotopic in the complement of the surfaces.

Original citation: Freedman, Quinn, Topology of 4-manifolds; Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: standard notion (Powell–Ray–Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, §7, proof of Theorem A, Figure 17: Clifford tori; Kasprowski, Powell, Ray,
Teichner, Embedding surfaces in 4-manifolds, arXiv:2201.03961)
Convention: the tori are parametrised by `S¹ × S¹`; the null-homotopies miss the surfaces but may cross the discs; meant for immersed surfaces and discs attached to them in a 4-manifold, stated for any maps. -/
structure IsDualTori {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
    [TopologicalSpace HA] (IA : ModelWithCorners ℝ EA HA) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {κ : Type*} {S : κ → Type*} (f : ∀ j, S j → M)
    {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)] [∀ i, ChartedSpace HA (A i)]
    (D : ∀ i, A i → M) (T : ι → Circle × Circle → M) : Prop where
  /-- The tori are smoothly embedded and framed: `T i` is the core of an open smooth embedding `F`
  of the product `T² × ℂ`. -/
  framed : ∀ i, ∃ F : (Circle × Circle) × ℂ → M,
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) I ∞ F ∧ Function.Injective F ∧
      ∀ p, F (p, 0) = T i p
  /-- Different tori are disjoint. -/
  disjoint : ∀ i k, i ≠ k → Disjoint (range (T i)) (range (T k))
  /-- The tori miss the surfaces. -/
  notMem : ∀ i p, T i p ∉ ⋃ j, range (f j)
  /-- Each torus is a geometric dual of its disc. -/
  isGeometricDual : ∀ i, IsGeometricDual IA ((𝓡 1).prod (𝓡 1)) I D i (T i)
  /-- The standard circles are null-homotopic in the complement of the surfaces. -/
  nullhomotopic : ∀ i (c : C(Circle, ((⋃ j, range (f j))ᶜ : Set M))),
    (∀ z, (c z : M) = T i (z, 1)) ∨ (∀ z, (c z : M) = T i (1, z)) → c.Nullhomotopic

end Published3
