import Canon.Other.Proofs.Knot.LinkingNumber
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Integral surgery on a link in the three-sphere

Surgery on a link in `ℝ³ ⊆ S³` with an integer on each component is described by an open gluing:
around each component the component is removed and a new core circle is put in its place, so that
the longitude selected by the integer bounds a meridian disc around the new core.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Module

namespace Canon

/-- The point `exp (2πit)` of the unit circle of `ℂ`. -/
def unitPoint (t : ℝ) : ℂ := Circle.exp (2 * Real.pi * t)

/-- Open tubes around the components of a link in `ℝ³`: smooth maps of `ℝ × ℂ` of period one in
the first variable, with invertible derivative, injective modulo the period and with disjoint
ranges for different components, that restrict to the components on `ℝ × {0}`.

-/
structure Link.IsOpenTubeFamily (L : Link)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (τ i)
  periodic : ∀ i t z, τ i (t + 1, z) = τ i (t, z)
  deriv_bijective : ∀ i p, Function.Bijective (fderiv ℝ (τ i) p)
  eq_imp : ∀ i j p q, τ i p = τ j q → i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k
  core : ∀ i t, τ i (t, 0) = L.curve i t

/-- The tubes `τ` realise the integers `f i` as framings: they are tubes around the components,
and the longitude `t ↦ τ i (t, 1)`, a cross-section of the circle bundle around the component, has
linking number `f i` with the component. -/
def Link.HasTubeFramings (L : Link)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (f : Fin L.numComponents → ℤ) : Prop :=
  L.IsOpenTubeFamily τ ∧
    ∀ i, ∃ h : AreDisjointLoops (L.curve i) (fun t => τ i (t, 1)), Canon.linkingNumber h = f i

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The maps `ψ` and `σ i` exhibit the oriented manifold `M` as the result of surgery along the
tubes `τ i` around the components: `ψ` is an orientation-preserving open smooth embedding of
`S³ ∖ L`, each `σ i` is a smooth open solid torus whose punctured part is the punctured `i`-th
tube with the two circle factors exchanged, and the new cores are disjoint from each other and
from the image of `ψ`, which together with them fills `M`. Hence the meridian discs of the new
solid tori are spanned by the longitudes of the tubes.

-/
structure Link.IsSurgeryGluing (L : Link) (o : ManifoldOrientation (𝓡 3) M)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (ψ : SphereThree → M)
    (σ : Fin L.numComponents → ℝ × ℂ → M) : Prop where
  tubes : L.IsOpenTubeFamily τ
  exterior_localDiffeomorph : ∀ q ∉ L.sphereImage, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ q
  exterior_injective : InjOn ψ L.sphereImageᶜ
  exterior_oriented : ∀ x ∉ L.image, IsPositiveFrame (o.orient (ψ (toSphereThree x)))
    fun i => differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)
  solid_localDiffeomorph : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) p
  solid_periodic : ∀ i t z, σ i (t + 1, z) = σ i (t, z)
  gluing : ∀ i t u, ∀ r : ℝ, 0 < r →
    σ i (t, r * unitPoint u) = ψ (toSphereThree (τ i (u, r * unitPoint t)))
  core_eq_imp : ∀ i j s t, σ i (s, 0) = σ j (t, 0) → i = j ∧ ∃ k : ℤ, t = s + k
  core_notMem : ∀ i t, σ i (t, 0) ∉ ψ '' L.sphereImageᶜ
  cover : ∀ x, x ∈ ψ '' L.sphereImageᶜ ∨ ∃ i t, σ i (t, 0) = x

/-- The oriented manifold `M` is the result of integral surgery on the link `L ⊆ ℝ³ ⊆ S³` with
framing `f i` on the `i`-th component: tubes with these framings and a surgery gluing exist.

-/
def Link.IsIntegralSurgery (L : Link) (f : Fin L.numComponents → ℤ)
    (o : ManifoldOrientation (𝓡 3) M) : Prop :=
  ∃ τ ψ σ, L.HasTubeFramings τ f ∧ L.IsSurgeryGluing o τ ψ σ

end Canon
