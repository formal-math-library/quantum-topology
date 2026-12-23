/-
The disc embedding theorem for simply connected 4-manifolds.
-/
import Canon.Manifold.Intersection
import Canon.Manifold.Orientation.Sphere
import Canon.TopologicalFour.Immersion.ClosedDisc
import Canon.TopologicalFour.Immersion.DiscWithNormalBundle
import Canon.TopologicalFour.Immersion.GenericImmersion
import Canon.TopologicalFour.Immersion.NormalFraming
import Canon.TopologicalFour.Immersion.SelfIntersection
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The disc embedding theorem

Immersed discs with algebraically dual framed immersed spheres in a simply connected smooth
4-manifold can be replaced by disjoint topologically embedded discs with the same framed
boundaries.
-/

open scoped Manifold ContDiff
open Metric

namespace TopologicalFour

/-- **Disc embedding theorem** (Freedman).  Let `M` be a simply connected smooth 4-manifold with
boundary, oriented by `o`.  Let `f₁, …, fₙ` be generic immersions of discs whose boundaries are
disjointly embedded in `∂M`, and `g₁, …, gₙ` framed immersed spheres such that, for the signed
counts of intersection points, `λ(fᵢ, gⱼ) = δᵢⱼ`, `λ(gᵢ, gⱼ) = 0` and `μ(gᵢ) = 0`.  Then there are
pairwise disjoint locally flat topologically embedded discs with normal bundles which have the
same boundaries as the `fᵢ` and induce the same framings on them.

Convention: λ and μ are counted in general position: immersions generic, the pairs counted transverse; λ(gᵢ, gᵢ) = 0 is not assumed, as it follows from μ(gᵢ) = 0 and the framing; M may be non-compact and its boundary empty; it is orientable as it is simply connected.

Catalogue: qt-thm-w-step-disc-embedding-theorem -/
theorem exists_disjoint_discs_with_normalBundles {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 4) M) {n : ℕ} (f : Fin n → ClosedDisc → M)
    (g : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M)
    (hf : ∀ i, IsGenericImmersion (𝓡∂ 2) (f i))
    (hfb : Pairwise fun i j => ∀ x y : ClosedDisc,
      (𝓡∂ 2).IsBoundaryPoint x → (𝓡∂ 2).IsBoundaryPoint y → f i x ≠ f j y)
    (hg : ∀ j, IsGenericImmersion (𝓡 2) (g j) ∧ ∃ G, IsNormalFraming (q := 2) (𝓡 2) (𝓡∂ 4) (g j) G)
    (hfg : ∀ i j, Manifold.Transverse (𝓡∂ 2) (𝓡 2) (𝓡∂ 4) (f i) (g j) ∧
      Manifold.intersectionNumber ClosedDisc.orientation
        (Manifold.sphereOrientation 2) o (f i) (g j) = if i = j then 1 else 0)
    (hgg : Pairwise fun i j => Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g i) (g j) ∧
      Manifold.intersectionNumber (Manifold.sphereOrientation 2)
        (Manifold.sphereOrientation 2) o (g i) (g j) = 0)
    (hμ : ∀ j, selfIntersectionNumber (Manifold.sphereOrientation 2) o (g j) = 0) :
    ∃ (d : Fin n → ClosedDisc → M)
      (e : Fin n → ClosedDisc × EuclideanSpace ℝ (Fin 2) → M),
      (Pairwise fun i j => Disjoint (Set.range (d i)) (Set.range (d j))) ∧
      ∀ i, IsDiscWithNormalBundle (d i) (e i) ∧
        (∀ x : ClosedDisc, (𝓡∂ 2).IsBoundaryPoint x → d i x = f i x) ∧
        InducesSameFraming (f i) (e i) := sorry

end TopologicalFour
