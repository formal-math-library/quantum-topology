/-
Statement of the disc embedding theorem.
-/
import Canon.TopManifold.FlatDisc
import Canon.Manifold.SelfIntersection
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The disc embedding theorem
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace TopManifold

/-- Freedman's disc embedding theorem for a simply connected 4-manifold.  Let `M` be a simply
connected smooth 4-manifold with boundary, oriented by `o`, let `f i` be generic immersions of
discs with disjoint boundary circles in `∂M`, and `g j` framed immersed spheres with
`λ(f i, g j) = δ i j`, `λ(g i, g j) = 0` and `μ(g i) = 0`.  Then there are disjoint flat discs
with the framed boundaries of the `f i`.

Catalogue: qt-thm-w-step-disc-embedding-theorem
Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: Powell, Ray and Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, Theorem A; Ray, Direct and indirect constructions of locally flat surfaces in
4-manifolds, arXiv:2412.18423
Convention: `λ` is read on small pushoffs of the second sphere along its framing, which covers `i = j`; an intersection number of a disc is that of its interior, parametrised by the plane; so the discs and spheres are taken in general position, as a small regular homotopy makes them. -/
theorem exists_flatDiscs_of_algebraicDualSpheres {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [SimplyConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 4) M)
    {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin 2) → M)
    (g : Fin n → Manifold.FramedImmersedSphere M)
    (hf : ∀ i, Manifold.IsGenericDiscImmersion (f i))
    (hdisj : Pairwise fun i j =>
      Disjoint (f i '' Metric.sphere 0 1) (f j '' Metric.sphere 0 1))
    (hfg : ∀ i j, (g j).HasIntersectionNumber o (Manifold.Orientation.euclidean 2)
      (f i ∘ OpenPartialHomeomorph.univUnitBall) (if i = j then 1 else 0))
    (hgg : ∀ i j, (g j).HasIntersectionNumber o (Manifold.sphereOrientation 2) (g i).core 0)
    (hμ : ∀ i, Manifold.selfIntersectionNumber (Manifold.sphereOrientation 2) o (g i).core = 0) :
    ∃ e : Fin n →
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → M,
      (∀ i, IsFlatDiscEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (range fun x => e i (x, 0)) (range fun x => e j (x, 0))) ∧
      ∀ i, HasFramedBoundaryOf (e i) (f i) :=
  sorry

end TopManifold
