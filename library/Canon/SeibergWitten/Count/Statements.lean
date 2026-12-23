/-
Independence of the Seiberg-Witten count of a three-manifold with first Betti number at least two.
-/
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.AlgebraicTopology.BettiNumber
import Canon.EulerStructure.RelativeVectorField
import Canon.Manifold.Orientation
import Canon.SeibergWitten.Count

/-!
# The Seiberg-Witten count does not depend on the metric and the perturbation

For a closed connected oriented three-manifold with first Betti number at least two, the signed
count of perturbed Seiberg-Witten monopoles is the same for all oriented frames, all vector
fields in one class of smooth Euler structures and all suitable perturbations.
-/

open scoped Manifold ContDiff
open Set Module

namespace SeibergWitten

/-- **Bohn, Theorem (III, 3.2).** Let `M` be a closed connected oriented smooth three-manifold
with first Betti number at least two.  Let `e` and `e'` be global frames of the tangent bundle
which are positively oriented at every point, `g` and `g'` the metrics for which they are
orthonormal, and let `u`, `u'` be smooth nowhere vanishing vector fields which are homologous in
the sense of smooth Euler structures, so that they define the same spin-c structure `σ`.  Let
`k ≥ 2`, let `η` be a perturbation suitable for `(e, u)` and `η'` one suitable for `(e', u')`,
both of Sobolev class `L²_k`.  Then the signed counts of monopoles are defined and agree: there
is an integer `n` which is the one and only count `sw_η (σ; g)` for `(e, u, η)` and the one and
only count `sw_η' (σ; g')` for `(e', u', η')`.

Catalogue: qt-thm-invariance-of-the-three-dimensional-seiberg-witten-count
Convention: a suitable perturbation is that of Bohn's Definition (III, 2.9) (i), an element of `P_k (σ)` whose moduli space consists of finitely many points, all irreducible and non-degenerate; the theorem is stated, as in the source, for perturbations which are suitable in this sense.
First proved or stated (we believe): Meng, Taubes (1996), SW = Milnor torsion. -/
theorem isMonopoleCount_iff_of_homologous
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M)
    (e e' : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (u u' : (x : M) → TangentSpace (𝓡∂ 3) x)
    (hu : ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M))
    (hu' : ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u' x⟩ : TangentBundle (𝓡∂ 3) M))
    (hu0 : ∀ x, u x ≠ 0) (hu0' : ∀ x, u' x ≠ 0)
    (huu' : SmoothEulerStructure.Homologous (𝓡∂ 3) u u')
    (k : ℕ) (hk : 2 ≤ k)
    (η η' : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : IsSuitable he u k η) (hη' : IsSuitable he' u' k η') :
    ∃ n : ℤ, (∀ m : ℤ, IsMonopoleCount he u η m ↔ m = n) ∧
      ∀ m : ℤ, IsMonopoleCount he' u' η' m ↔ m = n :=
  sorry

end SeibergWitten
