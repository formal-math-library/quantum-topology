/-
The framed points at the centres of embedded discs.
-/
import Canon.Published2.EmbeddingSpace
import Canon.Published2.FramedConfiguration
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Framed points of embedded discs

An embedding of disjoint discs in a manifold is determined up to isotopy by the images of the
centres and by the derivatives there.  This file evaluates an embedding of discs at the centres: the
values are a configuration of points, framed by the images of one tangent vector.

## Main definitions

* `Published2.FramedConfiguration.ofEmbedding`: the images of a framed point of `N` under an
  embedding of copies of `N`.
-/

open scoped Manifold
open Manifold (Orientation)

namespace Published2.FramedConfiguration

variable {n : ℕ} {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₁}
  {I₂ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₂} {N M : Type*}
  [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
  [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold I₂ 1 M] {K : Type*} [TopologicalSpace K]
  {oN : Orientation I₁ N} {oM : Orientation I₂ M}

/-- The **evaluation of embedded discs at their centres**, together with their derivatives there.
Let `e` be an embedding in `M` of copies of `N`, one for each element of `K`, and let `x` be a
framed point of `N`; for a disc `N` this is the centre with a tangent vector `v ≠ 0`.  The value is
the configuration of the images of this point under the copies, each framed by the image of `v`
under the derivative, which has to be injective there.

See more: ayala-francis-factorization-homology p.10
See more: lurie-ha p.933
Convention: the first source evaluates at the centres, the second takes the derivative at the centre, and here they are taken together; of the derivative one tangent vector is kept, which determines it up to homotopy for oriented surfaces; `e` need not be smooth away from the centres. -/
noncomputable def ofEmbedding (x : TangentBundle I₁ N) (hx : x.snd ≠ 0) (e : EmbeddingSpace K oN oM)
    (he : ∀ k, Function.Injective (mfderiv I₁ I₂ (fun p => e.1 (k, p)) x.proj)) : space I₂ M K :=
  ⟨fun k => tangentMap I₁ I₂ (fun p => e.1 (k, p)) x,
    fun _ _ h => congrArg Prod.fst (e.2.1.injective h),
    fun k h => hx (he k (h.trans (map_zero _).symm))⟩

end Published2.FramedConfiguration
