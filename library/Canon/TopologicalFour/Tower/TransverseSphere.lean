/-
Transverse spheres of capped gropes.
-/
import Canon.TopologicalFour.Tower.CappedGrope

/-!
# Transverse spheres of capped gropes

A transverse sphere of a surface of a capped grope is a framed immersed sphere which meets the
body in one point of that surface, transversally.  In thickened form the sphere and the surface
share one square, with base and fibre exchanged, and the sphere's block has no other point in
common with the body.

## Main definitions

* `TopologicalFour.CappedGrope.TransverseSphere G j i`: transverse spheres of the piece `i` in
  stage `j` of the capped grope `G`.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace TopologicalFour.CappedGrope

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {n : ℕ}

/-- A **transverse sphere** of the piece `i` in the stage `j` of the body of the capped grope
`G`: a framed immersed sphere in the interior of `M`, given by its tube, with its self-plumbings,
whose block meets the body exactly in one square over a disc in the sphere and a disc in the
surface, base and fibre exchanged.  So the core meets the body in one point of that surface,
transversally.  The caps may meet the sphere.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Ray, Direct and indirect constructions of locally flat surfaces in 4-manifolds,
arXiv:2412.18423
Convention: the sphere is given with its framing and plumbings; it meets the body in a fibre of the thickened surface, which is the same as one transverse point up to isotopy. -/
structure TransverseSphere (G : CappedGrope M n) (j : Fin n) (i : G.Index j.castSucc) where
  /-- The sphere. -/
  carrier : Type
  /-- The topology of the sphere. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The charts of the sphere. -/
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  /-- The sphere is smooth. -/
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- The surface is a closed oriented surface of genus zero. -/
  surface : Surface.CompactOriented carrier 0 0
  /-- The tube. -/
  tube : carrier × EuclideanSpace ℝ (Fin 2) → M
  /-- The tube is smooth. -/
  contMDiff_tube : ContMDiff ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) ∞ tube
  /-- The tube is an immersion. -/
  injective_mfderiv_tube : ∀ p,
    Function.Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) tube p)
  /-- The tube misses the boundary of the manifold. -/
  tube_mem_interior : ∀ p, tube p ∈ (𝓡∂ 4).interior M
  /-- The self-plumbings of the sphere. -/
  plumbing : Plumbing fun _ : Unit => tube
  /-- The disc in the sphere over which it meets the surface. -/
  disc : EuclideanSpace ℝ (Fin 2) → carrier
  /-- The disc in the surface over which it meets the sphere. -/
  dualDisc : EuclideanSpace ℝ (Fin 2) → (G.piece j.castSucc i).carrier
  /-- The disc in the sphere is open. -/
  isOpenEmbedding_disc : Topology.IsOpenEmbedding disc
  /-- The disc in the surface is open. -/
  isOpenEmbedding_dualDisc : Topology.IsOpenEmbedding dualDisc
  /-- The disc in the sphere is smooth. -/
  contMDiff_disc : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ disc
  /-- The disc in the surface is smooth. -/
  contMDiff_dualDisc : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ dualDisc
  /-- The disc in the sphere is regular. -/
  injective_mfderiv_disc : ∀ a, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) disc a)
  /-- The disc in the surface is regular. -/
  injective_mfderiv_dualDisc : ∀ a, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) dualDisc a)
  /-- Over the two discs base and fibre are exchanged. -/
  tube_eq : ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    ∀ b ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      tube (disc a, b) = (G.piece j.castSucc i).tube (dualDisc b, a)
  /-- The block of the sphere meets the body only in this square. -/
  preimage_body : ∀ p, p.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
    (tube p ∈ G.body ↔ p.1 ∈ disc '' closedBall 0 1)

end TopologicalFour.CappedGrope
