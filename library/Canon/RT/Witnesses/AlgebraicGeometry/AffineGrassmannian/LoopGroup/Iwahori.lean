import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup.Iwahori
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup.Iwahori.Sanity
import Mathlib.Algebra.Field.Rat

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.LoopGroup.Iwahori

open HopfAlgebra ReductivePinningSanity.GL2 ChevalleyInvolutionSanity

/-- The Cartan anti-involution `θ(g) = d gᵀ d⁻¹` of `GL₂` over `ℚ` with its diagonal torus:
`σ = θ(·)⁻¹` is the Chevalley involution `g ↦ d (gᵀ)⁻¹ d⁻¹` of `ℚ[x_ij, det⁻¹]`, involutive and
inverting the diagonal torus. -/
def gl2Cartan : _root_.AlgebraicGeometry.CartanAntiInvolution ℚ (GL2 ℚ) (gl2Split (k := ℚ)) where
  toBialgEquiv := chevGL2
  isChevalleyInvolution := isChevalleyInvolution_gl2

end RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.LoopGroup.Iwahori

