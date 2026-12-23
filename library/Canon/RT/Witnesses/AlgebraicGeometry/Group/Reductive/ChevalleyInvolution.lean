import Canon.AlgebraicGeometry.Group.Reductive.ChevalleyInvolution
import Canon.AlgebraicGeometry.Group.Reductive.ChevalleyInvolution.Sanity
import Mathlib.Algebra.Field.Rat

namespace RT.Witnesses.AlgebraicGeometry.Group.Reductive.ChevalleyInvolution

open HopfAlgebra ReductivePinningSanity ChevalleyInvolutionSanity

/-- The Chevalley involution `g ↦ d (gᵀ)⁻¹ d⁻¹` of `GL₂` over `ℚ`: an involutive bialgebra
automorphism of `ℚ[x_ij, det⁻¹]` inverting the diagonal torus. -/
theorem isChevalleyInvolution_gl2_rat :
    (GL2.gl2Split (k := ℚ)).IsChevalleyInvolution chevGL2 :=
  isChevalleyInvolution_gl2

end RT.Witnesses.AlgebraicGeometry.Group.Reductive.ChevalleyInvolution

