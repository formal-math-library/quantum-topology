/-
The octahedral state sum of a fundamental shadow link at a root of unity.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.BlockSlide
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopBasis
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopSymmetry

/-!
# The octahedral state sum as a sum over the colours of the components

At a root of unity of odd order the eigenfunctions of the loops, the sliding of loops through a
block and the collapse of a cube make the state sum of the octahedral triangulation `K ^ g` times
the sum over the colours of the components of the products of the squares at the vertices, the
eigenfunctions being symmetric in their two arguments.

## Main results

* `TuraevViro.ShadowLink.octahedralSum_eq_pow_mul_shadowSum`
-/

noncomputable section

open Finset
open Canon Canon.RobertsDouble

namespace TuraevViro.ShadowLink

variable {r : ℕ} {q : ℂˣ}

/-- **The octahedral state sum** is the sum over the colours of the components, up to `K ^ g`. -/
theorem octahedralSum_eq_pow_mul_shadowSum (hodd : Odd r) (hr : 3 ≤ r)
    (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r)
    {g : ℕ} (D : FundamentalShadowLink g) [Fintype (ConnectedComponents D.link)]
    [DecidableEq (ConnectedComponents D.link)] :
    octahedralSum r q D = vertexFactor q r ^ g * shadowSum r q D := by
  have hz := qInt_ne_zero_of_root hq
  have H := hasMoveIdentities_vertexFactor hodd hr hq
  have hK := vertexFactor_ne_zero hr hq
  refine octahedralSum_eq_of_expansion D hK (colorWeight_ne_zero_of_root hr hq)
    (fun π a x => loopVec_comp_perm hodd hr hq π a x)
    (sum_tripleWeight_mul_loopVec hodd hr hq) fun x => ?_
  exact blockWeight_eq_of_slide hK (colorWeight_ne_zero_of_root hr hq)
    (sum_sMat_mul_sMat hodd hr hq)
    (sum_prod_sMat_mul_tetraSquare_of_stage (sum_sMat_mul_sMat hodd hr hq)
      (triInv_mul_loopVec hr hq) (triInv_mul_loopVec_comm hodd hr hq))
    sum_tripleWeight_mul_loopOp
    (fun a j p y => congrFun (loopOp_loopVec hodd hr hq a j p) y)
    (fun a ha => (loopVec_zeroColour hodd hr hq a).trans (if_pos ha))
    (fun a ha => loopVec_eq_zero hodd hr hq ha)
    (eq_sum_loopVec hodd hr hq) (loopOp_blockWeight_slide H hK)
    (sum_loops_mul_blockWeight (by omega) hz H hK) x

end TuraevViro.ShadowLink

end
