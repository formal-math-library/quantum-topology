import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryCircles
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.CornerGeneration
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.MullerIndependence
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.NormalTrace
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerProper
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Spanning

/-!
# The kernel of a quantum trace

A quantum trace kills the bad arcs and sends Müller's basis, which spans the reduced stated skein
algebra, to independent elements. So its kernel is the ideal of the bad arcs, and it factors
injectively through the reduced algebra.

## Main results

* `Canon.IdealTriangulation.IsQuantumTrace.linearIndepOn_map_signedMullerBasis`
* `Canon.IdealTriangulation.IsQuantumTrace.forall_eq_zero_iff_and_exists_injective`
-/

noncomputable section

open MulOpposite
open scoped Manifold TensorProduct

namespace Canon.IdealTriangulation

open Skein BasedQuantumTorus

variable {R : Type*} [CommRing R] {ω : Rˣ}

namespace IsQuantumTrace

variable {S : MarkedSurface} {T : IdealTriangulation S}
  {f : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[R] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ}

/-- A factor of a quantum trace through the reduced algebra sends Müller's basis to independent
elements. -/
theorem linearIndepOn_map_signedMullerBasis (hf : T.IsQuantumTrace ω f)
    {g : ReducedStatedSkeinAlgebra S ω⁻¹ →ₐ[R] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ}
    (hg : g.comp (ReducedStatedSkeinAlgebra.quotientMap S ω⁻¹) = f) :
    LinearIndepOn R g (ReducedStatedSkeinAlgebra.signedMullerBasis S ω⁻¹) := by
  obtain ⟨G, Tp, π, gp, htri, hG, hcorner, hsum⟩ := hf
  let ι : (T.gluing.balancedAlgebra ω)ᵐᵒᵖ →ₗ[R] T.gluing.ChekhovFockAlgebra ω :=
    (T.gluing.balancedAlgebra ω).val.toLinearMap ∘ₗ
      (opLinearEquiv R).symm.toLinearMap
  refine LinearIndependent.of_comp ι ?_
  refine SurfaceGluing.linearIndepOn_map_signedMullerBasis_of_trace htri hG
    (fun _ hx => T.exists_marked_mem_boundary hx) hcorner
    (fun k => exists_value_eq_smul_monomial_endEdge (htri k) (Tp k) (gp k) (hcorner k))
    (fun k => exists_isUnit_value_plus (htri k) (Tp k) (gp k) (hcorner k))
    (ι ∘ₗ g.toLinearMap) fun γ β hβ => ?_
  rw [← hsum γ β hβ, ← hg]
  rfl

/-- The kernel of a quantum trace is the ideal of the bad arcs, and it factors through the reduced
algebra by an injective homomorphism. -/
theorem forall_eq_zero_iff_and_exists_injective (hf : T.IsQuantumTrace ω f) :
    (∀ x, f x = 0 ↔ x ∈ TwoSidedIdeal.span
      (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ '' {α | IsBadArc S α})) ∧
    ∃ g : ReducedStatedSkeinAlgebra S ω⁻¹ →ₐ[R] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ,
      g.comp (ReducedStatedSkeinAlgebra.quotientMap S ω⁻¹) = f ∧ Function.Injective g := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R (StatedSkeinAlgebra S.puncturedOrientation ω⁻¹)
    have := Module.subsingleton R (ReducedStatedSkeinAlgebra S ω⁻¹)
    have := Module.subsingleton R (T.gluing.balancedAlgebra ω)ᵐᵒᵖ
    refine ReducedStatedSkeinAlgebra.forall_eq_zero_iff_and_exists_injective
      (fun α hα => hf.apply_badArc_eq_zero hα) (B := Set.univ) Submodule.span_univ fun g _ => ?_
    exact LinearIndepOn.of_subsingleton
  refine ReducedStatedSkeinAlgebra.forall_eq_zero_iff_and_exists_injective
    (fun α hα => hf.apply_badArc_eq_zero hα)
    (ReducedStatedSkeinAlgebra.span_signedMullerBasis_eq_top
      (fun hψ => hf.isBadArc_cornerArc hψ) fun _ hx => T.exists_marked_mem_boundary hx)
    fun g hg => hf.linearIndepOn_map_signedMullerBasis hg

end IsQuantumTrace

end Canon.IdealTriangulation

end
