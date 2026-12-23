import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.SurfaceTrace
import Canon.Other.Proofs.Lemmas.Skein.Reduced.TraceKernel

/-!
# Müller's basis on triangulated surfaces is independent

On a triangulated surface the quantum trace kills the bad arcs, and the map that it induces on the reduced stated skein algebra gives the
diagrams of Müller's basis different leading exponents, with units as leading coefficients.

## Main results

* `Canon.Skein.ReducedStatedSkeinAlgebra.linearIndepOn_signedMullerBasis_triangulated`
-/

noncomputable section

open Set MulOpposite
open scoped Manifold

namespace Canon.Skein.ReducedStatedSkeinAlgebra

open BasedQuantumTorus QuantumTrace

variable {R : Type*} [CommRing R] {ω : Rˣ}

/-- Müller's basis is independent on a triangulated surface. -/
theorem linearIndepOn_signedMullerBasis_triangulated {S : MarkedSurface}
    (T : IdealTriangulation S) :
    LinearIndepOn R id (signedMullerBasis S ω⁻¹) := by
  obtain ⟨f, hf⟩ := exists_isQuantumTrace (R := R) (ω := ω) T
  obtain ⟨F, hF⟩ := exists_comp_quotientMap_eq fun α hα => hf.apply_badArc_eq_zero hα
  exact LinearIndependent.of_comp F.toLinearMap (hf.linearIndepOn_map_signedMullerBasis hF)

end Canon.Skein.ReducedStatedSkeinAlgebra

end
