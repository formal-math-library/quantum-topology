import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.Assembly
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.InjectiveValues
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.LeftEnds
import Canon.Other.Proofs.Lemmas.Skein.Reduced.BasisCases
import Canon.Other.Proofs.Lemmas.Skein.Reduced.BasisTriangulated
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerProper
import Canon.Other.Proofs.Lemmas.Skein.StatedSmall.Independence
import Canon.Other.Proofs.Lemmas.Skein.StatedSmall.Spanning

/-!
# Müller's basis of the reduced stated skein algebra

The basis follows from the quantum trace on triangulated surfaces, which also shows that none of
their corner arcs is trivial, and from the counit of the bigon on discs with few marked points.

## Main results

* `Canon.Skein.ReducedStatedSkeinAlgebra.linearIndepOn_and_span_signedMullerBasis`
-/

noncomputable section

open Set Metric MulOpposite
open scoped Manifold

namespace Canon.Skein.ReducedStatedSkeinAlgebra

open BasedQuantumTorus QuantumTrace

variable {R : Type*} [CommRing R] {ω : Rˣ}

/-- Müller's basis theorem at the parameter `ω⁻¹`. -/
theorem linearIndepOn_and_span_signedMullerBasis
    (S : MarkedSurface) (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    LinearIndepOn R id (signedMullerBasis S ω⁻¹) ∧
      Submodule.span R (signedMullerBasis S ω⁻¹) = ⊤ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R (ReducedStatedSkeinAlgebra S ω⁻¹)
    exact ⟨linearIndependent_of_subsingleton, Subsingleton.elim _ _⟩
  refine signedMullerBasis_of_cases ω⁻¹ (fun T t => ⟨?_, ?_⟩) (fun T e hM hT hc => ⟨?_, ?_⟩) S hS
  · exact linearIndepOn_signedMullerBasis_triangulated t
  · obtain ⟨f, hf⟩ := exists_isQuantumTrace (R := R) (ω := ω) t
    exact span_signedMullerBasis_eq_top hf.isBadArc_cornerArc
      fun _ hx => t.exists_marked_mem_boundary hx
  · obtain ⟨φ, hφ⟩ := BigonSkeinAlgebra.exists_standardEquiv
      ⟨BigonSkeinAlgebra.injective_fromEntries ω⁻¹, BigonSkeinAlgebra.surjective_fromEntries⟩
    exact linearIndepOn_signedMullerBasis_disc ω⁻¹ e hM hT.1 hc
      (CoordinateSL2.counit.comp φ.toAlgHom) fun ν μ => BigonSkeinAlgebra.counit_arc hφ ν μ
  · exact span_signedMullerBasis_disc ω⁻¹ e hM hT.1 hT.2

end Canon.Skein.ReducedStatedSkeinAlgebra

end
