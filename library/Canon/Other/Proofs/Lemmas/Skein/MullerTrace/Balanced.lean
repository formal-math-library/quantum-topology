import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Assembly
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.BalancedTrace
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.SingleArcValue
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.Value
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftAlgHom
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.CornerGeneration
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.SurfaceTrace
import Canon.Other.Proofs.Lemmas.Skein.Reduced.BadArcTrace

/-!
# The traces of the Muller algebra of a triangulated surface

The shift map followed by a quantum trace that kills the bad arcs is, for every triangulation, an
injective map to the balanced algebra, and it sends every edge to a unit multiple of the monomial of
the shifted edge.

## Main results

* `Canon.MarkedSurface.BoundaryMarked.hasBalancedTraces`
-/

noncomputable section

open MulOpposite
open scoped TensorProduct Manifold

namespace Canon.MarkedSurface

open Skein BasedQuantumTorus IdealTriangulation

variable {S : MarkedSurface} {k : Type} [CommRing k]

/-- A surface with all marked points on the boundary has traces of its Muller algebra over every
commutative ring, with their values on the edges. -/
theorem BoundaryMarked.hasBalancedTraces (hb : S.BoundaryMarked) (v : kˣ) :
    HasBalancedTraces S k v := by
  intro T
  obtain ⟨B⟩ := exists_shiftBoxes hb
  obtain ⟨f, hf⟩ := QuantumTrace.exists_isQuantumTrace (ω := v⁻¹) T
  obtain ⟨G, Tp, π, g, φ, μ, htri, hG, hcorner, hsum, hinj, hbal, hval⟩ :=
    MullerAlgebra.exists_balancedTrace B T (B.shiftHom v)
      (fun D hD h H => ⟨_,
        (B.shiftHom_mk v _).trans (B.shiftValue_eq_smul_mk_of_order v H)⟩)
      hf (fun α hα => hf.apply_badArc_eq_zero hα)
      fun P hP T' g hg γ => exists_value_eq_smul_monomial_endEdge hP T' g hg γ
  exact ⟨μ, hinj, hbal, MullerAlgebra.exists_value_of_isEdgeLink B htri hG μ
    (fun α => φ (StatedSkeinAlgebra.mk S.puncturedOrientation (v⁻¹)⁻¹ α))
    (fun α α' h => by rw [StatedSkeinAlgebra.mk_eq_of_isIsotopic h])
    (fun D hD h H => let ⟨z, e⟩ := hval D hD h H; ⟨_, Units.isUnit (v ^ z), e⟩)
    fun α β hp hn hloop j hj τ hτ =>
      hn.exists_isUnit_eq_smul_monomial_of_turnsTwice htri hG hcorner hsum hp hloop hj hτ⟩

end Canon.MarkedSurface

end
