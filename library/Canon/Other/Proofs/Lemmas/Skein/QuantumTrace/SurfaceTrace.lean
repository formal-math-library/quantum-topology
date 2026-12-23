import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceGluing
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.ClassInvariance
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelTrace
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.TraceExistence

/-!
# The quantum trace of a triangulated surface

The state sums of classes over a compatible cutting are the values of one algebra homomorphism, and
followed by the trace of the model triangle on the faces it is a quantum trace of the triangulation.

## Main results

* `Canon.SurfaceGluing.IsCompatible.existsUnique_classHom`: the homomorphism.
* `Canon.QuantumTrace.exists_isQuantumTrace`: the trace of one triangulation.
-/

noncomputable section

open Set Function
open scoped Manifold TensorProduct

namespace Canon

open Skein

namespace SurfaceGluing.IsCompatible

variable {S : MarkedSurface} {R : Type*} [CommRing R] {T : IdealTriangulation S}
  {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} {u : Rˣ}

/-- For a compatible cutting, the state sums of classes are the values of exactly one algebra
homomorphism. -/
theorem existsUnique_classHom (h : G.IsCompatible T Tp π) :
    ∃! ρ : StatedSkeinAlgebra S.puncturedOrientation u →ₐ[R]
        ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u,
      ∀ α β, G.IsPreimage α.toTangle β →
        ρ (StatedSkeinAlgebra.mk S.puncturedOrientation u α) = G.classSum u α β := by
  obtain ⟨b, hb, hcuts, hiff⟩ := h.exists_bands
  exact SurfaceGluing.existsUnique_classHom hb hcuts (fun α hα => (hiff α.toTangle).1 hα)
    h.exists_isIsotopic_isPreimage fun _ _ _ _ hi hβ hβ' => h.classSum_eq_of_isIsotopic hi hβ hβ'

end SurfaceGluing.IsCompatible

namespace QuantumTrace

open BasedQuantumTorus

variable {S : MarkedSurface} {R : Type*} [CommRing R] {ω : Rˣ} {T : IdealTriangulation S}
  {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- State sums of traces of the pieces of a compatible cutting agree on isotopic tangles. -/
theorem traceSum_eq_of_isIsotopic (hG : G.IsCompatible T Tp π)
    (g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
      ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    {α α' : StatedTangle S.punctured} {β β' : ∀ k, Skein.Tangle (G.piece k).punctured}
    (hi : α.IsIsotopic α') (hβ : G.IsPreimage α.toTangle β) (hβ' : G.IsPreimage α'.toTangle β') :
    traceSum g α β = traceSum g α' β' := by
  rw [traceSum_eq, traceSum_eq, hG.classSum_eq_of_isIsotopic hi hβ hβ']

/-- A triangulated surface has a quantum trace. -/
theorem exists_isQuantumTrace (T : IdealTriangulation S) : ∃ f, T.IsQuantumTrace ω f := by
  obtain ⟨g, hval, hspan⟩ := exists_triangleMap (R := R) (ω := ω)
  obtain ⟨ρ, hρ, -⟩ := T.isCompatible_faceGluing.existsUnique_classHom (u := ω⁻¹)
  obtain ⟨f, hf, -⟩ := exists_isQuantumTrace_of_classHom T.isIdealTriangle_faceGluing
    T.isCompatible_faceGluing (fun _ => g) (fun _ => hval.1) (fun _ => hspan) ρ hρ
  exact ⟨f, hf⟩

end QuantumTrace

end Canon

end
