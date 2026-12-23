import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Balanced
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.ClassSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Existence
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.TriangleTrace
import Canon.Other.Proofs.Lemmas.Skein.Stated.Span

/-!
# The quantum trace from the homomorphism of state sums of classes

For a cutting into ideal triangles compatible with a triangulation, the homomorphism of state sums
of classes followed by the traces of the triangles, whose values on stated tangles are multiples of
the monomials of the sums of the signs over the edges, gives a quantum trace.

## Main results

* `Canon.QuantumTrace.exists_isQuantumTrace_of_classHom`: the trace.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.QuantumTrace

open Skein BasedQuantumTorus MulOpposite

variable {S : MarkedSurface} {R : Type*} [CommRing R] {ω : Rˣ} {T : IdealTriangulation S}
  {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- The homomorphism of state sums of classes followed by homogeneous traces of the triangles of a
compatible cutting gives a quantum trace, whose values are the state sums of these traces. -/
theorem exists_isQuantumTrace_of_classHom (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π)
    (g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
      ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω (pieceValue g k))
    (hspan : ∀ k α, pieceValue g k α ∈ Submodule.span R
      {monomial ω (Tp k).gluing.skewAdjacency (signSum ((Tp k).endEdge α.toTangle) α.state)})
    (ρ : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[R]
      ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹)
    (hρ : ∀ α β, G.IsPreimage α.toTangle β →
      ρ (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α) = G.classSum ω⁻¹ α β) :
    ∃ f, T.IsQuantumTrace ω f ∧ ∀ α β, G.IsPreimage α.toTangle β →
      gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π
          (unop (f (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) :
            T.gluing.balancedAlgebra ω) = traceSum g α β := by
  obtain ⟨φ, hφ⟩ := hG.exists_face_equiv
  have htwist := T.gluing.prod_zpow_pieces ω φ fun k f => (hφ k f).2
  let L : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₗ[R]
      ⨂[R] k, (Tp k).gluing.ChekhovFockAlgebra ω := piecesMap g ∘ₗ ρ.toLinearMap
  let B := (T.gluing.balancedAlgebra ω).toSubmodule.map
    (gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π)
  have hclass : ∀ α, L (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α) ∈ B := fun α => by
    obtain ⟨α', β, hi, hβ⟩ := hG.exists_isIsotopic_isPreimage α
    rw [StatedSkeinAlgebra.mk_eq_of_isIsotopic hi]
    show piecesMap g (ρ _) ∈ B
    rw [hρ α' β hβ, ← traceSum_eq]
    exact hG.stateValue_mem_map_balancedAlgebra (fun k => (Tp k).endEdge)
      (fun k _ _ _ => (Tp k).endEdge_eq_iff.symm)
      (fun k a => Or.inr ⟨(Tp k).isBalanced_signSum_endEdge (htri k) a, hspan k a⟩) hβ
  have hbal : ∀ x, L x ∈ B := fun x => by
    let q : TangleModule S.punctured R →ₐ[R] StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ :=
      Ideal.Quotient.mkₐ R _
    obtain ⟨y, rfl⟩ : ∃ y, q y = x := Ideal.Quotient.mk_surjective x
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add]
      exact B.add_mem ha hb
    | single γ r =>
      induction γ using Quotient.inductionOn with
      | h γ =>
        change L (q (MonoidAlgebra.single (TangleClass.mk γ) r)) ∈ B
        rw [show MonoidAlgebra.single (TangleClass.mk γ) r = r • freeClass R γ by simp [freeClass],
          map_smul, map_smul]
        exact B.smul_mem r (hclass γ)
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_op_gluingMapPi htwist (fun i => hG.2.1 i)
    (T.gluing.balancedAlgebra ω) L (by simp [L, piecesMap_one]) (fun x y => by
      simp [L, piecesMap_mul]) hbal
  have hsum := fun α β (hβ : G.IsPreimage α.toTangle β) =>
    (hf (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)).trans
      ((congrArg (piecesMap g) (hρ α β hβ)).trans (traceSum_eq g α β).symm)
  exact ⟨f, ⟨G, Tp, π, g, htri, hG, hcorner, hsum⟩, hsum⟩

end Canon.QuantumTrace

end
