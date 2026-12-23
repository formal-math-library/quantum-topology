import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.InjectiveNormal
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.NormalTrace
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Kernel
import Canon.Other.Proofs.Skein.QuantumTrace.StatedTrace

/-!
# The trace of the Muller algebra

A quantum trace that kills the bad arcs, after the shift map to the reduced stated skein algebra,
gives a map of the Muller algebra to the balanced algebra. It is injective when the triangle maps
with the corner values are homogeneous.

## Main results

* `Canon.MarkedSurface.MullerAlgebra.exists_balancedTrace`
-/

noncomputable section

open MulOpposite
open scoped TensorProduct Manifold

namespace Canon.MarkedSurface

open Skein BasedQuantumTorus IdealTriangulation

variable {S : MarkedSurface} {k : Type} [CommRing k] {v : kˣ}

/-- A shift map of the Muller algebra followed by a quantum trace is an injective map to the
balanced algebra with, up to powers of `v`, the values of the trace on slid tangles. -/
theorem MullerAlgebra.exists_balancedTrace (B : ShiftBoxes S) (T : IdealTriangulation S)
    (Ψ : MullerAlgebra S k v →ₐ[k] ReducedStatedSkeinAlgebra S v)
    (hΨ : ∀ (D : CurveDiagram S) (hD : D.IsCrossingless)
      (h : Fin hD.flatLink.numCurves → ℝ → ℝ) (H : IsShiftHeight B hD.flatLink h),
      ∃ z : ℤ, Ψ (mk k v hD.flatLink) = ((v ^ z : kˣ) : k) •
        ReducedStatedSkeinAlgebra.mk S v (B.shiftTangle hD.flatLink h H.toIsLinkHeight))
    {f : StatedSkeinAlgebra S.puncturedOrientation (v⁻¹)⁻¹ →ₐ[k]
      (T.gluing.balancedAlgebra v⁻¹)ᵐᵒᵖ}
    (hf : T.IsQuantumTrace v⁻¹ f)
    (hkill : ∀ α, IsBadArc S α →
      f (StatedSkeinAlgebra.mk S.puncturedOrientation (v⁻¹)⁻¹ α) = 0)
    (hhom : ∀ (P : MarkedSurface), P.IsIdealTriangle → ∀ (T' : IdealTriangulation P)
      (g : StatedSkeinAlgebra P.puncturedOrientation (v⁻¹)⁻¹ →ₐ[k]
        (T'.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ),
      (T'.HasCornerValues v⁻¹ fun α =>
        unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation (v⁻¹)⁻¹ α))) →
      ∀ γ : StatedTangle P.punctured, ∃ c : k,
        unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation (v⁻¹)⁻¹ γ)) =
          c • monomial v⁻¹ T'.gluing.skewAdjacency (signSum (T'.endEdge γ.toTangle) γ.state)) :
    ∃ (G : SurfaceGluing S) (Tp : ∀ j, IdealTriangulation (G.piece j))
      (π : ∀ j, Fin (Tp j).numEdges → Fin T.numEdges)
      (g : ∀ j, StatedSkeinAlgebra (G.piece j).puncturedOrientation (v⁻¹)⁻¹ →ₐ[k]
        ((Tp j).gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ)
      (φ : StatedSkeinAlgebra S.puncturedOrientation (v⁻¹)⁻¹ →ₗ[k]
        T.gluing.ChekhovFockAlgebra v⁻¹)
      (μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ),
      (∀ j, (G.piece j).IsIdealTriangle) ∧ G.IsCompatible T Tp π ∧
      (∀ j, (Tp j).HasCornerValues v⁻¹ fun α =>
        unop (g j (StatedSkeinAlgebra.mk (G.piece j).puncturedOrientation (v⁻¹)⁻¹ α))) ∧
      (∀ (α : StatedTangle S.punctured) (β : ∀ j, Tangle (G.piece j).punctured),
        G.IsPreimage α.toTangle β →
          gluingMapPi v⁻¹ T.gluing.skewAdjacency v⁻¹ (fun j => (Tp j).gluing.skewAdjacency) π
              (φ (StatedSkeinAlgebra.mk S.puncturedOrientation (v⁻¹)⁻¹ α)) =
            ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod k fun j =>
              unop (g j (StatedSkeinAlgebra.mk (G.piece j).puncturedOrientation (v⁻¹)⁻¹
                ⟨β j, s j⟩))) ∧
      Function.Injective μ ∧ (∀ x, unop (μ x) ∈ T.gluing.balancedAlgebra v⁻¹) ∧
      ∀ (D : CurveDiagram S) (hD : D.IsCrossingless)
        (h : Fin hD.flatLink.numCurves → ℝ → ℝ) (H : IsShiftHeight B hD.flatLink h),
        ∃ z : ℤ, unop (μ (mk k v hD.flatLink)) =
          ((v ^ z : kˣ) : k) • φ (StatedSkeinAlgebra.mk S.puncturedOrientation (v⁻¹)⁻¹
            (B.shiftTangle hD.flatLink h H.toIsLinkHeight)) := by
  -- the shift map at the parameter written as a double inverse
  obtain ⟨Ψ', hΨ'⟩ : ∃ Ψ' : MullerAlgebra S k v →ₐ[k] ReducedStatedSkeinAlgebra S (v⁻¹)⁻¹,
      ∀ (D : CurveDiagram S) (hD : D.IsCrossingless)
        (h : Fin hD.flatLink.numCurves → ℝ → ℝ) (H : IsShiftHeight B hD.flatLink h),
        ∃ z : ℤ, Ψ' (mk k v hD.flatLink) = ((v ^ z : kˣ) : k) •
          ReducedStatedSkeinAlgebra.mk S (v⁻¹)⁻¹
            (B.shiftTangle hD.flatLink h H.toIsLinkHeight) := by
    rw [inv_inv]
    exact ⟨Ψ, hΨ⟩
  obtain ⟨g', hg'⟩ := ReducedStatedSkeinAlgebra.exists_comp_quotientMap_eq hkill
  obtain ⟨G, Tp, π, g, htri, hG, hcorner, hsum⟩ := hf
  let ι : (T.gluing.balancedAlgebra v⁻¹)ᵐᵒᵖ →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ :=
    AlgHom.op (T.gluing.balancedAlgebra v⁻¹).val
  let φ : StatedSkeinAlgebra S.puncturedOrientation (v⁻¹)⁻¹ →ₗ[k]
      T.gluing.ChekhovFockAlgebra v⁻¹ :=
    (opLinearEquiv k).symm.toLinearMap ∘ₗ (ι.comp f).toLinearMap
  let μ := ι.comp (g'.comp Ψ')
  have hval : ∀ (D : CurveDiagram S) (hD : D.IsCrossingless)
      (h : Fin hD.flatLink.numCurves → ℝ → ℝ) (H : IsShiftHeight B hD.flatLink h),
      ∃ z : ℤ, unop (μ (mk k v hD.flatLink)) =
        ((v ^ z : kˣ) : k) • φ (StatedSkeinAlgebra.mk S.puncturedOrientation (v⁻¹)⁻¹
          (B.shiftTangle hD.flatLink h H.toIsLinkHeight)) := fun D hD h H => by
    obtain ⟨z, e⟩ := hΨ' D hD h H
    refine ⟨z, ?_⟩
    show unop (ι (g' (Ψ' (mk k v hD.flatLink)))) = _
    rw [e, map_smul, map_smul, unop_smul, ReducedStatedSkeinAlgebra.mk, ← AlgHom.comp_apply g',
      hg']
    rfl
  refine ⟨G, Tp, π, g, φ, μ, htri, hG, hcorner, hsum, ?_, fun x => (unop (g' (Ψ' x))).2, hval⟩
  refine (injective_of_shiftValue B T G Tp htri hG μ
    (fun α => φ (StatedSkeinAlgebra.mk S.puncturedOrientation (v⁻¹)⁻¹ α))
    (fun α α' h => by rw [StatedSkeinAlgebra.mk_eq_of_isIsotopic h])
    (fun D hD h H => let ⟨z, e⟩ := hval D hD h H; ⟨_, Units.isUnit (v ^ z), e⟩)
    fun α β hα hn => ?_).1
  exact hn.hasUnitLead_of_hasCornerValues (g := g) htri hG hcorner
    (fun j => hhom _ (htri j) (Tp j) (g j) (hcorner j)) hα (hsum _ β hn.isPreimage)

end Canon.MarkedSurface

end
