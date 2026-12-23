import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Invariant
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Assoc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ClosedValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.Compression
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.Step
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurgeryTrade.Vector

/-!
# Compression spans

For `r` not divisible by `4` a connected surface with a point of no integral degree that is not
simply connected is spanned by finitely many cobordisms out of such surfaces with smaller first
cohomology: the surgery trade makes one band span.

## Main results

* `Canon.DecoratedSurface.IsNonIntegralConnected.exists_compression_of_not_dvd`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface.IsNonIntegralConnected

open DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

/-- For `r` not divisible by `4` a connected surface with a point of no integral degree that is not
simply connected is spanned by finitely many such surfaces with smaller first cohomology. -/
theorem exists_compression_of_not_dvd (hr : ¬ 4 ∣ r) (hP : IsStatePairing P)
    {T : DecoratedSurface r} (hT : T.IsNonIntegralConnected)
    (hsc : ¬ SimplyConnectedSpace T.surface.carrier) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → DecoratedSurface r)
      (G : ∀ j, DecoratedCobordism (R j) T), IsSpanningStateFamily P G ∧
        ∀ j, (R j).IsNonIntegralConnected ∧
          finrank ℝ (RealFirstCohomology (R j).surface.carrier) <
            finrank ℝ (RealFirstCohomology T.surface.carrier) := by
  have hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z :=
    existsUnique_isZValue (ColouredTriple.existsUnique_isExtendedCGPInvariant hr)
      (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr)
  refine hT.exists_compression P (fun B γ c hc hn hcut L hL => ?_) hsc
  refine B.exists_isSpanningFamily hP hZ (fun M N => exists_isComposite M N)
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ =>
      IsComposite.isDiffeomorphic_assoc (fun h h' => h.isDiffeomorphic h') h₁ h₂ h₃ h₄)
    (fun W x σ τ ψ G K δ α n V h hG hGW hK hband hδ hα hω hV => ?_) hc hn hcut L hL
  exact hP.exists_vector_eq_smul_sum_of_surgery hr W x σ τ ψ h G hG.symm hGW K hK
    (fun i t => congrFun (hband i) t) δ (QuotientAddGroup.mk α) hδ hω
    (UnrolledWeightModule.kirbyColour r α) ⟨α, hα, rfl, rfl⟩ V n hV

end Canon.DecoratedSurface.IsNonIntegralConnected

end
