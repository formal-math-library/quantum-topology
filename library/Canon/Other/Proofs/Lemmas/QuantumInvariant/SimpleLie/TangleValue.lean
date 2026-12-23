import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.Integrality
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootColourInduction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistInvariantAtRoot
import Canon.Other.Proofs.QuantumGroup.SimpleDatum

/-!
# The element of the Habiro ring of a bottom tangle

The twist value of the universal invariant of a bottom tangle that presents a manifold is the
series of an element of the Habiro ring in `q` whose values at roots of unity are the invariants
of the manifold. It is enough to know this for serpentines, as both sides depend only on the
framed closure.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Theorems 7.3 and 8.1.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.exists_habiroRing_twistValue`
-/

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

open BottomTangleDiagram CartanDatum

variable {I : Type} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

/-- **The value of a presentation.** -/
theorem exists_habiroRing_twistValue (hD : D.IsNormalisedSimple) (h : IsStandardData D d w)
    {n : ℕ}
    (T : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (L : SpatialFramedLink)
    (hT : T.IsFramedPresentation (fun i ↦ (ε i : ℤ)) L) :
    ∃ J : HabiroRing ℤ,
      IsTwistTensorValue D d w ε (rootUniversalInvariant D d w h T) (habiroSeries J) ∧
      ∀ (M : ClosedOrientedManifold 3) (ζ : ℂˣ)
        (hξ : IsOfFinOrder ((ζ : ℂ) ^ (2 * D.connectionIndex))), M.IsPresentedBy L →
        D.IsWRTRoot ζ →
        M.IsLieWRTInvariant D ζ
          (HabiroRing.eval ((ζ : ℂ) ^ (2 * D.connectionIndex)) hξ J) := by
  have : Nonempty I := hD.1.2.1
  obtain ⟨z, hz, -⟩ := h.existsUnique_isTwistTensorValue ε
    (h.rootUniversalInvariant_mem_coreTensorPower T hT.2.1)
  obtain ⟨k, P, hP, hS, hz'⟩ := h.exists_serpentine_isTwistTensorValue hT hz
  have hmem := h.serpentine_mem_mixedCompletion hS.2.1
  obtain ⟨J, hJ⟩ : z ∈ habiroSeries.range := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [(h.existsUnique_isTwistTensorValue ε (h.rootUniversalInvariant_mem_coreTensorPower _
        hS.2.1)).unique hz' (h.isTwistTensorValue_rootUniversalInvariant_one hS.2.1 ε)]
      exact one_mem _
    · exact h.twistTensorValue_mem_range_habiroSeries hn hmem hz'
  refine ⟨J, hJ.symm ▸ hz, fun M ζ hξ hM hζ ↦ ?_⟩
  have hv : HabiroRing.seriesValue (constantCoeff_parameterHom_T 1)
      (HabiroRing.expand 2 J) = z := by
    have h2 : parameterHom (LaurentPolynomial.T 2) = parameterHom (LaurentPolynomial.T 1) ^ 2 := by
      rw [← map_pow, LaurentPolynomial.T_pow]
      norm_num
    rw [HabiroRing.seriesValue_expand _ (constantCoeff_parameterHom_T 2) h2]
    exact hJ
  have key := hz'.isLieWRTInvariant_eval h hmem hS hM hζ hv
  rw [HabiroRing.eval_expand] at key
  convert key using 2
  simp [CartanDatum.quantumParameter, ← pow_mul, mul_comm]

end Canon.FormalQuantumGroup.IsStandardData

end
