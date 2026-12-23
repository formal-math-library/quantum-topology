import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.ColourSeries
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootColourInduction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootValueInputs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.SlotRange

/-!
# The value at a root of the twist value of the universal invariant

When the universal invariant of a bottom tangle lies in the completed plain core that keeps track
of the mixed form, the tables of twist forms and of the traces of the colours are integral and
Laurent, the partial evaluations are central, and the pairings with colours are the coloured
invariants of the closure. So the element of the Habiro ring of its twist value takes at a root of
`Z'_g` the value of the invariant of the manifold that the tangle presents.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Theorem 8.1.

## Main results

* `Canon.FormalQuantumGroup.IsTwistTensorValue.isLieWRTInvariant_eval`
-/

noncomputable section

open PowerSeries
open scoped LaurentPolynomial

namespace Canon.FormalQuantumGroup

open BottomTangleDiagram (slotTable)
open CartanDatum LusztigSpecialisation

variable {I : Type} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  {n : ℕ}

/-- **The value at a root of the twist value of the universal invariant.** -/
theorem IsTwistTensorValue.isLieWRTInvariant_eval [Nonempty I] (h : IsStandardData D d w)
    {ε : Fin n → ℤˣ} {T : BottomTangleDiagram n} {L : SpatialFramedLink} {z : PowerSeries ℂ}
    (hz : IsTwistTensorValue D d w ε (rootUniversalInvariant D d w h T) z)
    (hmem : rootUniversalInvariant D d w h T ∈ evenPlainMixedCompletion D d w n)
    (hT : T.IsFramedPresentation (fun i ↦ (ε i : ℤ)) L) {M : ClosedOrientedManifold 3}
    (hM : M.IsPresentedBy L) {ζ : ℂˣ} (hζ : D.IsWRTRoot ζ) {J : HabiroRing ℤ}
    (hJ : HabiroRing.seriesValue (constantCoeff_parameterHom_T 1) J = z) :
    M.IsLieWRTInvariant D ζ
      (HabiroRing.eval (D.quantumParameter ζ : ℂ) hζ.isOfFinOrder_quantumParameter J) := by
  classical
  have := h.isFiniteType.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  have : IsSymmetrisedCartan D.a d :=
    ⟨h.symmetric, fun i ↦ D.a_self i, fun _ _ hij ↦ D.a_nonpos hij⟩
  obtain ⟨u, hu⟩ := hζ.exists_curlValue
  obtain ⟨c, hc, t, hsum, ht, hval⟩ := hz.exists_slotPairing h
  obtain ⟨size, Λ, top, hΛ⟩ := exists_colourReps h
  set tr : (I → ℕ) → PBWIndex w → PowerSeries ℂ := fun l ↦ (Λ l).toMatrixRep.traceTable h
  obtain ⟨_, hF⟩ := SlicedTangle.exists_representsFramed_reverseComponents hT.2.2
  obtain ⟨s, m, β, f, P, hs, hs1, hsv, hl, hP, hPsum⟩ := BottomTangleDiagram.exists_colourSeries h T
    (fun i ↦ (ε i : ℤ)) hF Λ (fun l ↦ (hΛ l).2.1) (fun l ↦ (hΛ l).1) hc hsum
    (D.kirbyCandidate ζ).support
  -- the tables
  have hti : ∀ e, IsIntegralTable h (evenMonomial D d w) (pbwScaleRoot D) (t e) := fun e ↦
    h.isIntegralTable_twistFormValue (ht e) fun K ↦ by
      obtain ⟨v, hv, -⟩ := h.existsUnique_isTwistFormValue e
        (h.pbwScaleRoot_smul_rootLeg_evenMonomial_mem K)
      have : v ∈ rootCyclotomicRing ∧ ∃ a g, a ≠ 0 ∧
          parameterHom a * v = pbwScaleRoot D K * parameterHom g := by
        rcases Int.units_eq_one_or e with e' | e' <;> rw [e'] at hv
        · exact h.twistFormValue_one_generator K hv
        · exact h.twistFormValue_neg_one_generator K hv
      exact ⟨v, this.1, hv, this.2⟩
  have htl : ∀ e, IsLaurentTable h (evenMixedMonomial D d w) (t e) := fun e ↦ by
    have hj := ht e
    rcases Int.units_eq_one_or e with e' | e' <;> rw [e'] at hj ⊢
    · exact h.isLaurentTable_twistFormValue_one hj
    · exact h.isLaurentTable_twistFormValue_neg_one hj
  refine hT.isLieWRTInvariant_eval hM hζ h hu t tr (fun e c₁ y hc₁ hy hcen x hx ↦ ?_)
    (fun l c₁ y hc₁ hy hcen x hx ↦ ?_) hc (U := (mixedPower D d w 1).toAddSubgroup)
    (fun a ha κ ↦ h.pbwScale_dvd_of_mem_mixedPower (a := a) ha (0, κ, 0))
    (fun a ha ↦ h.mem_range_seriesValue_slotPairing hmem hc hsum t tr ε
      ↑(D.kirbyCandidate ζ).support hti (fun l _ ↦ (hΛ l).2.1.isIntegralTable_rootTrace h) a ha)
    (fun i a hlt hge ↦ ?_) hF hl hs hs1 hsv P (fun g hg ↦ hP g hg _ _
        (h.isFiniteType.rMatrixRoot_pow ζ)) hPsum
    hζ.isOfFinOrder_rMatrixRoot hζ.isOfFinOrder_quantumParameter (hJ.trans (hval tr).symm)
  · obtain ⟨τ, hτ⟩ := h.exists_twistFunctional e
    set σ : (Fin 1 → PBWIndex w) ≃ PBWIndex w := Equiv.funUnique (Fin 1) (PBWIndex w)
    have hy₁ : HasAdicSum (X : PowerSeries ℂ)
        (fun K ↦ c₁ (fun _ ↦ K) • (h.coreMonomial K : RootPower D.a d 1)) y :=
      hy.comp_equiv σ.symm
    have hnull : IsAdicNull (X : PowerSeries ℂ) (fun K ↦ c₁ fun _ ↦ K) := fun N ↦
      (hc₁ N).preimage σ.symm.injective.injOn
    have hmem₁ : y ∈ coreTensorPower D d w h 1 := ⟨c₁, hc₁, hy⟩
    have hsy := h.hasAdicSum_apply τ hnull (x := ⟨y, hmem₁⟩) hy₁
    simp only [smul_eq_mul, show ∀ K, τ (h.coreMonomial K) = t e K from fun K ↦
      (hτ (h.coreMonomial K)).unique h.isTopologicalBasis h.isUnit_det (ht e K)] at hsy
    rw [hx.unique series_eq_zero hsy, ← Nat.card_eq_fintype_card]
    exact h.natCard_mul_twistDenominator_mul_eq (hτ ⟨y, hmem₁⟩) hc₁ hy hcen
  · have hsy := (hy.comp_equiv (Equiv.funUnique (Fin 1) (PBWIndex w)).symm).map
      ((Λ l).toMatrixRep.rootTrace w)
    simp only [Function.comp_def, map_smul, smul_eq_mul] at hsy
    rw [hx.unique series_eq_zero hsy, h.rootTrace_of_commute (hΛ l).1 hc₁ hy hcen,
      LatticeRep.rootTrace_one_eq_parameterHom h l (hΛ l).2.2, mul_comm]
  · obtain ⟨y, hymem, hy⟩ := h.exists_partialPairing_mem_mixedCompletion hmem hc hsum t tr ε
      ↑(D.kirbyCandidate ζ).support hti htl (fun l _ ↦ (hΛ l).2.1.isIntegralTable_rootTrace h)
      (fun l _ ↦ (hΛ l).2.1.isLaurentTable_rootTrace h) i a hlt hge
    refine ⟨y, _, hy, h.commute_partialEvaluation hc hsum (fun j ↦ ?_) i hy
      (isAdjointFixed_rootUniversalInvariant h T), hymem⟩
    rcases a j with _ | l
    · exact h.isAdjointInvariantTable_twist (ε j) (ht (ε j))
    · exact h.isAdjointInvariantTable_trace (Λ l).toMatrixRep

end Canon.FormalQuantumGroup

end
