import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AdInvariant
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.MixedTwistValues
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.TwistNegative
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.PartialEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.TraceDimension
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.TwistTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.TraceTables
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootColourClosure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootColourStep
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.SlotRange
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.SlotTables

/-!
# The twist values lie in the Habiro ring in `q`

Let the universal invariant of a bottom tangle lie in the completed plain core that keeps track of
the mixed form. With root colours of distinct twists in all slots its pairing lies in the Habiro
ring in `q`. Downwards on the slots: the evaluation in all slots but one is central in the completed
core, so the colours of that slot off the levels of the others determine the parity of its twist
value. So the twist value of all slots lies in the Habiro ring in `q`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Theorem 7.3 and Proposition 8.28.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.twistTensorValue_mem_range_habiroSeries`
-/

noncomputable section

open PowerSeries
open scoped LaurentPolynomial

namespace Canon

namespace FormalQuantumGroup.IsStandardData

open BottomTangleDiagram (slotTable)

variable {I : Type} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

/-- **The twist values lie in the Habiro ring in `q`** when the universal invariant lies in the
completed plain core that keeps track of the mixed form. -/
theorem twistTensorValue_mem_range_habiroSeries [Nonempty I] (h : IsStandardData D d w) {n : ℕ}
    (hn : 0 < n) {T : BottomTangleDiagram n}
    (hx : rootUniversalInvariant D d w h T ∈ evenPlainMixedCompletion D d w n)
    {ε : Fin n → ℤˣ} {z : PowerSeries ℂ}
    (hz : IsTwistTensorValue D d w ε (rootUniversalInvariant D d w h T) z) :
    z ∈ habiroSeries.range := by
  classical
  have : IsSymmetrisedCartan D.a d :=
    ⟨h.symmetric, fun i ↦ D.a_self i, fun _ _ hij ↦ D.a_nonpos hij⟩
  obtain ⟨c, hc, t, hsum, ht, hval⟩ := hz.exists_slotPairing h
  obtain ⟨size, Λ, top, hΛ⟩ := exists_colourReps h
  set tr : (I → ℕ) → PBWIndex w → PowerSeries ℂ := fun l ↦ (Λ l).toMatrixRep.traceTable h
  set f := slotTable t tr ε with hf
  -- the tables
  have hint : ∀ j a, IsIntegralTable h (evenMonomial D d w) (pbwScaleRoot D) (f j a) := by
    rintro j (_ | l)
    · refine h.isIntegralTable_twistFormValue (ht (ε j)) fun J ↦ ?_
      obtain ⟨v, hv, -⟩ := h.existsUnique_isTwistFormValue (ε j)
        (h.pbwScaleRoot_smul_rootLeg_evenMonomial_mem J)
      have : v ∈ rootCyclotomicRing ∧ ∃ a g, a ≠ 0 ∧
          parameterHom a * v = pbwScaleRoot D J * parameterHom g := by
        rcases Int.units_eq_one_or (ε j) with e | e <;> rw [e] at hv
        · exact h.twistFormValue_one_generator J hv
        · exact h.twistFormValue_neg_one_generator J hv
      exact ⟨v, this.1, hv, this.2⟩
    · exact (hΛ l).2.1.isIntegralTable_rootTrace h
  have hlau : ∀ j a, IsLaurentTable h (evenMixedMonomial D d w) (f j a) := by
    rintro j (_ | l)
    · have hj := ht (ε j)
      show IsLaurentTable h _ (t (ε j))
      rcases Int.units_eq_one_or (ε j) with e | e <;> rw [e] at hj ⊢
      · exact h.isLaurentTable_twistFormValue_one hj
      · exact h.isLaurentTable_twistFormValue_neg_one hj
    · exact (hΛ l).2.1.isLaurentTable_rootTrace h
  have hinv : ∀ j a, IsAdjointInvariantTable h (f j a) := by
    rintro j (_ | l)
    · exact h.isAdjointInvariantTable_twist (ε j) (ht (ε j))
    · exact h.isAdjointInvariantTable_trace (Λ l).toMatrixRep
  have hrange : ∀ a, slotPairing hc f a ∈
      (HabiroRing.seriesValue (constantCoeff_parameterHom_T 1)).range := fun a ↦
    h.mem_range_seriesValue_tensorPairing hx hc hsum fun i ↦ hint i (a i)
  -- the colour of a root
  set m : (I →₀ ℤ) → I → ℕ := fun r i ↦ (D.weightLattice.rootHom r i).toNat
  suffices key : ∀ i ≤ n, ∀ r : Fin n → I →₀ ℤ,
      (∀ j : Fin n, (j : ℕ) < i → D.weightLattice.rootHom (r j) = fun s ↦ (m (r j) s : ℤ)) →
      (∀ j l : Fin n, (j : ℕ) < i → (l : ℕ) < i →
        D.twistExponentOfRoot (r j) = D.twistExponentOfRoot (r l) → r j = r l) →
      slotPairing hc f (fun j ↦ if (j : ℕ) < i then some (m (r j)) else none) ∈
        habiroSeries.range by
    simpa [hf, hval] using key 0 n.zero_le (fun _ ↦ 0) (by simp) (by simp)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro r hr hinj
    simp only [Fin.is_lt, if_true]
    let S := {s // s ∈ Finset.univ.image r}
    have : Fintype S := Finset.Subtype.fintype _
    have hS : ∀ s : S, ∃ j, r j = s.1 := fun s ↦ by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 s.2
      exact ⟨j, hj⟩
    have hl : ∀ s : S, D.weightLattice.rootHom s.1 = fun i ↦ (m s.1 i : ℤ) := fun s ↦ by
      obtain ⟨j, hj⟩ := hS s
      exact hj ▸ hr j j.2
    exact h.isFiniteType.tensorPairing_rootTrace_mem_range_habiroSeries h
      (fun s : S ↦ Λ (m s.1)) hl (fun s s' e ↦ Subtype.ext <| by
        obtain ⟨j, hj⟩ := hS s
        obtain ⟨l, hl'⟩ := hS s'
        rw [← hj, ← hl']
        exact hinj j l j.2 l.2 (by rw [hj, hl']; exact e))
      (fun s : S ↦ top (m s.1)) (fun s ↦ (hΛ _).2.1) (fun s ↦ (hΛ _).1) hn T hc hsum
      (fun j ↦ ⟨r j, Finset.mem_image_of_mem r (Finset.mem_univ j)⟩) (hrange fun j ↦ some (m (r j)))
  | of_succ i hi ih =>
    intro r hr hinj
    set i' : Fin n := ⟨i, hi⟩ with hi'
    set a : Fin n → Option (I → ℕ) := fun j ↦ if (j : ℕ) < i then some (m (r j)) else none
    set F : Fin n → PBWIndex w → PowerSeries ℂ := fun j ↦ f j (a j) with hF
    have hai : a i' = none := by simp [a, hi']
    obtain ⟨y, hymem, hy⟩ := h.exists_partialEvaluation hc F i'
    set P := partialPairing hc F i'
    have hP : IsAdicNull (X : PowerSeries ℂ) P := isAdicNull_partialPairing hc F i'
    set e₁ : (Fin 1 → PBWIndex w) ≃ PBWIndex w := Equiv.funUnique (Fin 1) (PBWIndex w)
    have hyc : HasAdicSum (X : PowerSeries ℂ)
        (fun J ↦ P (e₁ J) • coreTensorBasis D d w h J) y := by
      convert hy.comp_equiv e₁ using 2 with J
      simp only [Function.comp_apply]
      congr 2
      exact funext fun l ↦ congrArg J (Subsingleton.elim l 0)
    -- the twist value
    obtain ⟨τ, hτ⟩ := h.exists_twistFunctional (ε i')
    have hτW : τ ⟨y, hymem⟩ = slotPairing hc f a := by
      have hsy := h.hasAdicSum_apply τ hP (x := ⟨y, hymem⟩) hy
      simp only [smul_eq_mul, show ∀ p, τ (h.coreMonomial p) = t (ε i') p from fun p ↦
        (hτ (h.coreMonomial p)).unique h.isTopologicalBasis h.isUnit_det (ht (ε i') p)] at hsy
      refine (hsy.unique series_eq_zero (hasAdicSum_tensorPairing_update hc F i' _)).trans ?_
      rw [show t (ε i') = F i' by simp [hF, hf, hai, slotTable], Function.update_eq_self]
    obtain ⟨y', hy'mem, hy'⟩ := h.exists_hasAdicSum_partialPairing_mem hx hc hsum i' (f := F)
      (fun j _ ↦ hint j (a j)) fun j _ ↦ hlau j (a j)
    have hymix : y ∈ evenPlainMixedCompletion D d w 1 :=
      hasAdicSum_rootPower_unique hy' hy ▸ hy'mem
    rw [← hτW]
    refine h.twistFormValue_mem_range_habiroSeries
      hymix
      (h.commute_partialEvaluation hc hsum (fun j ↦ hinv j (a j)) i' hy
        (isAdjointFixed_rootUniversalInvariant h T))
      (fun N ↦ (hP N).preimage e₁.injective.injOn) hyc (hτ ⟨y, hymem⟩)
      (hτW ▸ hrange a)
      ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i).image fun j ↦
        D.twistExponentOfRoot (r j)) fun ρ l hρl hρA ↦ ?_
    have hml : m ρ = l := funext fun s ↦ by simp [m, hρl]
    set r' := Function.update r i' ρ
    have hlt : ∀ j : Fin n, (j : ℕ) < i + 1 → j = i' ∨ (j : ℕ) < i ∧ j ≠ i' := fun j hj ↦ by
      rcases eq_or_ne j i' with e | e
      · exact Or.inl e
      · refine Or.inr ⟨?_, e⟩
        rw [Ne, Fin.ext_iff] at e
        simp only [hi'] at e
        omega
    have hnew := ih r' (fun j hj ↦ by
      rcases hlt j hj with rfl | ⟨hj', hne⟩
      · simp [r', hml, hρl]
      · simp only [r', Function.update_of_ne hne]
        exact hr j hj') fun j l hj hl hjl ↦ by
      have hold : ∀ j : Fin n, (j : ℕ) < i →
          D.twistExponentOfRoot ρ ≠ D.twistExponentOfRoot (r j) :=
        fun j hj e ↦ hρA (Finset.mem_image.2 ⟨j, by simp [hj], e.symm⟩)
      rcases hlt j hj with rfl | ⟨hj', hne⟩ <;> rcases hlt l hl with rfl | ⟨hl', hne'⟩
      · rfl
      · simp only [r', Function.update_self, Function.update_of_ne hne'] at hjl
        exact absurd hjl (hold l hl')
      · simp only [r', Function.update_self, Function.update_of_ne hne] at hjl
        exact absurd hjl.symm (hold j hj')
      · simp only [r', Function.update_of_ne hne, Function.update_of_ne hne'] at hjl ⊢
        exact hinj j l hj' hl' hjl
    have ha' : (fun j : Fin n ↦ if (j : ℕ) < i + 1 then some (m (r' j)) else none) =
        Function.update a i' (some l) := funext fun j ↦ by
      rcases eq_or_ne j i' with rfl | hne
      · simp [r', hi', hml]
      · have hne' : (j : ℕ) ≠ i := fun e ↦ hne (Fin.ext e)
        simp only [r', a, Function.update_of_ne hne,
          show (j : ℕ) < i + 1 ↔ (j : ℕ) < i by omega]
    rw [ha'] at hnew
    -- the trace
    have htrace : (Λ l).toMatrixRep.rootTrace w y =
        slotPairing hc f (Function.update a i' (some l)) := by
      have hsy := hy.map ((Λ l).toMatrixRep.rootTrace w)
      simp only [map_smul, smul_eq_mul] at hsy
      refine (hsy.unique series_eq_zero (hasAdicSum_tensorPairing_update hc F i' (tr l))).trans ?_
      refine congrArg (tensorPairing hc) (funext fun j ↦ ?_)
      rw [Function.apply_update (fun j ↦ f j) a i' (some l) j]
      rfl
    rw [← htrace, h.rootTrace_of_commute (hΛ l).1 (fun N ↦ (hP N).preimage e₁.injective.injOn) hyc
      (h.commute_partialEvaluation hc hsum (fun j ↦ hinv j (a j)) i' hy
        (isAdjointFixed_rootUniversalInvariant h T)),
      LatticeRep.rootTrace_one_eq_parameterHom h l (hΛ l).2.2, mul_comm] at hnew
    exact hnew

end FormalQuantumGroup.IsStandardData

end Canon

end
