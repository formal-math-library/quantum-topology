import Canon.Other.Proofs.Lemmas.Knot.BottomTangle.SerpentineCrossings
import Canon.Other.Proofs.Lemmas.Knot.BottomTangle.SerpentineReplacement
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.LegCore
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.BaseValue
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.BorromeanBead
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.PlatMembership
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.PlatInvariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LinkInvariance.TwistLinkInvariance

/-!
# The universal invariants of serpentines with zero linking matrix

The universal invariant of a serpentine with zero linking matrix is the plat of a pure braid whose
alternating crossing counts between the blocks vanish, so it lies in the completion of the plain
core that keeps track of the mixed form. As the twist value only depends on the framed closures,
what holds of the values at serpentines holds at every bottom tangle with zero linking matrix.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Theorem 7.3 and Section 8.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.serpentine_mem_mixedCompletion`: the serpentines.
* `Canon.FormalQuantumGroup.IsStandardData.exists_isTwistTensorValue_mem_of_serpentine`: the
  reduction to serpentines.
* `Canon.FormalQuantumGroup.IsStandardData.isTwistTensorValue_rootUniversalInvariant_one`: the
  value without components is `1`.
* `Canon.FormalQuantumGroup.IsStandardData.exists_serpentine_isTwistTensorValue`: every
  presentation has a serpentine presentation with the same value.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.BottomTangleDiagram

open FormalQuantumGroup (positionBlock)

variable {n : ℕ} {k : Fin n → ℕ} {P : BraidWord (2 * ∑ i, (k i + 1))}
  {hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _}

/-- The braid of a serpentine with zero linking matrix, read on its pairs of strands, has
vanishing alternating counts between the blocks. -/
theorem HasZeroLinkingMatrix.sum_crossingCount_positionBlock
    (hT : (serpentine k P hP).HasZeroLinkingMatrix) (i j : Fin n) :
    (∑ x : Fin ((∑ i, (k i + 1)) * 2) × Fin ((∑ i, (k i + 1)) * 2),
      if x.1 < x.2 ∧ positionBlock (blockIndex k) x.1 = i ∧
          positionBlock (blockIndex k) x.2 = j then
        (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) * BraidGroup.crossingCount (BraidGroup.ofWord
          (n := (∑ i, (k i + 1)) * 2) (P.map (Prod.map (Fin.cast (congrArg (· - 1)
            (mul_comm 2 (∑ i, (k i + 1))))) _root_.id))) id s(x.1, x.2) else 0) = 0 := by
  have key : ∀ {N : ℕ} (e : 2 * ∑ i, (k i + 1) = N) (f : Fin N → Fin n),
      (∀ x, f x = blockIndex k ⟨x / 2, by omega⟩) →
      (∑ x : Fin N × Fin N, if x.1 < x.2 ∧ f x.1 = i ∧ f x.2 = j then
        (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) * BraidGroup.crossingCount (BraidGroup.ofWord (n := N)
          (P.map (Prod.map (Fin.cast (congrArg (· - 1) e)) _root_.id))) id s(x.1, x.2)
        else 0) = 0 := by
    intro N e
    subst e
    intro f hf
    simpa using hT.sum_crossingCount_serpentine hf i j
  exact key (mul_comm 2 _) _ fun x ↦ rfl

end Canon.BottomTangleDiagram

namespace Canon.FormalQuantumGroup.IsStandardData

open BottomTangleDiagram

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w)

include h in
/-- **Reduction to serpentines.** When the twist values at the serpentines with zero linking
matrix lie in a set, so do those at all bottom tangles with zero linking matrix. -/
theorem exists_isTwistTensorValue_mem_of_serpentine [Nonempty I] {n : ℕ}
    {R : Set (PowerSeries ℂ)} {ε : Fin n → ℤˣ}
    (hser : ∀ (k : Fin n → ℕ) (P : BraidWord (2 * ∑ i, (k i + 1)))
      (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _),
      (serpentine k P hP).HasZeroLinkingMatrix → ∃ z ∈ R,
        IsTwistTensorValue D d w ε (rootUniversalInvariant D d w h (serpentine k P hP)) z)
    {T : BottomTangleDiagram n} (hT : T.HasZeroLinkingMatrix) :
    ∃ z ∈ R, IsTwistTensorValue D d w ε (rootUniversalInvariant D d w h T) z := by
  obtain ⟨k, P, hP, hS, hF⟩ := hT.exists_serpentine_representsFramed
  obtain ⟨z', hz'R, hz'⟩ := hser k P hP hS
  obtain ⟨z, hz, -⟩ :=
    h.existsUnique_isTwistTensorValue ε (h.rootUniversalInvariant_mem_coreTensorPower T hT)
  exact ⟨z, hz.eq_of_forall_representsFramed h (Equiv.refl _) hF (fun _ ↦ rfl) hz' ▸ hz'R, hz⟩

include h in
/-- A presentation of a framed link has a serpentine presentation with the same signs and the same
twist value. -/
theorem exists_serpentine_isTwistTensorValue [Nonempty I] {n : ℕ} {T : BottomTangleDiagram n}
    {ε : Fin n → ℤˣ} {L : SpatialFramedLink}
    (hT : T.IsFramedPresentation (fun i ↦ (ε i : ℤ)) L) {z : PowerSeries ℂ}
    (hz : IsTwistTensorValue D d w ε (rootUniversalInvariant D d w h T) z) :
    ∃ (k : Fin n → ℕ) (P : BraidWord (2 * ∑ i, (k i + 1)))
      (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _),
      (serpentine k P hP).IsFramedPresentation (fun i ↦ (ε i : ℤ)) L ∧
        IsTwistTensorValue D d w ε (rootUniversalInvariant D d w h (serpentine k P hP)) z := by
  obtain ⟨k, P, hP, hS, hF⟩ := hT.exists_serpentine
  obtain ⟨z', hz', -⟩ := h.existsUnique_isTwistTensorValue ε
    (h.rootUniversalInvariant_mem_coreTensorPower (serpentine k P hP) hS.2.1)
  exact ⟨k, P, hP, hS, hz.eq_of_forall_representsFramed h (Equiv.refl _) hF (fun _ ↦ rfl) hz' ▸ hz'⟩

include h in
/-- The twist value of the empty product of legs is `1`. -/
theorem isTwistTensorValue_one (ε : Fin 0 → ℤˣ) :
    IsTwistTensorValue D d w ε (1 : RootPower D.a d 0) 1 := by
  refine ⟨h, fun _ ↦ 1, fun i ↦ i.elim0, fun N ↦ Set.toFinite _,
    fun N ↦ ⟨Finset.univ, fun s hs ↦ ⟨0, ?_⟩⟩, fun i ↦ i.elim0,
    fun N ↦ ⟨Finset.univ, fun s hs ↦ ⟨0, ?_⟩⟩⟩
  · simp [Finset.univ_subset_iff.1 hs, coreTensorBasis]
  · simp [Finset.univ_subset_iff.1 hs]

/-- The twist value of a bottom tangle without components is `1`. -/
theorem isTwistTensorValue_rootUniversalInvariant_one [Nonempty I] {T : BottomTangleDiagram 0}
    (hT : T.HasZeroLinkingMatrix) (ε : Fin 0 → ℤˣ) :
    IsTwistTensorValue D d w ε (rootUniversalInvariant D d w h T) 1 := by
  obtain ⟨z, rfl, hz⟩ := h.exists_isTwistTensorValue_mem_of_serpentine (R := {1}) (ε := ε)
    (fun k P hP _ ↦ ⟨1, rfl, by
      have e : P = [] := List.eq_nil_iff_forall_not_mem.2 fun l _ ↦ by
        have := l.1.2
        simp at this
      rw [rootUniversalInvariant_serpentine h k P hP]
      subst e
      simp only [List.map_nil, BraidGroup.ofWord_nil, braidValue_one, Units.val_one, capPairs]
      simp [blockMerge_one]
      exact h.isTwistTensorValue_one ε⟩) hT
  exact hz

include h in
/-- The universal invariant of a serpentine with zero linking matrix lies in the completion of the
plain core that keeps track of the mixed form. -/
theorem serpentine_mem_mixedCompletion {n : ℕ} {k : Fin n → ℕ}
    {P : BraidWord (2 * ∑ i, (k i + 1))} {hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _}
    (hT : (serpentine k P hP).HasZeroLinkingMatrix) :
    rootUniversalInvariant D d w h (serpentine k P hP) ∈ evenPlainMixedCompletion D d w n := by
  rw [rootUniversalInvariant_serpentine h k P hP]
  obtain ⟨h3, h3'⟩ := h.borromeanBead_mem_evenMixedCompletion
  exact h.platValue_mem_mixedCompletion (h.braidValue_commutator_sq_mem h3 h3').1
    (h.braidValue_commutator_sq_mem h3 h3').2 (blockIndex k)
    (fun i j l hij hjl hil ↦
      le_antisymm ((monotone_blockIndex k hjl).trans hil.ge) (monotone_blockIndex k hij))
    ⟨_, MonoidHom.mem_ker.2 (BraidGroup.toPerm_ofWord_cast (mul_comm 2 _) P hP)⟩
    hT.sum_crossingCount_positionBlock

end Canon.FormalQuantumGroup.IsStandardData

end
