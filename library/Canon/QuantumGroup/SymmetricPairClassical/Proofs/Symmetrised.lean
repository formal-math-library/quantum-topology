/-
The involution for symmetrisers that a diagram involution does not preserve.
-/
import Canon.QuantumGroup.SymmetricPairClassical.Proofs.Comparison
import Canon.QuantumGroup.SymmetricPairClassical.Proofs.InvolutionFixed
import Canon.Lemmas.QuantumGroup.SymmetricPair.CorootSum
import Canon.Lemmas.FurtherTheory.ClassicalLimit.Specialisation
import Canon.Lemmas.RootSystem.FiniteType

/-!
# The involution depends on the Cartan matrix only

For a diagram involution `τ` the symmetrisers `d + d ∘ τ` symmetrise the same Cartan matrix and
are preserved by `τ`.  Words, coroot sums and the Lie algebra of the two data are the same, so the
results about the involution `θ(X, τ)` hold for any symmetrisers.

* `QuantumGroup.CartanDatum.IsAdmissiblePair.existsUnique_involution_and_fixed_iff`: `θ` exists,
  is unique, and its fixed algebra is generated as expected.
-/

noncomputable section

namespace QuantumGroup.CartanDatum

open FurtherTheory (classicalRing classicalEval)
open FurtherTheory.ClassicalLimit FurtherTheory.ClassicalLimit.Uq

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} (C : CartanDatum I) {τ : Equiv.Perm I}

/-- The datum with the same Cartan matrix and the symmetrisers `d + d ∘ τ`. -/
def symmetrise (hτ : C.IsDiagramAutomorphism τ) : CartanDatum I where
  cartan := C.cartan
  d i := C.d i + C.d (τ i)
  cartan_diag := C.cartan_diag
  cartan_nonpos := C.cartan_nonpos
  d_pos i := Nat.add_pos_left (C.d_pos i) _
  symm i j := by
    have h1 := C.symm i j
    have h2 := C.symm (τ i) (τ j)
    rw [hτ.cartan_apply, hτ.cartan_apply] at h2
    push_cast
    linear_combination h1 + h2

variable [Fintype I] [DecidableEq I] (hτ : C.IsDiagramAutomorphism τ)

omit [DecidableEq I] in
/-- The symmetrised datum is of finite type with the given one. -/
theorem IsFiniteType.symmetrise (hC : C.IsFiniteType) : (C.symmetrise hτ).IsFiniteType := by
  intro β hβ
  have h1 := hC β hβ
  have hβ' : β ∘ τ.symm ≠ 0 := fun h => hβ (funext fun i => by
    simpa using congrFun h (τ i))
  have h2 := hC _ hβ'
  suffices h : (C.symmetrise hτ).rootNorm β = C.rootNorm β + C.rootNorm (β ∘ τ.symm) by
    rw [h]
    exact add_pos h1 h2
  have hre : C.rootNorm (β ∘ τ.symm) =
      ∑ i, β i * (C.d (τ i) * ∑ j, β j * C.cartan i j) := by
    simp only [rootNorm, form, toWeight_apply, Function.comp_apply]
    rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp τ (fun j => β (τ.symm j) * C.cartan (τ i) j)]
    simp [hτ.cartan_apply]
  rw [hre]
  simp only [rootNorm, form, toWeight_apply, CartanDatum.symmetrise, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- The coroot sums of words do not depend on the symmetrisers. -/
theorem corootSum_symmetrise (u : List I) (j : I) :
    (C.symmetrise hτ).corootSum u j = C.corootSum u j := by
  induction u generalizing j with
  | nil => rw [corootSum_nil, corootSum_nil]
  | cons i u ih =>
    rw [corootSum_cons, corootSum_cons, ih, ih]
    rfl

variable {X : Set I}

/-- An admissible pair is one of the symmetrised datum, whose symmetrisers it preserves. -/
theorem IsAdmissiblePair.symmetrise (h : C.IsAdmissiblePair X τ) :
    (C.symmetrise h.isDiagramAutomorphism).IsFormAdmissiblePair X τ where
  isDiagramAutomorphism := ⟨h.isDiagramAutomorphism.cartan_apply⟩
  involutive := h.involutive
  apply_mem_iff := h.apply_mem_iff
  exists_isLongestWordIn := h.exists_isLongestWordIn
  wordProd_single := h.wordProd_single
  even_corootSum w hw i hi hτi := by
    rw [corootSum_symmetrise]
    exact h.even_corootSum w hw i hi hτi
  d_apply i := by
    change C.d (τ i) + C.d (τ (τ i)) = C.d i + C.d (τ i)
    rw [h.involutive i, add_comm]

/-- The twisting characters of the two data are the same. -/
theorem isTwistingCharacter_symmetrise {s : I → ℂ} :
    (C.symmetrise hτ).IsTwistingCharacter X τ s ↔ C.IsTwistingCharacter X τ s :=
  and_congr
    ⟨fun h =>
      { isDiagramAutomorphism := ⟨h.isDiagramAutomorphism.cartan_apply⟩
        involutive := h.involutive
        apply_mem_iff := h.apply_mem_iff
        exists_isLongestWordIn := h.exists_isLongestWordIn
        wordProd_single := h.wordProd_single
        even_corootSum := fun w hw i hi hτi => by
          rw [← corootSum_symmetrise C hτ]
          exact h.even_corootSum w hw i hi hτi },
      fun h => h.symmetrise.toIsAdmissiblePair⟩
    (and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun i => by
      rw [corootSum_symmetrise]
      exact Iff.rfl)))

/-- The involution of an admissible pair exists and is unique, and its fixed algebra is generated
by the `e_j`, `f_j`, the fixed part of the Cartan subalgebra and the `f_i + θ f_i`, whatever the
symmetrisers are. -/
theorem IsAdmissiblePair.existsUnique_involution_and_fixed_iff (hC : C.IsFiniteType)
    (hadm : C.IsAdmissiblePair X τ) {s : I → ℂ} (hs : C.IsTwistingCharacter X τ s) :
    (∃! θ, C.IsSymmetricPairInvolution X τ s θ) ∧
      ∀ θ, C.IsSymmetricPairInvolution X τ s θ →
        ∀ x, θ x = x ↔ x ∈ LieSubalgebra.lieSpan ℂ (Matrix.ToLieAlgebra ℂ C.cartan)
          ({y | ∃ j ∈ X, y = C.serreGenerator (.E j) ∨ y = C.serreGenerator (.F j)} ∪
            {y | y ∈ Submodule.span ℂ (Set.range fun i => C.serreGenerator (.H i)) ∧ θ y = y} ∪
            {y | ∃ i ∉ X, y = C.serreGenerator (.F i) + θ (C.serreGenerator (.F i))}) := by
  let D := C.symmetrise hadm.isDiagramAutomorphism
  have hF : D.IsFormAdmissiblePair X τ := hadm.symmetrise
  have hD : D.IsFiniteType := hC.symmetrise C hadm.isDiagramAutomorphism
  obtain ⟨sp, hsp⟩ := Uq.exists_isQuotientSpecialisation (C := D) hD
  have hw := D.isLongestWordIn_longestWordOf hF.exists_isLongestWordIn
  have hsD : D.IsTwistingCharacter X τ s := (isTwistingCharacter_symmetrise C _).2 hs
  have hiff := fun θ => isSymmetricPairInvolution_iff (X := X) (τ := τ) (s := s) (θ := θ) hD
    hsp hF.d_apply
  have hsame : ∀ θ, C.IsSymmetricPairInvolution X τ s θ ↔
      D.IsSymmetricPairInvolution X τ s θ := fun θ =>
    ⟨fun h => ⟨hF.toIsAdmissiblePair, hsD, h.2.2⟩, fun h => ⟨hadm, hs, h.2.2⟩⟩
  refine ⟨?_, fun θ hθ => ?_⟩
  · obtain ⟨θ, hθ, huniq⟩ := existsUnique_isWordInvolution hD hsp hF hw hsD.2
    exact ⟨θ, (hsame θ).2 ((hiff θ).2 ⟨hF.toIsAdmissiblePair, hsD, hθ⟩),
      fun θ' h => huniq θ' ((hiff θ').1 ((hsame θ').1 h)).2.2⟩
  · exact ((hiff θ).1 ((hsame θ).1 hθ)).2.2.fixed_iff hD hsp hF hw hsD.2

end QuantumGroup.CartanDatum

end
