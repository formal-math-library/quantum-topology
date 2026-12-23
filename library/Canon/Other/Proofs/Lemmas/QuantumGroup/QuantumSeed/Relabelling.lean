import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Mutation

/-!
# Relabelled seeds

Two seeds, possibly over different rings, have relabelled matrices when a bijection of their
indices carries the mutable indices, the exchange matrix and the compatibility matrix of one to
those of the other. Mutation respects this, and in one skew field the frames agree once the
variables do.

## Main declarations

* `Canon.QuantumSeed.HaveRelabelledMatrices`;
* `Canon.QuantumSeed.M_mem_of_single`.
-/

namespace Canon.QuantumSeed

open Matrix

variable {ι ι' : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
  {ex : Finset ι} {ex' : Finset ι'}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {k' : Type*} [CommRing k'] {v' : k'ˣ} {F' : Type*} [DivisionRing F'] [Algebra k' F']

/-- The bijection `e` carries the mutable indices and both matrices of `S` to those of `S'`. -/
structure HaveRelabelledMatrices (e : ι ≃ ι') (S : QuantumSeed v F ex)
    (S' : QuantumSeed v' F' ex') : Prop where
  mem_iff : ∀ j, e j ∈ ex' ↔ j ∈ ex
  exchangeMatrix_eq : ∀ (j : ι) (l : ex) (h : e l ∈ ex'), S'.B (e j) ⟨e l, h⟩ = S.B j l
  compatibilityMatrix_eq : ∀ j l, S'.Λ (e j) (e l) = S.Λ j l

omit [Fintype ι] [Fintype ι'] in
lemma single_comp_symm (e : ι ≃ ι') (j : ι) (c : ℤ) :
    (Pi.single j c : ι → ℤ) ∘ e.symm = Pi.single (e j) c := by
  ext x
  simp [Pi.single_apply, Equiv.symm_apply_eq]

namespace HaveRelabelledMatrices

variable {e : ι ≃ ι'} {S : QuantumSeed v F ex} {S' : QuantumSeed v' F' ex'}
  (h : HaveRelabelledMatrices e S S')
include h

lemma pairing_eq (α β : ι → ℤ) : S'.pairing (α ∘ e.symm) (β ∘ e.symm) = S.pairing α β := by
  simp only [pairing, dotProduct, mulVec]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e.sum_comp]
  simp [h.compatibilityMatrix_eq]

lemma exchangePos_eq (i : ex) (hi : e i ∈ ex') :
    S'.exchangePos ⟨e i, hi⟩ = S.exchangePos i ∘ e.symm := by
  ext x
  obtain ⟨j, rfl⟩ := e.surjective x
  simp [exchangePos, h.exchangeMatrix_eq, Pi.single_apply]

lemma exchangeNeg_eq (i : ex) (hi : e i ∈ ex') :
    S'.exchangeNeg ⟨e i, hi⟩ = S.exchangeNeg i ∘ e.symm := by
  ext x
  obtain ⟨j, rfl⟩ := e.surjective x
  simp [exchangeNeg, h.exchangeMatrix_eq, Pi.single_apply]

lemma exchangeMap_eq (i : ex) (hi : e i ∈ ex') (γ : ι → ℤ) :
    S'.exchangeMap ⟨e i, hi⟩ (γ ∘ e.symm) = S.exchangeMap i γ ∘ e.symm := by
  ext x
  obtain ⟨j, rfl⟩ := e.surjective x
  simp [exchangeMap_def, h.exchangeNeg_eq i hi, Pi.single_apply]

/-- Mutations at corresponding indices have relabelled matrices. -/
lemma mutate (i : ex) (hi : e i ∈ ex') :
    HaveRelabelledMatrices e (S.mutate i) (S'.mutate ⟨e i, hi⟩) where
  mem_iff := h.mem_iff
  exchangeMatrix_eq j l hl := by
    change mutateExchangeMatrix S'.B ⟨e i, hi⟩ (e j) ⟨e l, hl⟩ = mutateExchangeMatrix S.B i j l
    have h1 : (⟨e l, hl⟩ : ex') = ⟨e i, hi⟩ ↔ l = i :=
      ⟨fun H => Subtype.ext (e.injective (congrArg Subtype.val H)), fun H => by subst H; rfl⟩
    simp only [mutateExchangeMatrix, e.injective.eq_iff, h1, h.exchangeMatrix_eq]
  compatibilityMatrix_eq j l := by
    change S'.mutatedMatrix ⟨e i, hi⟩ (e j) (e l) = S.mutatedMatrix i j l
    rw [mutatedMatrix_apply, mutatedMatrix_apply, ← single_comp_symm, ← single_comp_symm,
      h.exchangeMap_eq, h.exchangeMap_eq, h.pairing_eq]

end HaveRelabelledMatrices

/-- In one skew field, seeds with relabelled matrices and the same variables have the same
monomials. -/
lemma HaveRelabelledMatrices.M_eq
    {e : ι ≃ ι'} {S : QuantumSeed v F ex} {S' : QuantumSeed v F ex'}
    (h : HaveRelabelledMatrices e S S')
    (hM : ∀ j, S'.M (Pi.single (e j) 1) = S.M (Pi.single j 1)) (α : ι → ℤ) :
    S'.M (α ∘ e.symm) = S.M α := by
  have add : ∀ a b, S'.M (a ∘ e.symm) = S.M a → S'.M (b ∘ e.symm) = S.M b →
      S'.M ((a + b) ∘ e.symm) = S.M (a + b) := fun a b ha hb => by
    rw [show (a + b) ∘ e.symm = a ∘ e.symm + b ∘ e.symm from rfl, M_add, M_add, h.pairing_eq, ha,
      hb]
  rw [pi_eq_sum_univ' α]
  refine Finset.sum_induction _ (fun a => S'.M (a ∘ e.symm) = S.M a) add ?_ fun j _ => ?_
  · rw [show (0 : ι → ℤ) ∘ e.symm = 0 from rfl, M_zero, M_zero]
  · show S'.M ((α j • Pi.single j 1) ∘ e.symm) = _
    rw [show (α j • Pi.single j 1) ∘ e.symm = α j • ((Pi.single j 1 : ι → ℤ) ∘ e.symm) from rfl,
      single_comp_symm, M_zsmul, M_zsmul, hM]

/-- A subalgebra with the variables and the inverses of the frozen ones has the monomials whose
exponents are non-negative at the mutable indices. -/
lemma M_mem_of_single (S : QuantumSeed v F ex) (A : Subalgebra k F)
    (h : ∀ j, S.M (Pi.single j 1) ∈ A) (h' : ∀ j ∉ ex, (S.M (Pi.single j 1))⁻¹ ∈ A) {α : ι → ℤ}
    (hα : ∀ j ∈ ex, 0 ≤ α j) : S.M α ∈ A := by
  rw [pi_eq_sum_univ' α]
  refine Finset.sum_induction _ (fun a => S.M a ∈ A) (fun a b ha hb => ?_) ?_ fun j _ => ?_
  · rw [M_add]
    exact A.smul_mem (A.mul_mem ha hb) _
  · rw [M_zero]
    exact A.one_mem
  · show S.M (α j • Pi.single j 1) ∈ A
    rw [M_zsmul]
    cases e : α j with
    | ofNat n => simpa using pow_mem (h j) n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      exact pow_mem (h' j fun hj => absurd (hα j hj) (by omega)) _

end Canon.QuantumSeed
