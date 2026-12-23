import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Relabelling
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.ChamberTransfer

/-!
# Pointed expansions in relabelled seeds

When a bijection `e` of indices carries the matrices of a seed to those of another, it carries
degrees, exponents and pairings, and with them the key inequalities on a support. If also the two
seeds lie in one skew field and have the same variables, it carries pointed expansions.

## Main results

* `Canon.QuantumSeed.HaveRelabelledMatrices.isPointedExpansion`
* `Canon.QuantumSeed.HaveRelabelledMatrices.isKeySupport`
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.QuantumSeed.HaveRelabelledMatrices

open Matrix

variable {ι ι' : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
  {ex : Finset ι} {ex' : Finset ι'}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {k' : Type*} [CommRing k'] {v' : k'ˣ} {F' : Type*} [DivisionRing F'] [Algebra k' F']
  {e : ι ≃ ι'} {S : QuantumSeed v F ex} {S' : QuantumSeed v' F' ex'}
  (h : HaveRelabelledMatrices e S S')
include h

/-- The degrees of a relabelled seed. -/
def degreeEquiv : (ex →₀ ℕ) ≃ (ex' →₀ ℕ) :=
  Finsupp.equivCongrLeft (M := ℕ) (e.subtypeEquiv fun j => (h.mem_iff j).symm)

lemma degreeEquiv_apply (n : ex →₀ ℕ) (j : ex') :
    h.degreeEquiv n j = n ((e.subtypeEquiv fun j => (h.mem_iff j).symm).symm j) :=
  rfl

lemma degreeEquiv_zero : h.degreeEquiv 0 = 0 := by
  ext; simp [degreeEquiv_apply]

lemma degreeEquiv_le_iff {n n' : ex →₀ ℕ} : h.degreeEquiv n ≤ h.degreeEquiv n' ↔ n ≤ n' := by
  simp only [Finsupp.le_def, degreeEquiv_apply]
  exact (Equiv.forall_congr_right (e.subtypeEquiv fun j => (h.mem_iff j).symm).symm
    (q := fun j => n j ≤ n' j))

/-- Exponents are relabelled. -/
lemma seriesExponent_eq (n : ex →₀ ℕ) :
    seriesExponent S'.B (h.degreeEquiv n) = seriesExponent S.B n ∘ e.symm := by
  ext x
  obtain ⟨j, rfl⟩ := e.surjective x
  simp only [seriesExponent, mulVec, dotProduct, Function.comp_apply, Equiv.symm_apply_apply]
  rw [← (e.subtypeEquiv fun j => (h.mem_iff j).symm).sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [degreeEquiv_apply, Equiv.symm_apply_apply]
  exact congrArg (· * (n l : ℤ)) (h.exchangeMatrix_eq j l ((h.mem_iff _).2 l.2))

/-- Pairings are relabelled. -/
lemma seriesPairing_eq (n : ex →₀ ℕ) (x : ι → ℤ) :
    seriesPairing S'.B S'.Λ (h.degreeEquiv n) (x ∘ e.symm) = seriesPairing S.B S.Λ n x := by
  show S'.pairing _ _ = S.pairing _ _
  rw [h.seriesExponent_eq, h.pairing_eq]

/-- The key inequalities are relabelled, with their witnesses. -/
theorem isKeySupport {R : Type*} [Zero R] {m : ι → ℤ} {P : (ex →₀ ℕ) → R} {N : Set (ex →₀ ℕ)}
    (hP : S.IsKeySupport m P N) :
    S'.IsKeySupport (m ∘ e.symm) (P ∘ h.degreeEquiv.symm) (h.degreeEquiv '' N) := by
  have hadd : ∀ n, m ∘ e.symm + seriesExponent S'.B (h.degreeEquiv n) =
      (m + seriesExponent S.B n) ∘ e.symm := fun n => by rw [h.seriesExponent_eq]; rfl
  refine ⟨?_, fun n hn => ?_, fun n hn0 hn => ?_⟩
  · rw [Function.comp_apply, ← h.degreeEquiv_zero, Equiv.symm_apply_apply]
    exact hP.apply_zero_ne
  · obtain ⟨n, rfl⟩ := h.degreeEquiv.surjective n
    rw [Function.comp_apply, Equiv.symm_apply_apply] at hn
    rw [h.seriesPairing_eq]
    exact hP.pairing_le n hn
  · obtain ⟨n, rfl⟩ := h.degreeEquiv.surjective n
    rw [Function.comp_apply, Equiv.symm_apply_apply] at hn
    obtain ⟨κ, hle, hκ, hlt⟩ :=
      hP.exists_below n (fun h0 => hn0 (by rw [h0, h.degreeEquiv_zero])) hn
    refine ⟨_, (h.degreeEquiv_le_iff).2 hle, Set.mem_image_of_mem _ hκ, ?_⟩
    rwa [hadd, h.seriesPairing_eq, h.seriesPairing_eq]

omit h in
/-- In one skew field, pointed expansions are relabelled. -/
theorem isPointedExpansion {S' : QuantumSeed v F ex'} (h : HaveRelabelledMatrices e S S')
    (hM : ∀ j, S'.M (Pi.single (e j) 1) = S.M (Pi.single j 1)) {m : ι → ℤ}
    {P : (ex →₀ ℕ) → ℤ[T;T⁻¹]} {f : F} (hP : S.IsPointedExpansion m P f) :
    S'.IsPointedExpansion (m ∘ e.symm) (P ∘ h.degreeEquiv.symm) f := by
  classical
  obtain ⟨h0, s, hs, rfl⟩ := hP
  refine ⟨?_, s.map h.degreeEquiv.toEmbedding, fun n hn => hs _ fun hn' => hn ?_, ?_⟩
  · rw [Function.comp_apply, ← h.degreeEquiv_zero, Equiv.symm_apply_apply]
    exact h0
  · exact Finset.mem_map.2 ⟨_, hn', Equiv.apply_symm_apply _ _⟩
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Equiv.toEmbedding_apply, Function.comp_apply, Equiv.symm_apply_apply,
      h.seriesExponent_eq, h.M_eq hM]

end Canon.QuantumSeed.HaveRelabelledMatrices
