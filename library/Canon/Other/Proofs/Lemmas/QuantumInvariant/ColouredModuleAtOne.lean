import Canon.Other.Proofs.Lemmas.QuantumGroup.ParameterOne
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModule
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PermutationTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SignedPermutationTrace

/-!
# Coloured invariants at parameter one

At parameter one the R-matrix and the pivotal element are one, so a coloured number is the product
of the dimensions of the colours of the components. With another root `s` the R-matrix is the
Cartan part, which can make some colours odd.
-/

noncomputable section

open TensorProduct Module

namespace Canon.LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]
  {J : Type*} [Fintype J] {U : J → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module k (U j)]
  [∀ j, Module (LusztigSpecialisation D (1 : kˣ)) (U j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D (1 : kˣ)) (U j)] [∀ j, FiniteDimensional k (U j)]
  {n : ℕ} {β : BraidGroup n} {colour : Fin n → J}

/-- At parameter one, where the Cartan part of the R-matrix is `-1` on two odd colours and `1`
otherwise, the coloured number is the product of the dimensions of the components, negated for
every odd colour on an even number of strands. -/
lemma isColouredInvariant_signed_iff {s : kˣ} (odd : J → Prop) [DecidablePred odd] [DecidableEq J]
    (hs : s ^ D.weightDenominator = 1)
    (hc : ∀ i j μ ν, weightSpace D (1 : kˣ) (U i) μ ≠ ⊥ → weightSpace D (1 : kˣ) (U j) ν ≠ ⊥ →
      ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k) = if odd i ∧ odd j then -1 else 1)
    (hU : ∀ j, IsTypeOne D (1 : kˣ) (U j))
    (hcomp : ∀ p, colour (BraidGroup.toPerm β p) = colour p) (hsurj : Function.Surjective colour)
    (hcycle : ∀ p q, colour p = colour q → (BraidGroup.toPerm β).SameCycle p q)
    (hD : D.IsFiniteType) (hlongest : ∃ word : List I, D.IsLongestWord word) (x : k) :
    IsColouredInvariant D (1 : kˣ) s U β colour x ↔
      x = ∏ j, (if odd j then (-1) ^ ((Finset.univ.filter fun p => colour p = j).card - 1) else 1) *
        (finrank k (U j) : k) := by
  have hP : ∀ j, colouredPivot D (1 : kˣ) U j = LinearMap.single k U j ∘ₗ LinearMap.proj j :=
    fun j => LinearMap.ext fun v => by
      rw [colouredPivot_apply, pivotalElement_smul_one (hU j)]
      simp
  have hrep : ∀ i : Fin (n - 1),
      ((((signedPermutation k U odd n).comp BraidGroup.toPerm) (BraidGroup.σ i) :
          (Module.End k (⨂[k] _ : Fin n, ∀ j, U j))ˣ) : Module.End k (⨂[k] _ : Fin n, ∀ j, U j)) =
        pairMap ((TensorProduct.comm k (∀ j, U j) (∀ j, U j)).toLinearMap ∘ₗ
          piRMatrix fun i j => (if odd i ∧ odd j then (-1 : k) else 1) • LinearMap.id)
          (EnhancedYangBaxterOperator.left_ne_right i) := fun i => by
    rw [MonoidHom.comp_apply, BraidGroup.toPerm_σ,
      signedPermutation_swap odd (EnhancedYangBaxterOperator.left_ne_right i) rfl]
  have hval := trace_signedPermutation_mul_projection (k := k) (U := U) odd
    (BraidGroup.toPerm β) colour hcomp hsurj hcycle
  constructor
  · intro h
    obtain ⟨-, -, -, -, word, R, ρ, hRa, hρ, rfl⟩ := h.exists_eq_trace
    obtain ⟨-, hw, -, -, -⟩ := id hRa
    obtain rfl := IsRMatrixAction.unique hRa (isRMatrixAction_piRMatrix hs hw fun i j =>
      isRMatrixAction_one (hU i) (hU j) hs hw (hc i j))
    obtain rfl : ρ = (signedPermutation k U odd n).comp BraidGroup.toPerm :=
      BraidGroup.hom_ext fun i => Units.ext ((hρ i).trans (hrep i).symm)
    simpa only [hP, MonoidHom.comp_apply] using hval
  · rintro rfl
    obtain ⟨word, hw⟩ := hlongest
    refine .of_trace ⟨hD, inferInstance, hU, hcomp, word, _, _, isRMatrixAction_piRMatrix hs hw fun i j =>
      isRMatrixAction_one (hU i) (hU j) hs hw (hc i j),
      hrep, ?_⟩
    simpa only [hP, MonoidHom.comp_apply] using hval.symm

/-- At parameter one the coloured number is the product of the dimensions of the components. -/
lemma isColouredInvariant_one_iff (hU : ∀ j, IsTypeOne D (1 : kˣ) (U j))
    (hcomp : ∀ p, colour (BraidGroup.toPerm β p) = colour p) (hsurj : Function.Surjective colour)
    (hcycle : ∀ p q, colour p = colour q → (BraidGroup.toPerm β).SameCycle p q) (x : k) :
    IsColouredInvariant D (1 : kˣ) (1 : kˣ) U β colour x ↔
      (D.IsFiniteType ∧ ∃ word : List I, D.IsLongestWord word) ∧
        x = ∏ j, (finrank k (U j) : k) := by
  classical
  have key := fun hD hlongest => isColouredInvariant_signed_iff (s := (1 : kˣ)) (fun _ => False)
    (one_pow _) (fun _ _ μ ν _ _ => by simp) hU hcomp hsurj hcycle hD hlongest x
  simp only [if_false, one_mul] at key
  refine ⟨fun h => ?_, fun h => (key h.1.1 h.1.2).2 h.2⟩
  obtain ⟨hD, -, -, -, word, R, ρ, hRa, -, -⟩ := h.exists_eq_trace
  obtain ⟨-, hw, -, -, -⟩ := hRa
  exact ⟨⟨hD, word, hw⟩, (key hD ⟨word, hw⟩).1 h⟩

end Canon.LusztigSpecialisation

end
