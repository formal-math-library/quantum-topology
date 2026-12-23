/-
The numbers of summands under the moves.
-/
import Canon.Lemmas.HandleCalculus.CCC.AlgebraStabilisingContraction
import Canon.Lemmas.HandleCalculus.DiagramMoves
import Canon.Trisection.Proofs.Loose.Diagram
import Canon.Trisection.Proofs.Move.Determined
import Canon.Trisection.Proofs.Move.Slide
import Canon.Trisection.Proofs.Move.Stabilisation
import Canon.Trisection.Proofs.Move.Stabilising

/-!
# The numbers of summands of diagrams related by moves

Diffeomorphisms, isotopies and handle slides keep the three numbers of summands, and a
stabilisation adds one to each.

## Main results

* `HandleCalculus.k_eq_of_isDiffeomorphic`, `HandleCalculus.k_eq_of_isIsotopic`,
  `HandleCalculus.k_eq_of_isHandleSlide`.
* `HandleCalculus.k_eq_add_one_of_isStabilisation`.
-/

open Set Function Module Coalgebra WithConv

noncomputable section

namespace HandleCalculus

variable {T T' : Trisection.Diagram}

/-- Equal contractions with all sign pairs give equal numbers of summands. -/
theorem k_eq_of_contraction_signPair {D : Trisection.Code T.genus} {D' : Trisection.Code T'.genus}
    (hg : T'.genus = T.genus) (hD : Trisection.IsCode T D) (hD' : Trisection.IsCode T' D')
    (h : ∀ c, D.stateSum (characterPairing (pairChar c 0)) (characterPairing (pairChar c 1))
      (characterPairing (pairChar c 2)) signIntegral signIntegral signIntegral =
      D'.stateSum (characterPairing (pairChar c 0)) (characterPairing (pairChar c 1))
      (characterPairing (pairChar c 2)) signIntegral signIntegral signIntegral) :
    T'.k = T.k := by
  funext c
  have h' := h c
  rw [contraction_signPair_eq T hD c, contraction_signPair_eq T' hD' c, hg,
    mul_right_inj' (inv_ne_zero (pow_ne_zero _ two_ne_zero))] at h'
  exact_mod_cast (Nat.pow_right_injective (le_refl 2)
    (by exact_mod_cast h' : 2 ^ T.k c = 2 ^ T'.k c)).symm

/-- Diffeomorphic diagrams have the same numbers of summands. -/
theorem k_eq_of_isDiffeomorphic (h : Trisection.IsDiffeomorphic T T') : T'.k = T.k := by
  obtain ⟨D, hD⟩ := exists_isCode T
  obtain ⟨D', hD'⟩ := exists_isCode T'
  exact k_eq_of_contraction_signPair (DiagramMoves.genus_eq_of_isDiffeomorphic h).symm hD hD'
    fun c => contraction_eq_of_isDiffeomorphic (isBracketInput_signPair c) h hD hD'

/-- Isotopic diagrams have the same numbers of summands. -/
theorem k_eq_of_isIsotopic (h : Trisection.IsIsotopic T T') : T'.k = T.k := by
  obtain ⟨D, hD⟩ := exists_isCode T
  obtain ⟨D', hD'⟩ := exists_isCode T'
  exact k_eq_of_contraction_signPair (DiagramMoves.genus_eq_of_isIsotopic h).symm hD hD'
    fun c => contraction_eq_of_isIsotopic (isBracketInput_signPair c) h hD hD'

/-- The half of the sum of the group has counit one. -/
theorem counit_signIntegral : counit (R := ℂ) signIntegral = 1 := by
  rw [signIntegral, map_smul, Hopf.counit_groupSum]
  norm_num

/-- A diagram with a handle slid has the same numbers of summands. -/
theorem k_eq_of_isHandleSlide (h : Trisection.IsHandleSlide T T') : T'.k = T.k := by
  obtain ⟨D, hD⟩ := exists_isCode T
  obtain ⟨D', hD'⟩ := exists_isCode T'
  refine k_eq_of_contraction_signPair (DiagramMoves.genus_eq_of_isHandleSlide h).symm hD hD'
    fun c => contraction_eq_of_isHandleSlide (isBracketInput_signPair c) (fun d => ?_) h hD hD'
  rw [colourFactor_integral counit_signIntegral counit_signIntegral counit_signIntegral d]
  exact one_ne_zero

/-- The product of two forms at the half of the sum of the group. -/
theorem convMul_signIntegral (f g : MonoidAlgebra ℂ SignGroup →ₗ[ℂ] ℂ) :
    (toConv f * toConv g) signIntegral =
      (2 : ℂ)⁻¹ * ∑ h : SignGroup,
        f (MonoidAlgebra.single h 1) * g (MonoidAlgebra.single h 1) := by
  rw [signIntegral, map_smul, Hopf.groupSum, map_sum, smul_eq_mul]
  simp

/-- The sum over the group with two elements. -/
theorem sum_signGroup (f : SignGroup → ℂ) :
    ∑ h, f h = f 1 + f (Multiplicative.ofAdd 1) := by
  rw [show (Finset.univ : Finset SignGroup) = {1, Multiplicative.ofAdd 1} from by decide,
    Finset.sum_pair (by decide)]

/-- The contraction of the stabilising datum with the sign on one pair is `1 / 4`. -/
theorem stabilising_signPair (c : Fin 3) :
    Trisection.Code.stabilising.stateSum (characterPairing (pairChar c 0))
        (characterPairing (pairChar c 1)) (characterPairing (pairChar c 2)) signIntegral
        signIntegral signIntegral = (4 : ℂ)⁻¹ := by
  have hchar : signAddChar 1 = -1 := by
    rw [signAddChar, AddChar.zmodChar_apply, ZMod.val_one, pow_one]
  have hS : HopfAlgebra.antipode ℂ signIntegral = signIntegral := by
    rw [signIntegral, map_smul, Hopf.groupSum, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    simp only [MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id, LinearMap.id_apply]
    rw [show g⁻¹ = g by revert g; decide]
  rw [stabilising_contraction_eq, hS, convMul_signIntegral, convMul_signIntegral,
    convMul_signIntegral]
  simp only [signIntegral, map_smul, Hopf.groupSum, map_sum, sum_signGroup, LinearMap.smul_apply,
    smul_eq_mul]
  fin_cases c <;>
    simp [pairChar, signChar, hchar, sum_signGroup, characterPairing_single] <;> norm_num

/-- A stabilisation adds one to each number of summands. -/
theorem k_eq_add_one_of_isStabilisation (h : Trisection.IsStabilisation T T') (c : Fin 3) :
    T'.k c = T.k c + 1 ∧ T'.genus = T.genus + 3 := by
  obtain ⟨D, hD⟩ := exists_isCode T
  obtain ⟨D', hD'⟩ := exists_isCode T'
  have hg : T'.genus = T.genus + 3 := DiagramMoves.genus_eq_of_isStabilisation h
  obtain ⟨T₀, D₀, hT₀, hD₀, hmul⟩ :=
    contraction_eq_mul_of_isStabilisation (isBracketInput_signPair c) h hD hD'
  rw [contraction_eq_stabilising (isBracketInput_signPair c) hT₀ hD₀, stabilising_signPair,
    contraction_signPair_eq T hD c, contraction_signPair_eq T' hD' c, hg] at hmul
  refine ⟨Nat.pow_right_injective (le_refl 2) ?_, hg⟩
  have h2 : (2 : ℂ) ^ T'.k c = 2 ^ (T.k c + 1) := by
    rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ two_ne_zero)] at hmul
    rw [hmul, pow_add, pow_succ]
    field_simp
    ring
  exact_mod_cast h2

end HandleCalculus

end
