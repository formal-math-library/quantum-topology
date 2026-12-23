import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalModule
import Canon.Other.Proofs.QuantumGroup.RMatrixAction

/-!
# The R-matrix on the natural module of quantum `sl₂`

The divided root monomials of the one reflection and the four values of the R-matrix.
-/

noncomputable section

namespace Canon.NaturalModule

open TensorProduct
open LusztigSpecialisation (IsRMatrixAction weightSpace ofForm)

attribute [local instance] naturalModule naturalScalarTower

variable {k : Type*} [Field k] [CharZero k] (ζ s : kˣ)

lemma monomialE_eq (m : Fin [(0 : Fin 1)].length → ℕ) :
    QuantumGroup.rMatrixMonomialE (CartanDatum.typeA 1).rootLattice qVar [0] m =
      QuantumGroup.dividedE 0 (m 0) := by
  simp [QuantumGroup.rMatrixMonomialE, QuantumGroup.rootVectorE, RootDatum.braidWord,
    QuantumGroup.dividedE, QuantumGroup.E]

lemma monomialF_eq (m : Fin [(0 : Fin 1)].length → ℕ) :
    QuantumGroup.rMatrixMonomialF (CartanDatum.typeA 1).rootLattice qVar [0] m =
      QuantumGroup.dividedF 0 (m 0) := by
  simp [QuantumGroup.rMatrixMonomialF, QuantumGroup.rootVectorF, RootDatum.braidWord,
    QuantumGroup.dividedF, QuantumGroup.F]

/-- In type `A₁` the monomial of the R-matrix is the divided power of `E`. -/
lemma formMonomialE_eq (m : Fin [(0 : Fin 1)].length → ℕ) :
    LusztigSpecialisation.formMonomialE (CartanDatum.typeA 1) [0] m =
      lusztigForm.dividedE (CartanDatum.typeA 1) 0 (m 0) :=
  Subtype.ext (monomialE_eq m)

/-- In type `A₁` the monomial of the R-matrix is the divided power of `F`. -/
lemma formMonomialF_eq (m : Fin [(0 : Fin 1)].length → ℕ) :
    LusztigSpecialisation.formMonomialF (CartanDatum.typeA 1) [0] m =
      lusztigForm.dividedF (CartanDatum.typeA 1) 0 (m 0) :=
  Subtype.ext (monomialF_eq m)

lemma monomialWeight_A1 (m : Fin [(0 : Fin 1)].length → ℕ) :
    LusztigSpecialisation.monomialWeight (CartanDatum.typeA 1) [0] m = ![2 * (m 0 : ℤ)] := by
  funext i; fin_cases i
  simp [LusztigSpecialisation.monomialWeight, CartanDatum.wordRoot, CartanDatum.weightLattice,
    CartanDatum.typeA, CartanMatrix.A, mul_comm]

omit [CharZero k] in
lemma coefficient_A1 :
    LusztigSpecialisation.rMatrixCoefficient (CartanDatum.typeA 1) ζ [0] (fun _ => 0) = 1 ∧
    LusztigSpecialisation.rMatrixCoefficient (CartanDatum.typeA 1) ζ [0] (fun _ => 1) =
      (ζ : k) - (ζ⁻¹ : kˣ) := by
  constructor
  · simp [LusztigSpecialisation.rMatrixCoefficient, qFactorial]
  · simp [LusztigSpecialisation.rMatrixCoefficient, CartanDatum.typeA, qFactorial, qInt, qNat]
    field_simp

/-- The values of an R-matrix action on the four products of weight vectors. -/
theorem rMatrixAction_values {R : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k)}
    (hR : IsRMatrixAction (CartanDatum.typeA 1) ζ s [0] (Fin 2 → k) (Fin 2 → k) R) :
    R ((vPos : Fin 2 → k) ⊗ₜ (vPos : Fin 2 → k)) =
        (s : k) • ((vPos : Fin 2 → k) ⊗ₜ (vPos : Fin 2 → k)) ∧
    R ((vPos : Fin 2 → k) ⊗ₜ (vNeg : Fin 2 → k)) = ((s⁻¹ : kˣ) : k) •
        ((vPos : Fin 2 → k) ⊗ₜ (vNeg : Fin 2 → k)) ∧
    R ((vNeg : Fin 2 → k) ⊗ₜ (vPos : Fin 2 → k)) = ((s⁻¹ : kˣ) : k) •
        ((vNeg : Fin 2 → k) ⊗ₜ (vPos : Fin 2 → k) +
        ((ζ : k) - (ζ⁻¹ : kˣ)) • ((vPos : Fin 2 → k) ⊗ₜ (vNeg : Fin 2 → k))) ∧
    R ((vNeg : Fin 2 → k) ⊗ₜ (vNeg : Fin 2 → k)) =
        (s : k) • ((vNeg : Fin 2 → k) ⊗ₜ (vNeg : Fin 2 → k)) := by
  classical
  obtain ⟨-, -, -, -, h⟩ := hR
  have hx' := fun m v => action_E ζ
    ((LusztigSpecialisation.coe_formMonomialE (CartanDatum.typeA 1) [0] m).trans (monomialE_eq m)) v
  have hy' := fun m v => action_F ζ
    ((LusztigSpecialisation.coe_formMonomialF (CartanDatum.typeA 1) [0] m).trans (monomialF_eq m)) v
  have key : ∀ μ ν, ∀ v ∈ weightSpace (CartanDatum.typeA 1) ζ (Fin 2 → k) μ,
      ∀ w ∈ weightSpace (CartanDatum.typeA 1) ζ (Fin 2 → k) ν,
      R (v ⊗ₜ w) = ((s ^ (μ 0 * ν 0) : kˣ) : k) • (v ⊗ₜ w) +
        (((ζ : k) - (ζ⁻¹ : kˣ)) * ((s ^ ((μ 0 + 2) * (ν 0 - 2)) : kˣ) : k)) •
          (((v : Fin 2 → k) 1 • (vPos : Fin 2 → k)) ⊗ₜ[k] ((w : Fin 2 → k) 0 •
              (vNeg : Fin 2 → k))) := by
    intro μ ν v hv w hw
    rw [(h μ ν v hv w hw).2]
    let m0 : Fin [(0 : Fin 1)].length → ℕ := fun _ => 0
    let m1 : Fin [(0 : Fin 1)].length → ℕ := fun _ => 1
    have hne : m0 ≠ m1 := fun e => absurd (congrFun e 0) (by simp [m0, m1])
    rw [finsum_eq_finsetSum_of_support_subset _ (s := {m0, m1}) ?_, Finset.sum_pair hne]
    · simp [LusztigSpecialisation.rMatrixTerm, hx', hy', symmetriserGcd_A1, weightExponent_A1,
        Nat.cast_one, one_mul, monomialWeight_A1,
        m0, m1]
      erw [(coefficient_A1 ζ).1, (coefficient_A1 ζ).2]
      simp [Matrix.vecHead]
    · intro m hm
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      by_contra hc
      push Not at hc
      have h0 : m 0 ≠ 0 := fun e => hc.1 (funext fun r => by fin_cases r; exact e)
      have h1 : m 0 ≠ 1 := fun e => hc.2 (funext fun r => by fin_cases r; exact e)
      exact hm (by simp [LusztigSpecialisation.rMatrixTerm, hx', h0, h1])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key _ _ _ (vPos_mem ζ) _ (vPos_mem ζ)]; simp [vPos]
  · rw [key _ _ _ (vPos_mem ζ) _ (vNeg_mem ζ)]; simp [vPos]
  · rw [key _ _ _ (vNeg_mem ζ) _ (vPos_mem ζ)]
    simp [vPos, vNeg, smul_add, smul_smul, mul_comm]
  · rw [key _ _ _ (vNeg_mem ζ) _ (vNeg_mem ζ)]; simp [vNeg]

end Canon.NaturalModule

end
