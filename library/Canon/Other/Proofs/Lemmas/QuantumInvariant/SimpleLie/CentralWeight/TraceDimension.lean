import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.DimensionLaurent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.CyclotomicRing

/-!
# The quantum trace of the unit

The quantum trace of the unit on a colour satisfies Weyl's formula, so it is the series at
`v = exp (t² / 2)` of the Laurent polynomial that is the quantum dimension of the colour.

## Main statements

* `Canon.FormalQuantumGroup.LatticeRep.rootTrace_one_mul_weylProduct`: Weyl's formula.
* `Canon.FormalQuantumGroup.LatticeRep.rootTrace_one_eq_parameterHom`
-/

noncomputable section

open PowerSeries AddMonoidAlgebra

namespace Canon.FormalQuantumGroup.LatticeRep

variable {I : Type*} [Fintype I]

section

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ}
  {w : List I} {n : ℕ} {Λ : LatticeRep D (1 : k) d n}

omit [CharZero k] in
/-- **Weyl's formula** for the quantum trace of the unit. -/
theorem rootTrace_one_mul_weylProduct (h : IsStandardData D d w) {m : I → ℤ}
    (hm : D.weightLattice.IsDominant m)
    (hχ : D.weylCharacter m = ∑ a, AddMonoidAlgebra.single (Λ.weight a) 1) :
    Λ.toMatrixRep.rootTrace w 1 * D.weylProduct (rootHalfParameter k) D.weylVector =
      D.weylProduct (rootHalfParameter k) (m + D.weylVector) := by
  classical
  have hD := h.isFiniteType
  have h0 : D.weightLattice.IsDominant (D.weightLattice.rootHom (0 : I →₀ ℤ)) := by
    simp [RootDatum.IsDominant]
  have e := rootTrace_K_eq_pairingValue h hχ (0 : I →₀ ℤ)
  have e' := congrArg (D.pairingValue (rootHalfParameter k)⁻¹ (2 • (0 : I →₀ ℤ) + D.twoRho))
    (hD.weylCharacter_spec hm).2.2
  rw [map_mul, hD.pairingValue_alternatingSum h0, hD.pairingValue_alternatingSum h0,
    hD.rootCharacter_zero, map_one, map_one, one_mul, one_mul, ← e, hD.weylProduct_inv,
    hD.weylProduct_inv, mul_left_comm] at e'
  have hK : rootLeg D.a d (0 : Fin 1) (K D.a d (2 • -(0 : I →₀ ℤ))) = 1 := by
    rw [neg_zero, smul_zero, K_eq_mk, show cartanSymbol d (0 : I →₀ ℤ) = 0 by simp [cartanSymbol],
      expSeries_zero_eq_one, map_one, map_one]
  rw [hK] at e'
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) e'

end

open LusztigSpecialisation LaurentPolynomial in
/-- The quantum trace of the unit on a colour is its quantum dimension. -/
theorem rootTrace_one_eq_parameterHom {D : CartanDatum I} {d : I → ℂˣ} {w : List I} {n : ℕ}
    {Λ : LatticeRep D (1 : ℂ) d n} (h : IsStandardData D d w) (m : I → ℕ)
    (hχ : D.weylCharacter (fun i ↦ (m i : ℤ)) = ∑ a, AddMonoidAlgebra.single (Λ.weight a) 1) :
    Λ.toMatrixRep.rootTrace w 1 = parameterHom (D.dimensionLaurent m) := by
  have hD := h.isFiniteType
  have hm : D.weightLattice.IsDominant fun i ↦ (m i : ℤ) := fun i ↦ by
    simp [CartanDatum.weightLattice]
  have hne := weylProduct_rootHalfParameter_ne_zero (k := ℂ) hD
  set φ : PowerSeries ℂ →+* LaurentSeries ℂ := algebraMap _ _ with hφ
  have hinj : Function.Injective φ := FaithfulSMul.algebraMap_injective _ _
  have : CharZero (LaurentSeries ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
  set v : (LaurentSeries ℂ)ˣ := Units.map φ.toMonoidHom (rootHalfParameter ℂ)
  have hmap : φ.comp parameterHom = LaurentPolynomial.eval₂ (Int.castRingHom _) v := by
    refine RingHom.ext fun f ↦ ?_
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | C_mul_T j a =>
      rw [eq_intCast LaurentPolynomial.C a, RingHom.comp_apply, map_mul, map_mul, map_mul,
        map_intCast, map_intCast, map_intCast, parameterHom_T, LaurentPolynomial.eval₂_T,
        ← rootHalfParameter_zpow]
      simp [v, ← map_zpow]
  have hprod : ∀ x : I → ℤ, φ (D.weylProduct (rootHalfParameter ℂ) x) = D.weylProduct v x := by
    intro x
    rw [hD.weylProduct_eq_prod, hD.weylProduct_eq_prod, map_prod]
    refine Finset.prod_congr rfl fun β _ ↦ ?_
    rw [map_sub, ← map_zpow, ← map_zpow]
    rfl
  refine hinj (mul_right_cancel₀ ((map_ne_zero_iff _ hinj).2 hne) ?_)
  rw [← map_mul, rootTrace_one_mul_weylProduct h hm hχ, ← RingHom.comp_apply, hmap, hprod, hprod,
    hD.eval₂_dimensionLaurent, CartanDatum.weylQuantumDimension, CartanDatum.quantumDimension]
  exact (trace_pivotalElement_mul_weylProduct v hD m).symm

end Canon.FormalQuantumGroup.LatticeRep

end
