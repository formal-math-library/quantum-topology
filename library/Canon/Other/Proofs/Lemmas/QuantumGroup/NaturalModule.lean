import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalSpecialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.Lemmas.QuantumGroup.QChoose
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm
import Canon.Other.Proofs.QuantumGroup.SpecialisationModule
import Canon.Other.Proofs.QuantumGroup.WeylGroup
import Mathlib.Tactic.LinearCombination

/-!
# The natural module of quantum `sl₂` as a model

Weight vectors, the action of divided powers and the weight exponent of type `A₁`, for testing
notions on modules over the quantum group at `ζ`.
-/

noncomputable section

namespace Canon.NaturalModule

open LusztigSpecialisation (weightSpace ofForm)

variable {k : Type*} [Field k] [CharZero k] (ζ : kˣ)


/-- The natural two-dimensional module, used as a local instance. -/
@[instance_reducible]
def naturalModule : Module (LusztigSpecialisation (CartanDatum.typeA 1) ζ) (Fin 2 → k) :=
  Module.compHom (Fin 2 → k)
    ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).toAlgHom.comp
      (naturalSpecialisation ζ)).toRingHom

attribute [local instance] naturalModule

lemma smul_eq (u : LusztigSpecialisation (CartanDatum.typeA 1) ζ) (v : Fin 2 → k) :
    u • v = (naturalSpecialisation ζ u).mulVec v := rfl

lemma naturalScalarTower :
    IsScalarTower k (LusztigSpecialisation (CartanDatum.typeA 1) ζ) (Fin 2 → k) :=
  ⟨fun c u v => by rw [smul_eq, smul_eq, map_smul, Matrix.smul_mulVec]⟩

attribute [local instance] naturalScalarTower

/-- The vector of weight `1`. -/
def vPos : Fin 2 → k := ![1, 0]

/-- The vector of weight `-1`. -/
def vNeg : Fin 2 → k := ![0, 1]

omit [CharZero k] in
@[simp] lemma vPos_zero : (vPos : Fin 2 → k) 0 = 1 := rfl

omit [CharZero k] in
@[simp] lemma vPos_one : (vPos : Fin 2 → k) 1 = 0 := rfl

omit [CharZero k] in
@[simp] lemma vNeg_zero : (vNeg : Fin 2 → k) 0 = 0 := rfl

omit [CharZero k] in
@[simp] lemma vNeg_one : (vNeg : Fin 2 → k) 1 = 1 := rfl

lemma natural_K (γ : Fin 1 →₀ ℤ) :
    naturalSpecialisation ζ (ofForm (CartanDatum.typeA 1) ζ
        (lusztigForm.K (CartanDatum.typeA 1) γ)) =
      !![((ζ ^ γ 0 : kˣ) : k), 0; 0, ((ζ ^ (-γ 0) : kˣ) : k)] := by
  rw [naturalSpecialisation_ofForm, naturalFormMatrix_eq (naturalRepresentation_K_eq γ)]
  ext a b; fin_cases a <;> fin_cases b <;> simp

lemma natural_kBinom (t : ℕ) :
    naturalSpecialisation ζ (ofForm (CartanDatum.typeA 1) ζ (lusztigForm.kBinom _ 0 0 t)) =
      !![if t ≤ 1 then 1 else 0, 0; 0, (-1) ^ t] := by
  rw [naturalSpecialisation_ofForm, naturalFormMatrix_eq
    (show naturalRepresentation (QuantumGroup.kBinom (0 : Fin 1) 0 t) = _ from
      naturalRepresentation_kBinom t)]
  ext a b; fin_cases a <;> fin_cases b <;> simp [apply_ite (evalLaurent ζ)]

omit [CharZero k] in
lemma qChoose_one (q : kˣ) (t : ℕ) : qChoose q 1 t = if t ≤ 1 then 1 else 0 := by
  rcases t with _ | _ | t
  · simp [qChoose]
  · simp [qChoose]
  · simp [qChoose, qBinom_eq_zero_of_lt q (show 1 < t + 2 by omega)]

omit [CharZero k] in
lemma qChoose_neg_one (q : kˣ) (t : ℕ) : qChoose q (-1) t = (-1) ^ t := by
  simp [qChoose]

lemma vPos_mem :
    (vPos : Fin 2 → k) ∈ weightSpace (CartanDatum.typeA 1) ζ (Fin 2 → k) ![1] := by
  rw [LusztigSpecialisation.mem_weightSpace]
  refine ⟨fun i => ?_, fun i t => ?_⟩
  · fin_cases i; rw [smul_eq]; erw [natural_K]
    funext j; fin_cases j <;> simp [vPos, CartanDatum.typeA]
  · fin_cases i; rw [smul_eq]; erw [natural_kBinom]
    funext j; fin_cases j <;> simp [vPos, CartanDatum.typeA, qChoose_one]

lemma vNeg_mem :
    (vNeg : Fin 2 → k) ∈ weightSpace (CartanDatum.typeA 1) ζ (Fin 2 → k) ![-1] := by
  rw [LusztigSpecialisation.mem_weightSpace]
  refine ⟨fun i => ?_, fun i t => ?_⟩
  · fin_cases i; rw [smul_eq]; erw [natural_K]
    funext j; fin_cases j <;> simp [vNeg, CartanDatum.typeA]
  · fin_cases i; rw [smul_eq]; erw [natural_kBinom]
    funext j; fin_cases j <;> simp [vNeg, CartanDatum.typeA, qChoose_neg_one]

theorem isLongestWord_A1 : (CartanDatum.typeA 1).IsLongestWord [0] := by
  refine ⟨fun v hv => ?_, fun i => ?_⟩
  · rcases v with _ | ⟨j, v⟩
    · exfalso
      have h := congrArg (fun f => f (Finsupp.single 0 1) 0) hv
      simp [CartanDatum.simpleReflection, RootDatum.reflection_apply, CartanDatum.rootLattice,
        CartanDatum.typeA, CartanMatrix.A] at h
    · simp
  · fin_cases i
    intro j; fin_cases j
    simp [CartanDatum.simpleReflection, RootDatum.reflection_apply, CartanDatum.rootLattice,
      CartanDatum.typeA, CartanMatrix.A]

lemma action_E {x : lusztigForm (CartanDatum.typeA 1)} {r : ℕ}
    (hx : (x : GenericQuantumGroup (CartanDatum.typeA 1)) = QuantumGroup.dividedE 0 r)
        (v : Fin 2 → k) :
    ofForm (CartanDatum.typeA 1) ζ x • v = if r = 0 then v else if r = 1 then (v : Fin 2 → k) 1 •
        (vPos : Fin 2 → k) else 0 := by
  rw [smul_eq, naturalSpecialisation_ofForm,
    naturalFormMatrix_eq ((congrArg naturalRepresentation hx).trans
      (naturalRepresentation_dividedE r))]
  rcases r with _ | _ | r
  · simp
  · funext i; fin_cases i <;> simp [vPos, Matrix.mulVec, dotProduct]
  · simp

lemma action_F {x : lusztigForm (CartanDatum.typeA 1)} {r : ℕ}
    (hx : (x : GenericQuantumGroup (CartanDatum.typeA 1)) = QuantumGroup.dividedF 0 r)
        (v : Fin 2 → k) :
    ofForm (CartanDatum.typeA 1) ζ x • v = if r = 0 then v else if r = 1 then (v : Fin 2 → k) 0 •
        (vNeg : Fin 2 → k) else 0 := by
  rw [smul_eq, naturalSpecialisation_ofForm,
    naturalFormMatrix_eq ((congrArg naturalRepresentation hx).trans
      (naturalRepresentation_dividedF r))]
  rcases r with _ | _ | r
  · simp
  · funext i; fin_cases i <;> simp [vNeg, Matrix.mulVec, dotProduct]
  · simp

lemma weightDenominator_A1 : (CartanDatum.typeA 1).weightDenominator = 2 := by
  have hf : ∀ μ ν : Fin 1 → ℤ,
      (CartanDatum.typeA 1).weightForm μ ν = μ 0 * ν 0 / 2 := fun μ ν => by
    rw [CartanDatum.weightForm, CartanDatum.symmetriserGcd_eq_one 0 rfl]
    simp [CartanDatum.dotMatrix, CartanDatum.typeA, CartanMatrix.A,
      CartanDatum.dot, dotProduct, Matrix.mulVec]
    ring
  obtain ⟨hpos, hint⟩ :=
    Nat.sInf_mem (CartanDatum.exists_mul_weightForm_eq (CartanDatum.typeA 1))
  refine le_antisymm (Nat.sInf_le ⟨by norm_num, fun μ ν => ⟨μ 0 * ν 0, ?_⟩⟩) ?_
  · rw [hf]; push_cast; ring
  · change 0 < (CartanDatum.typeA 1).weightDenominator at hpos
    obtain ⟨n, hn⟩ := hint ![1] ![1]
    rw [hf] at hn
    change ((CartanDatum.typeA 1).weightDenominator : ℚ) * _ = n at hn
    simp at hn
    have : ((CartanDatum.typeA 1).weightDenominator : ℤ) = 2 * n :=
      Int.cast_injective (α := ℚ) (by push_cast; linear_combination 2 * hn)
    omega

lemma weightExponent_A1 (μ ν : Fin 1 → ℤ) :
    (CartanDatum.typeA 1).weightExponent μ ν = μ 0 * ν 0 := by
  have hf : ∀ μ ν : Fin 1 → ℤ,
      (CartanDatum.typeA 1).weightForm μ ν = μ 0 * ν 0 / 2 := fun μ ν => by
    rw [CartanDatum.weightForm, CartanDatum.symmetriserGcd_eq_one 0 rfl]
    simp [CartanDatum.dotMatrix, CartanDatum.typeA, CartanMatrix.A,
      CartanDatum.dot, dotProduct, Matrix.mulVec]
    ring
  have hL : (CartanDatum.typeA 1).weightDenominator = 2 := weightDenominator_A1
  apply Int.cast_injective (α := ℚ)
  rw [CartanDatum.weightExponent_cast, hL, hf]
  push_cast; ring

lemma symmetriserGcd_A1 : (CartanDatum.typeA 1).symmetriserGcd = 1 :=
  CartanDatum.symmetriserGcd_eq_one 0 rfl

/-- At every parameter the only weights are `1` and `-1`: the binomial elements separate them
from the weights with the same `K`-eigenvalue. -/
lemma weight_cases {μ : Fin 1 → ℤ}
    {v : Fin 2 → k} (hv : v ∈ weightSpace (CartanDatum.typeA 1) ζ (Fin 2 → k) μ) :
    v = 0 ∨ (μ 0 = 1 ∧ v = v 0 • vPos) ∨ (μ 0 = -1 ∧ v = v 1 • vNeg) := by
  obtain ⟨hK, hB⟩ := LusztigSpecialisation.mem_weightSpace.1 hv
  have h : ofForm (CartanDatum.typeA 1) ζ
      (lusztigForm.K (CartanDatum.typeA 1) (Finsupp.single 0 1)) • v =
      ((ζ ^ μ 0 : kˣ) : k) • v := by
    simpa [CartanDatum.typeA] using hK 0
  rw [smul_eq, natural_K] at h
  have hb : ∀ t, ofForm (CartanDatum.typeA 1) ζ (lusztigForm.kBinom _ 0 0 t) • v =
      qChoose ζ (μ 0) t • v := fun t => by simpa [CartanDatum.typeA] using hB 0 t
  have h0 : v 0 ≠ 0 → μ 0 = 1 := fun a => eq_of_qChoose_eq ζ
    (Units.ext (mul_right_cancel₀ a (by simpa [Matrix.mulVec, dotProduct] using
      (congrFun h 0).symm)))
    fun t => by
      have e := congrFun (hb t) 0
      rw [smul_eq, natural_kBinom] at e
      rw [qChoose_one]
      exact mul_right_cancel₀ a (by simpa [Matrix.mulVec, dotProduct] using e.symm)
  have h1 : v 1 ≠ 0 → μ 0 = -1 := fun a => eq_of_qChoose_eq ζ
    (Units.ext (mul_right_cancel₀ a (by simpa [Matrix.mulVec, dotProduct] using
      (congrFun h 1).symm)))
    fun t => by
      have e := congrFun (hb t) 1
      rw [smul_eq, natural_kBinom] at e
      rw [qChoose_neg_one]
      exact mul_right_cancel₀ a (by simpa [Matrix.mulVec, dotProduct] using e.symm)
  by_cases a : v 0 = 0
  · by_cases b : v 1 = 0
    · left; funext i; fin_cases i <;> assumption
    · right; right
      refine ⟨h1 b, ?_⟩
      funext i; fin_cases i <;> simp [vNeg, a]
  · right; left
    have e := h0 a
    refine ⟨e, ?_⟩
    have b : v 1 = 0 := by
      by_contra b
      have := h1 b
      omega
    funext i; fin_cases i <;> simp [vPos, b]

lemma action_antipode_F {x : lusztigForm (CartanDatum.typeA 1)} {r : ℕ}
    (hx : (x : GenericQuantumGroup (CartanDatum.typeA 1)) = QuantumGroup.dividedF 0 r)
    (v : Fin 2 → k) :
    HopfAlgebra.antipode k (ofForm (CartanDatum.typeA 1) ζ x) • v =
      if r = 0 then v else if r = 1 then -((ζ⁻¹ : kˣ) : k) • (v 0 • vNeg) else 0 := by
  rw [LusztigSpecialisation.antipode_ofForm, smul_eq, naturalSpecialisation_ofForm]
  have e : naturalRepresentation ((HopfAlgebra.antipode (LaurentPolynomial ℚ) x :
      lusztigForm (CartanDatum.typeA 1)) : GenericQuantumGroup (CartanDatum.typeA 1)) =
      laurentMatrixHom (if r = 0 then 1 else if r = 1 then
        !![0, 0; -LaurentPolynomial.T (-1), 0] else 0) := by
    change naturalRepresentation (HopfAlgebra.antipode (RatFunc ℚ)
      (x : GenericQuantumGroup (CartanDatum.typeA 1))) = _
    rw [hx]
    rcases r with _ | _ | r
    · simp [QuantumGroup.dividedF, qFactorial]
    · rw [QuantumGroup.dividedF, map_smul, pow_one, QuantumGroup.antipode_F, map_smul, map_neg,
        map_mul, QuantumGroup.Ki_eq, naturalRepresentation_K, naturalRepresentation_F]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [qFactorial, qInt, qNat, laurentMatrixHom, naturalK, CartanDatum.rootLattice]
    · rw [show QuantumGroup.dividedF (0 : Fin 1) (r + 2) =
        ((qFactorial (qVar ^ (CartanDatum.typeA 1).d 0) (r + 2))⁻¹ • (QuantumGroup.F 0 ^ r *
          QuantumGroup.F 0 ^ 2) : GenericQuantumGroup (CartanDatum.typeA 1)) by
          rw [QuantumGroup.dividedF, pow_add]]
      rw [map_smul, HopfAlgebra.antipode_mul_antidistrib, map_smul, map_mul, sq,
        HopfAlgebra.antipode_mul_antidistrib, map_mul, QuantumGroup.antipode_F]
      have sq0 : naturalRepresentation
          (-(QuantumGroup.Ki (0 : Fin 1) * QuantumGroup.F 0)) *
          naturalRepresentation (-(QuantumGroup.Ki (0 : Fin 1) * QuantumGroup.F 0)) = 0 := by
        rw [map_neg, map_mul, QuantumGroup.Ki_eq, naturalRepresentation_K, naturalRepresentation_F]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [naturalK, Matrix.mul_apply, CartanDatum.rootLattice]
      rw [sq0, zero_mul, smul_zero]
      simp
  rw [naturalFormMatrix_eq e]
  rcases r with _ | _ | r
  · simp
  · funext i; fin_cases i <;> simp [vNeg, Matrix.mulVec, dotProduct]
  · simp

lemma iSup_weightSpace :
    ⨆ μ, weightSpace (CartanDatum.typeA 1) ζ (Fin 2 → k) μ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have e : v = v 0 • vPos + v 1 • vNeg := by
    funext j; fin_cases j <;> simp [vPos, vNeg]
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ![1] (vPos_mem ζ)))
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ![-1] (vNeg_mem ζ)))

end Canon.NaturalModule

end
