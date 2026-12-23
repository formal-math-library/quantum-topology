import Canon.Other.Proofs.QuantumGroup.LusztigForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalRepresentation
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The natural module of quantum `sl₂` at a scalar `ζ`

The natural representation over `ℚ(q)` is integral on Lusztig's form, so it specialises to a
two-dimensional representation of the quantum group at every non-zero `ζ`.
-/

noncomputable section

open TensorProduct

namespace Canon

variable (k : Type*) [Field k] [CharZero k]

lemma rationalLaurentHom_injective : Function.Injective rationalLaurentHom := by
  intro a b h
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow (a - b)
  have h0 : algebraMap _ (RatFunc ℚ) p = 0 := by
    rw [← rationalLaurentHom_toLaurent, hp, map_mul, map_sub, h, sub_self, zero_mul]
  rw [FaithfulSMul.algebraMap_eq_zero_iff] at h0
  subst h0
  exact sub_eq_zero.1 ((LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero.1
    (by simpa using hp.symm))

/-- The inclusion of matrices over `ℚ[q, q⁻¹]` into matrices over `ℚ(q)`. -/
def laurentMatrixHom :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ) →+* Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
  rationalLaurentHom.mapMatrix

lemma laurentMatrixHom_injective : Function.Injective laurentMatrixHom :=
  Matrix.map_injective rationalLaurentHom_injective

lemma naturalRepresentation_dividedE (r : ℕ) :
    naturalRepresentation (QuantumGroup.dividedE (0 : Fin 1) r) =
      laurentMatrixHom (if r = 0 then 1 else if r = 1 then !![0, 1; 0, 0] else 0) := by
  rcases r with _ | _ | r
  · simp [QuantumGroup.dividedE, qFactorial]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [QuantumGroup.dividedE, qFactorial, qInt, qNat, laurentMatrixHom]
  · have : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) ^ (r + 2) = 0 := by
      rw [pow_add, sq]
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
    simp [QuantumGroup.dividedE, this]

lemma naturalRepresentation_dividedF (r : ℕ) :
    naturalRepresentation (QuantumGroup.dividedF (0 : Fin 1) r) =
      laurentMatrixHom (if r = 0 then 1 else if r = 1 then !![0, 0; 1, 0] else 0) := by
  rcases r with _ | _ | r
  · simp [QuantumGroup.dividedF, qFactorial]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [QuantumGroup.dividedF, qFactorial, qInt, qNat, laurentMatrixHom]
  · have : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) ^ (r + 2) = 0 := by
      rw [pow_add, sq]
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
    simp [QuantumGroup.dividedF, this]

lemma naturalRepresentation_K_eq (γ : Fin 1 →₀ ℤ) :
    naturalRepresentation (QuantumGroup.K γ) = laurentMatrixHom
      !![LaurentPolynomial.T (γ 0), 0; 0, LaurentPolynomial.T (-γ 0)] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [naturalK, laurentMatrixHom]

lemma naturalRepresentation_mem_range (x : lusztigForm (CartanDatum.typeA 1)) :
    naturalRepresentation (x : GenericQuantumGroup (CartanDatum.typeA 1)) ∈
      laurentMatrixHom.range := by
  induction x with
  | mk x hx =>
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨γ, rfl⟩
      · rw [Subsingleton.elim i 0]; exact ⟨_, (naturalRepresentation_dividedE r).symm⟩
      · rw [Subsingleton.elim i 0]; exact ⟨_, (naturalRepresentation_dividedF r).symm⟩
      · exact ⟨_, (naturalRepresentation_K_eq γ).symm⟩
    | algebraMap c =>
      refine ⟨Matrix.scalar (Fin 2) c, ?_⟩
      change _ = naturalRepresentation (algebraMap (RatFunc ℚ) _ (rationalLaurentHom c))
      rw [AlgHom.commutes]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [laurentMatrixHom, Matrix.algebraMap_matrix_apply]
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | mul a b _ _ ha hb => simpa using mul_mem ha hb


lemma qVar_zpow_sub_ne_zero {n : ℤ} (hn : n ≠ 0) :
    ((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((qVar ^ (-n) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 :=
  fun h => by
    have := qVar_zpow_injective (Units.ext (sub_eq_zero.1 h))
    omega

/-- On the natural representation `[K; 0; t]` is `[1, t]` on the top vector and `(-1)^t` on the
bottom one. -/
lemma naturalRepresentation_kBinom : ∀ t : ℕ,
    naturalRepresentation (QuantumGroup.kBinom (0 : Fin 1) 0 t) =
      laurentMatrixHom !![if t ≤ 1 then 1 else 0, 0; 0, (-1) ^ t]
  | 0 => by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [QuantumGroup.kBinom, laurentMatrixHom]
  | t + 1 => by
    have hne : (RatFunc.X : RatFunc ℚ) ^ ((t : ℤ) + 1) - RatFunc.X ^ (-1 + -(t : ℤ)) ≠ 0 := by
      simpa [Units.val_zpow_eq_zpow_val, neg_add_rev] using
        qVar_zpow_sub_ne_zero (n := (t : ℤ) + 1) (by omega)
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    rw [QuantumGroup.kBinom, map_mul, map_smul, map_sub, map_smul, map_smul,
      naturalRepresentation_kBinom t, QuantumGroup.Ki_eq, naturalRepresentation_K,
      naturalRepresentation_K]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, naturalK, laurentMatrixHom, CartanDatum.rootLattice,
        CartanDatum.typeA, Units.val_zpow_eq_zpow_val]
    · rcases t with _ | _ | t
      · simp at hne ⊢
        rw [inv_mul_cancel₀ hne]
      · simp [hX]
      · simp
    · rw [pow_succ]
      congr 1
      rw [inv_mul_eq_iff_eq_mul₀ hne]
      rw [zpow_add₀ hX, zpow_add₀ hX]
      simp [zpow_neg]
      ring

/-- The natural representation of the integral form, by matrices over `ℚ[q, q⁻¹]`. -/
def naturalFormMatrix :
    lusztigForm (CartanDatum.typeA 1) →+* Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ) :=
  (RingEquiv.ofLeftInverse (Function.leftInverse_invFun
      laurentMatrixHom_injective)).symm.toRingHom.comp
    ((naturalRepresentation.toRingHom.comp (lusztigForm (CartanDatum.typeA 1)).val.toRingHom
      ).codRestrict laurentMatrixHom.range naturalRepresentation_mem_range)

lemma laurentMatrixHom_naturalFormMatrix (x : lusztigForm (CartanDatum.typeA 1)) :
    laurentMatrixHom (naturalFormMatrix x) =
      naturalRepresentation (x : GenericQuantumGroup (CartanDatum.typeA 1)) :=
  congrArg Subtype.val ((RingEquiv.ofLeftInverse (Function.leftInverse_invFun
    laurentMatrixHom_injective)).apply_symm_apply _)

lemma naturalFormMatrix_eq {x : lusztigForm (CartanDatum.typeA 1)}
    {M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ)}
    (h : naturalRepresentation (x : GenericQuantumGroup (CartanDatum.typeA 1)) =
      laurentMatrixHom M) : naturalFormMatrix x = M :=
  laurentMatrixHom_injective ((laurentMatrixHom_naturalFormMatrix x).trans h)

variable {k}

/-- The natural representation of the quantum group of `sl₂` at `ζ`. -/
def naturalSpecialisation (ζ : kˣ) :
    LusztigSpecialisation (CartanDatum.typeA 1) ζ →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  letI := (evalLaurent ζ).toAlgebra
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    { toRingHom := (evalLaurent ζ).mapMatrix.comp naturalFormMatrix
      commutes' := fun c => by
        have h : naturalFormMatrix
            (algebraMap (LaurentPolynomial ℚ) (lusztigForm (CartanDatum.typeA 1)) c) =
            Matrix.scalar (Fin 2) c := naturalFormMatrix_eq (by
          change naturalRepresentation (algebraMap (RatFunc ℚ) _ (rationalLaurentHom c)) = _
          rw [AlgHom.commutes]
          ext a b
          fin_cases a <;> fin_cases b <;>
            simp [laurentMatrixHom, Matrix.algebraMap_matrix_apply])
        change (evalLaurent ζ).mapMatrix (naturalFormMatrix _) = _
        rw [h]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.algebraMap_matrix_apply, RingHom.algebraMap_toAlgebra] }
    fun c x => Algebra.commutes c _

lemma naturalSpecialisation_ofForm (ζ : kˣ) (x : lusztigForm (CartanDatum.typeA 1)) :
    naturalSpecialisation ζ (LusztigSpecialisation.ofForm _ ζ x) =
      (naturalFormMatrix x).map (evalLaurent ζ) := by
  let := (evalLaurent ζ).toAlgebra
  change Algebra.TensorProduct.lift _ _ _ ((1 : k) ⊗ₜ[LaurentPolynomial ℚ] x) = _
  refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
  rw [map_one, one_mul]
  rfl

end Canon

end
