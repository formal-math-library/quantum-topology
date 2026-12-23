/-
Tests of the quantum group of `sl₂` inside the reduced double of the quantum Borel algebra.
-/
import Canon.QuantumGroup.SlTwoDouble
import Canon.Lemmas.QuantumGroup.SlTwoDouble.Representation
import Canon.Lemmas.QuantumGroup.SlTwoDouble.Standard
import Mathlib.Analysis.Complex.Basic

/-!
# Tests of `QuantumGroup.SlTwoDouble.quantumSlTwo`

* The double `D_qB`: the element `H_∂` is central and is not `1`; the universal property.
* The quotient `Ũ_q sl₂`: there `L^{1/2} = K^{-1/2}`; the universal property, in terms of `E`,
  `F`, `K^{1/2}`.
* The subalgebra `U_q sl₂`, `q = A²`: it contains `E`, `F`, `K`, `K⁻¹`, which satisfy
  `K E = A⁴ E K`, `K F = A⁻⁴ F K` and `E F - F E = (K - K⁻¹) / (A² - A⁻²)`; over a field it is
  the quantum group of `sl₂` in its standard presentation, at the parameter `A²`; it does not
  contain `K^{1/2}`; it is not commutative, as its two-dimensional representation shows; the
  case `A = 2` over `ℂ`.
-/

namespace QuantumGroup.SlTwoDoubleSanity

universe u v

open QuantumGroup.SlTwoDouble QuantumGroup.SlTwoDouble.quantumSlTwo

variable {R : Type u} [CommRing R]

/-! ### The double `D_qB` -/

section Double

variable (q : Rˣ) [Invertible ((q : R) - ((q⁻¹ : Rˣ) : R))]

/-- `H_∂ = K^{-1/2} L^{-1/2}` is central in `D_qB`. -/
theorem commute_boundary (x : Double q) : Commute (boundary q) x :=
  boundary_central q x

/-- `H_∂` is not `1` in `D_qB`, over a ring in which `2 ≠ 0`: passing to `Ũ_q sl₂` identifies
elements of `D_qB`. -/
theorem boundary_ne_one (h2 : (2 : R) ≠ 0) : boundary q ≠ 1 :=
  quantumSlTwo.boundary_ne_one q h2

/-- `K^{-1/2}` is a two-sided inverse of `K^{1/2}` in `D_qB`, and `L^{-1/2}` of `L^{1/2}`. -/
theorem mul_inv_double :
    Khalf q * KhalfInv q = 1 ∧ KhalfInv q * Khalf q = 1 ∧
      Lhalf q * LhalfInv q = 1 ∧ LhalfInv q * Lhalf q = 1 :=
  ⟨Khalf_mul_KhalfInv q, KhalfInv_mul_Khalf q, Lhalf_mul_LhalfInv q, LhalfInv_mul_Lhalf q⟩

/-- `K^{1/2}` and `L^{1/2}` commute in `D_qB`. -/
theorem Khalf_mul_Lhalf : Khalf q * Lhalf q = Lhalf q * Khalf q :=
  mk_ι_mul_comm q (by decide) (by decide)

/-- In `D_qB`, `K E = q² E K` and `E L = q² L E`, for `K = (K^{1/2})²` and `L = (L^{1/2})²`:
conjugation by `K` multiplies `E` by `q²`, conjugation by `L` by `q⁻²`. -/
theorem K_mul_E_double :
    Khalf q ^ 2 * E q = (q : R) ^ 2 • (E q * Khalf q ^ 2) ∧
      E q * Lhalf q ^ 2 = (q : R) ^ 2 • (Lhalf q ^ 2 * E q) := by
  constructor
  · have h : E q * Khalf q ^ 2 = ((q⁻¹ : Rˣ) : R) ^ 2 • (Khalf q ^ 2 * E q) := by
      rw [pow_two, ← mul_assoc, E_mul_Khalf, smul_mul_assoc, mul_assoc, E_mul_Khalf,
        mul_smul_comm, smul_smul, ← mul_assoc, ← pow_two, ← pow_two]
    rw [h, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]
  · rw [pow_two, ← mul_assoc, E_mul_Lhalf, smul_mul_assoc, mul_assoc, E_mul_Lhalf,
      mul_smul_comm, smul_smul, ← mul_assoc, ← pow_two, ← pow_two]

/-- The universal property of `D_qB`: elements `s`, `s'`, `t`, `t'`, `e`, `f` of an `R`-algebra
such that `s'`, `t'` are two-sided inverses of `s`, `t`, that `s t = t s`, `e s = q⁻¹ s e`,
`e t = q t e`, `f s = q s f`, `f t = q⁻¹ t f` and `e f - f e = (q - q⁻¹)⁻¹ (s² - t²)`, are the
images of `K^{1/2}`, `K^{-1/2}`, `L^{1/2}`, `L^{-1/2}`, `E`, `F` under exactly one algebra
map. -/
theorem existsUnique_algHom_double {B : Type v} [Ring B] [Algebra R B]
    (s s' t t' e f : B) (hs : s * s' = 1) (hs' : s' * s = 1) (ht : t * t' = 1)
    (ht' : t' * t = 1) (hst : s * t = t * s)
    (h₁ : e * s = ((q⁻¹ : Rˣ) : R) • (s * e)) (h₂ : e * t = (q : R) • (t * e))
    (h₃ : f * s = (q : R) • (s * f)) (h₄ : f * t = ((q⁻¹ : Rˣ) : R) • (t * f))
    (h₅ : e * f - f * e = ⅟((q : R) - ((q⁻¹ : Rˣ) : R)) • (s ^ 2 - t ^ 2)) :
    ∃! φ : Double q →ₐ[R] B, φ (Khalf q) = s ∧ φ (KhalfInv q) = s' ∧ φ (Lhalf q) = t ∧
      φ (LhalfInv q) = t' ∧ φ (E q) = e ∧ φ (F q) = f := by
  refine ⟨lift q s s' t t' e f hs hs' ht ht' hst h₁ h₂ h₃ h₄ h₅,
    ⟨lift_Khalf .., lift_KhalfInv .., lift_Lhalf .., lift_LhalfInv .., lift_E .., lift_F ..⟩,
    fun φ hφ => ?_⟩
  refine algHom_ext ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hφ.1, lift_Khalf]
  · rw [hφ.2.1, lift_KhalfInv]
  · rw [hφ.2.2.1, lift_Lhalf]
  · rw [hφ.2.2.2.1, lift_LhalfInv]
  · rw [hφ.2.2.2.2.1, lift_E]
  · rw [hφ.2.2.2.2.2, lift_F]

/-! ### The quotient `Ũ_q sl₂` -/

/-- `H_∂ = K^{-1/2} L^{-1/2}` becomes `1` in `Ũ_q sl₂`. -/
theorem reduced_boundary : Reduced.mk q (boundary q) = 1 :=
  Reduced.mk_boundary q

/-- In `Ũ_q sl₂`, `L^{1/2} = K^{-1/2}` and `L^{-1/2} = K^{1/2}`. -/
theorem reduced_Lhalf :
    Reduced.mk q (Lhalf q) = Reduced.KhalfInv q ∧ Reduced.mk q (LhalfInv q) = Reduced.Khalf q :=
  ⟨Reduced.mk_Lhalf q, Reduced.mk_LhalfInv q⟩

/-- Every element of `Ũ_q sl₂` is the class of an element of `D_qB`. -/
theorem reduced_mk_surjective : Function.Surjective (Reduced.mk q) :=
  Reduced.mk_surjective q

/-- The universal property of `Ũ_q sl₂`: elements `e`, `f`, `s`, `s'` of an `R`-algebra with
`s s' = 1 = s' s`, `e s = q⁻¹ s e`, `f s = q s f` and `e f - f e = (q - q⁻¹)⁻¹ (s² - s'²)` are the
images of `E`, `F`, `K^{1/2}`, `K^{-1/2}` under exactly one algebra map. -/
theorem existsUnique_algHom_reduced {B : Type v} [Ring B] [Algebra R B] (e f s s' : B)
    (h₁ : s * s' = 1) (h₂ : s' * s = 1) (h₃ : e * s = ((q⁻¹ : Rˣ) : R) • (s * e))
    (h₄ : f * s = (q : R) • (s * f))
    (h₅ : e * f - f * e = ⅟((q : R) - ((q⁻¹ : Rˣ) : R)) • (s ^ 2 - s' ^ 2)) :
    ∃! φ : Reduced q →ₐ[R] B, φ (Reduced.E q) = e ∧ φ (Reduced.F q) = f ∧
      φ (Reduced.Khalf q) = s ∧ φ (Reduced.KhalfInv q) = s' := by
  refine ⟨Reduced.lift q e f s s' h₁ h₂ h₃ h₄ h₅, ⟨?_, ?_, ?_, ?_⟩, fun φ hφ => ?_⟩
  · exact Reduced.lift_E q e f s s' h₁ h₂ h₃ h₄ h₅
  · exact Reduced.lift_F q e f s s' h₁ h₂ h₃ h₄ h₅
  · exact Reduced.lift_Khalf q e f s s' h₁ h₂ h₃ h₄ h₅
  · exact Reduced.lift_KhalfInv q e f s s' h₁ h₂ h₃ h₄ h₅
  · refine Reduced.algHom_ext ?_ ?_ ?_
    · rw [hφ.1, Reduced.lift_E]
    · rw [hφ.2.1, Reduced.lift_F]
    · rw [hφ.2.2.1, Reduced.lift_Khalf]

/-- The elements `E`, `F`, `K^{1/2}`, `K^{-1/2}` of `Ũ_q sl₂` satisfy the relations of the
universal property. -/
theorem reduced_relations :
    Reduced.Khalf q * Reduced.KhalfInv q = 1 ∧ Reduced.KhalfInv q * Reduced.Khalf q = 1 ∧
      Reduced.E q * Reduced.Khalf q = ((q⁻¹ : Rˣ) : R) • (Reduced.Khalf q * Reduced.E q) ∧
      Reduced.F q * Reduced.Khalf q = (q : R) • (Reduced.Khalf q * Reduced.F q) ∧
      Reduced.E q * Reduced.F q - Reduced.F q * Reduced.E q =
        ⅟((q : R) - ((q⁻¹ : Rˣ) : R)) •
          (Reduced.Khalf q ^ 2 - Reduced.KhalfInv q ^ 2) :=
  ⟨Reduced.Khalf_mul_KhalfInv q, Reduced.KhalfInv_mul_Khalf q, Reduced.E_mul_Khalf q,
    Reduced.F_mul_Khalf q, Reduced.E_mul_F_sub_F_mul_E q⟩

end Double

/-! ### The subalgebra `U_q sl₂`: generators and relations -/

section Generators

variable (A : Rˣ) [Invertible (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R))]

/-- The classes of `E`, `F`, `K = (K^{1/2})²` and `K⁻¹ = (K^{-1/2})²` are in `U_q sl₂`. -/
theorem generators_mem :
    Reduced.E (A ^ 2) ∈ quantumSlTwo A ∧ Reduced.F (A ^ 2) ∈ quantumSlTwo A ∧
      Reduced.Khalf (A ^ 2) ^ 2 ∈ quantumSlTwo A ∧ Reduced.KhalfInv (A ^ 2) ^ 2 ∈ quantumSlTwo A :=
  ⟨Algebra.subset_adjoin (Or.inl rfl), Algebra.subset_adjoin (Or.inr (Or.inl rfl)),
    Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl))),
    Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- The element `E` of `U_q sl₂`. -/
noncomputable def genE : quantumSlTwo A :=
  ⟨Reduced.E (A ^ 2), (generators_mem A).1⟩

/-- The element `F` of `U_q sl₂`. -/
noncomputable def genF : quantumSlTwo A :=
  ⟨Reduced.F (A ^ 2), (generators_mem A).2.1⟩

/-- The element `K = (K^{1/2})²` of `U_q sl₂`. -/
noncomputable def genK : quantumSlTwo A :=
  ⟨Reduced.Khalf (A ^ 2) ^ 2, (generators_mem A).2.2.1⟩

/-- The element `K⁻¹ = (K^{-1/2})²` of `U_q sl₂`. -/
noncomputable def genKinv : quantumSlTwo A :=
  ⟨Reduced.KhalfInv (A ^ 2) ^ 2, (generators_mem A).2.2.2⟩

/-- `K K⁻¹ = 1 = K⁻¹ K` in `U_q sl₂`. -/
theorem K_mul_Kinv : genK A * genKinv A = 1 ∧ genKinv A * genK A = 1 :=
  ⟨Subtype.ext (Reduced.K_mul_Kinv _), Subtype.ext (Reduced.Kinv_mul_K _)⟩

/-- `K E = A⁴ E K` in `U_q sl₂`: this is `K E K⁻¹ = q² E` for `q = A²`. -/
theorem K_mul_E : genK A * genE A = (A : R) ^ 4 • (genE A * genK A) := by
  apply Subtype.ext
  change Reduced.Khalf (A ^ 2) ^ 2 * Reduced.E (A ^ 2) =
    (A : R) ^ 4 • (Reduced.E (A ^ 2) * Reduced.Khalf (A ^ 2) ^ 2)
  rw [Reduced.K_mul_E, Units.val_pow_eq_pow_val, ← pow_mul]

/-- `K F = A⁻⁴ F K` in `U_q sl₂`: this is `K F K⁻¹ = q⁻² F` for `q = A²`. -/
theorem K_mul_F :
    genK A * genF A = ((A⁻¹ : Rˣ) : R) ^ 4 • (genF A * genK A) := by
  apply Subtype.ext
  change Reduced.Khalf (A ^ 2) ^ 2 * Reduced.F (A ^ 2) =
    ((A⁻¹ : Rˣ) : R) ^ 4 • (Reduced.F (A ^ 2) * Reduced.Khalf (A ^ 2) ^ 2)
  rw [Reduced.K_mul_F, ← inv_pow, Units.val_pow_eq_pow_val, ← pow_mul]

/-- `E F - F E = (q - q⁻¹)⁻¹ (K - K⁻¹)` in `U_q sl₂`, for `q = A²`. -/
theorem E_mul_F_sub_F_mul_E :
    genE A * genF A - genF A * genE A =
      ⅟(((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) • (genK A - genKinv A) :=
  Subtype.ext (Reduced.E_mul_F_sub_F_mul_E (A ^ 2))

/-- `(A² - A⁻²) (E F - F E) = K - K⁻¹` in `U_q sl₂`: the coefficient of the last relation is
the inverse of `q - q⁻¹ = A² - A⁻²`. -/
theorem sub_smul_commutator :
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • (genE A * genF A - genF A * genE A) =
      genK A - genKinv A := by
  have h : (A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 =
      ((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R) := by simp
  rw [h, E_mul_F_sub_F_mul_E, smul_smul, mul_invOf_self, one_smul]

end Generators

/-! ### The subalgebra `U_q sl₂` is the quantum group in its standard presentation -/

section Field

variable {k : Type u} [Field k] (A : kˣ) [Invertible (((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k))]

/-- Over a field, `U_q sl₂` is isomorphic to the quantum group `QuantumGroup.QuantumSlTwo` of
`sl₂` at the parameter `q = A²`, the algebra presented by `E`, `F`, `K`, `K⁻¹` with the
relations `K K⁻¹ = 1 = K⁻¹ K`, `K E K⁻¹ = q² E`, `K F K⁻¹ = q⁻² F`,
`E F - F E = (K - K⁻¹) / (q - q⁻¹)`, by an isomorphism that sends generators to generators. -/
theorem exists_algEquiv_quantumSlTwo :
    ∃ e : QuantumSlTwo (A ^ 2) ≃ₐ[k] quantumSlTwo A,
      e (QuantumSlTwo.E (A ^ 2)) = genE A ∧ e (QuantumSlTwo.F (A ^ 2)) = genF A ∧
        e (QuantumSlTwo.K (A ^ 2)) = genK A ∧ e (QuantumSlTwo.Kinv (A ^ 2)) = genKinv A :=
  ⟨equivQuantumSlTwo A, Subtype.ext (by rw [coe_equivQuantumSlTwo, ofQuantumSlTwo_E]; rfl),
    Subtype.ext (by rw [coe_equivQuantumSlTwo, ofQuantumSlTwo_F]; rfl),
    Subtype.ext (by rw [coe_equivQuantumSlTwo, ofQuantumSlTwo_K]; rfl),
    Subtype.ext (by rw [coe_equivQuantumSlTwo, ofQuantumSlTwo_Kinv]; rfl)⟩

/-- The universal property of `U_q sl₂` over a field: elements `e`, `f`, `κ`, `κ'` of an algebra
with `κ κ' = 1 = κ' κ`, `κ e κ' = A⁴ e`, `κ f κ' = A⁻⁴ f` and
`e f - f e = (κ - κ') / (A² - A⁻²)` are the images of `E`, `F`, `K`, `K⁻¹` under exactly one
algebra map: `U_q sl₂` is presented by these generators and relations. -/
theorem existsUnique_algHom {B : Type v} [Ring B] [Algebra k B] (e f κ κ' : B)
    (h₁ : κ * κ' = 1) (h₂ : κ' * κ = 1) (h₃ : κ * e * κ' = (A : k) ^ 4 • e)
    (h₄ : κ * f * κ' = ((A⁻¹ : kˣ) : k) ^ 4 • f)
    (h₅ : e * f - f * e = ((A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2)⁻¹ • (κ - κ')) :
    ∃! φ : quantumSlTwo A →ₐ[k] B,
      φ (genE A) = e ∧ φ (genF A) = f ∧ φ (genK A) = κ ∧ φ (genKinv A) = κ' := by
  obtain ⟨ε, hE, hF, hK, hK'⟩ := exists_algEquiv_quantumSlTwo A
  have h₃' : κ * e * κ' = ((A ^ 2 : kˣ) : k) ^ 2 • e := by
    rw [h₃, Units.val_pow_eq_pow_val, ← pow_mul]
  have h₄' : κ * f * κ' = ((A ^ 2 : kˣ) : k) ^ (-2 : ℤ) • f := by
    rw [h₄, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, zpow_neg, inv_pow, zpow_ofNat,
      ← pow_mul]
  have h₅' : e * f - f * e =
      (((A ^ 2 : kˣ) : k) - ((A ^ 2 : kˣ) : k)⁻¹)⁻¹ • (κ - κ') := by
    rw [h₅, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow]
  refine ⟨(QuantumSlTwo.lift (A ^ 2) e f κ κ' h₁ h₂ h₃' h₄' h₅').comp ε.symm.toAlgHom,
    ⟨?_, ?_, ?_, ?_⟩, fun φ hφ => ?_⟩
  · rw [← hE]
    simp
  · rw [← hF]
    simp
  · rw [← hK]
    simp
  · rw [← hK']
    simp
  · have h : φ.comp ε.toAlgHom = QuantumSlTwo.lift (A ^ 2) e f κ κ' h₁ h₂ h₃' h₄' h₅' := by
      refine QuantumSlTwo.algHom_ext ?_ ?_ ?_
      · simp [hE, hφ.1]
      · simp [hF, hφ.2.1]
      · simp [hK, hφ.2.2.1]
    rw [← h]
    ext x
    simp

end Field

/-! ### What `U_q sl₂` is not -/

section Properties

variable (A : Rˣ) [Invertible (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R))]

/-- Over a ring in which `2 ≠ 0`, the element `K^{1/2}` of `Ũ_q sl₂` is not in `U_q sl₂`. -/
theorem Khalf_notMem (h2 : (2 : R) ≠ 0) :
    Reduced.Khalf (A ^ 2) ∉ quantumSlTwo A :=
  Khalf_notMem_quantumSlTwo A h2

/-- Over a ring in which `2 ≠ 0`, `U_q sl₂` is a proper subalgebra of `Ũ_q sl₂`. -/
theorem quantumSlTwo_ne_top (h2 : (2 : R) ≠ 0) : quantumSlTwo A ≠ ⊤ := fun h =>
  Khalf_notMem A h2 (h ▸ Algebra.mem_top)

/-! ### The two-dimensional representation -/

/-- `U_q sl₂` has a representation on `R²` in which `E`, `F` and `K` act by the matrices `e₁₂`,
`e₂₁` and `diag(A², A⁻²)`. -/
theorem exists_fundamentalRep :
    ∃ ρ : quantumSlTwo A →ₐ[R] Matrix (Fin 2) (Fin 2) R,
      ρ (genE A) = !![0, 1; 0, 0] ∧ ρ (genF A) = !![0, 0; 1, 0] ∧
        ρ (genK A) = !![(A : R) ^ 2, 0; 0, ((A⁻¹ : Rˣ) : R) ^ 2] := by
  refine ⟨(Reduced.fundamentalRep A).comp (quantumSlTwo A).val, ?_, ?_, ?_⟩
  · simp [genE, Reduced.fundamentalRep]
  · simp [genF, Reduced.fundamentalRep]
  · change Reduced.fundamentalRep A (Reduced.Khalf (A ^ 2) ^ 2) = _
    rw [map_pow, Reduced.fundamentalRep, Reduced.lift_Khalf]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two]

/-- When `R` is not the zero ring, `E` and `F` do not commute: `U_q sl₂` is not commutative. -/
theorem E_mul_F_ne [Nontrivial R] :
    genE A * genF A ≠ genF A * genE A := by
  obtain ⟨ρ, hE, hF, -⟩ := exists_fundamentalRep A
  intro hEF
  have h' := congrArg (fun x => ρ x 0 0) hEF
  simp [hE, hF] at h'

/-- When `R` is not the zero ring, `K ≠ 1` in `U_q sl₂`. -/
theorem K_ne_one [Nontrivial R] :
    genK A ≠ 1 := by
  obtain ⟨ρ, -, -, hK⟩ := exists_fundamentalRep A
  intro hK1
  have h0 : (A : R) ^ 2 = 1 := by
    simpa [hK] using congrArg (fun x => ρ x 0 0) hK1
  have h1 : ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    simpa [hK] using congrArg (fun x => ρ x 1 1) hK1
  apply (isUnit_of_invertible (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R))).ne_zero
  rw [Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val, h0, h1, sub_self]

end Properties

/-! ### An example over `ℂ` -/

/-- The unit `2` of `ℂ`. -/
noncomputable def two : ℂˣ :=
  Units.mk0 2 two_ne_zero

/-- For `A = 2` in `ℂ`, the number `q - q⁻¹ = 4 - 1/4` is invertible. -/
@[instance_reducible]
noncomputable def invertibleTwo : Invertible (((two ^ 2 : ℂˣ) : ℂ) - (((two ^ 2)⁻¹ : ℂˣ) : ℂ)) :=
  invertibleOfNonzero (by
    simp only [two, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_inv_eq_inv_val]
    norm_num)

attribute [local instance] invertibleTwo

/-- Over `ℂ` with `A = 2`, so `q = 4`: in the two-dimensional representation of `U_q sl₂`, `E`
and `F` act by `e₁₂` and `e₂₁`, `K` by `diag(4, 1/4)`, and `E F - F E` by `diag(1, -1)`. -/
theorem exists_rep_complex :
    ∃ ρ : quantumSlTwo two →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      ρ (genE two) = !![0, 1; 0, 0] ∧ ρ (genF two) = !![0, 0; 1, 0] ∧
        ρ (genK two) = !![4, 0; 0, 1 / 4] ∧
        ρ (genE two * genF two - genF two * genE two) = !![1, 0; 0, -1] := by
  obtain ⟨ρ, hE, hF, hK⟩ := exists_fundamentalRep two
  refine ⟨ρ, hE, hF, ?_, ?_⟩
  · rw [hK]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [two] <;> norm_num
  · rw [map_sub, map_mul, map_mul, hE, hF]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end QuantumGroup.SlTwoDoubleSanity
