import Canon.RingTheory.HopfAlgebra.Spherical.HopfLaws
import Canon.Lemmas.QuantumSl2Unrolled.FundamentalRep
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Tests for the Hopf structure of the restricted unrolled quantum group of `sl(2)`

* `eq_hopfStructure`, `hopfStructureExpPi_eq`: the structure is the only one with the values of
  Costantino, Geer and Patureau-Mirand, in the whole range `r ≥ 2`.
* `hopfStructure_antipode_antipode_E`, `hopfStructure_antipode_antipode_E_iff`,
  `hopfStructureExpPi_antipode_antipode_E`: the square of the antipode on `E` is `q² E` and no
  other multiple of `E`, in the whole range; over `ℂ` the scalar is `exp (π i / r)²`, so the
  structure is that of the root `exp (π i / r)` and not of its inverse.
* `hopfTwo`, `hopfThree`: the cases `r = 2` (`q = i`) and `r = 3` over `ℂ`; there `E ≠ 0`, at
  `r = 3` also `E ^ 2 ≠ 0`, the coproduct of `E ^ 2` has the Gaussian binomial `1 + q²` in the
  middle, and the antipode is not an involution: `S² E = q² E`.
* `hopfSeven_comul_E_sq`: the field with seven elements at `q = 3`, `r = 3`.
* `hopfThree_comul_E`, `hopfThree_comul_E_ne_flip`, `hopfThree_comul_mul`,
  `hopfThree_K_isGroupLike`, `hopfThree_antipode_K`, `hopfThree_counit_antipode_EF`: Mathlib's
  theory of bialgebras and Hopf algebras on `toBialgebra` and `toHopfAlgebra`; the coproduct is
  that of the sources and not the co-opposite one.
-/

namespace QuantumSl2.Restricted.HopfLawsSanity

open QuantumSl2 Restricted
open scoped TensorProduct

/-! ### The range `r ≥ 2` -/

/-- In the range of the sources every Hopf structure with the values of Costantino, Geer and
Patureau-Mirand is `hopfStructure`. -/
theorem eq_hopfStructure (k : Type) [Field k] (q : kˣ) (r : ℕ) (hr : 2 ≤ r)
    (hq : IsPrimitiveRoot (q : k) (2 * r)) (S : HopfStructure k q r) :
    S = hopfStructure hr hq :=
  Subsingleton.elim _ _

/-- Over `ℂ` at `q = exp (π i / r)`, for every `r ≥ 2`, the structure `hopfStructureExpPi` has
the coproduct, the counit and the antipode of `hopfStructure`. -/
theorem hopfStructureExpPi_eq (r : ℕ) (hr : 2 ≤ r)
    (hq : IsPrimitiveRoot ((qRootUnit r : ℂˣ) : ℂ) (2 * r)) :
    (hopfStructureExpPi r hr).comul = (hopfStructure hr hq).comul ∧
      (hopfStructureExpPi r hr).counit = (hopfStructure hr hq).counit ∧
      (hopfStructureExpPi r hr).antipode = (hopfStructure hr hq).antipode :=
  ⟨rfl, rfl, rfl⟩

/-- The coproduct of `hopfStructure` sends `E ^ r` to zero although `Δ E = 1 ⊗ E + E ⊗ K` is a
sum of two terms: for `r ≥ 2` and `q` a primitive `2r`-th root of unity the mixed terms
cancel. -/
theorem hopfStructure_comul_E_pow (k : Type) [Field k] (q : kˣ) (r : ℕ) (hr : 2 ≤ r)
    (hq : IsPrimitiveRoot (q : k) (2 * r)) :
    (1 ⊗ₜ[k] gen .E + gen .E ⊗ₜ[k] gen .K : Restricted k q r ⊗[k] Restricted k q r) ^ r = 0 := by
  rw [← (hopfStructure (k := k) hr hq).comul_E, ← map_pow, E_pow (k := k) (q := q) (r := r),
    map_zero]

/-- The square of the antipode of `hopfStructure` on `E`, in the whole range: `S² E = q² E`, the
conjugate `K E K⁻¹`, for every `r ≥ 2` and every primitive `2r`-th root of unity `q`. The Hopf
structure of the algebra at the inverse root `q⁻¹` has `S² E = q⁻² E` instead. -/
theorem hopfStructure_antipode_antipode_E (k : Type) [Field k] (q : kˣ) (r : ℕ) (hr : 2 ≤ r)
    (hq : IsPrimitiveRoot (q : k) (2 * r)) :
    MulOpposite.unop ((hopfStructure hr hq).antipode
      (MulOpposite.unop ((hopfStructure hr hq).antipode (gen .E : Restricted k q r)))) =
        ((q : k) ^ 2) • gen .E :=
  (hopfStructure hr hq).antipode_antipode_E

/-- The scalar of `S²` on `E` is determined: in the range of the sources `E ≠ 0`, so `S² E` is
the multiple `c E` only for `c = q²`. -/
theorem hopfStructure_antipode_antipode_E_iff (k : Type) [Field k] (q : kˣ) (r : ℕ)
    (hr : 2 ≤ r) (hq : IsPrimitiveRoot (q : k) (2 * r)) (c : k) :
    MulOpposite.unop ((hopfStructure hr hq).antipode
      (MulOpposite.unop ((hopfStructure hr hq).antipode (gen .E : Restricted k q r)))) =
        c • gen .E ↔ c = (q : k) ^ 2 := by
  rw [(hopfStructure hr hq).antipode_antipode_E]
  have hq2 : (q : k) ^ 2 ≠ 1 := hq.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  exact ⟨fun h => (smul_gen_E_injective hr hq2 h).symm, fun h => by rw [h]⟩

/-- Over `ℂ` the structure `hopfStructureExpPi` is that of the root `exp (π i / r)`, not that of
the inverse root `exp (-π i / r)`: `S² E = exp (π i / r)² E`. -/
theorem hopfStructureExpPi_antipode_antipode_E (r : ℕ) (hr : 2 ≤ r) :
    MulOpposite.unop ((hopfStructureExpPi r hr).antipode
      (MulOpposite.unop ((hopfStructureExpPi r hr).antipode
        (gen .E : Restricted ℂ (qRootUnit r) r)))) =
      (Complex.exp (Real.pi * Complex.I / r) ^ 2) • gen .E := by
  have hq : ((qRootUnit r : ℂˣ) : ℂ) = Complex.exp (Real.pi * Complex.I / r) := by
    rw [qRootUnit, Units.val_mk0, qPow, mul_one]
  rw [(hopfStructureExpPi r hr).antipode_antipode_E, hq]

/-! ### The case `r = 2` over `ℂ`: `q = i` -/

/-- The Hopf structure over `ℂ` at `r = 2`, where `q = exp (π i / 2) = i`: the smallest case of
the sources. -/
noncomputable def hopfTwo : HopfStructure ℂ (qRootUnit 2) 2 :=
  hopfStructureExpPi 2 le_rfl

/-- At `r = 2` the parameter is a square root of `-1`. -/
theorem qRootUnit_two_sq : ((qRootUnit 2 : ℂˣ) : ℂ) ^ 2 = -1 := by
  have h := isPrimitiveRoot_qRootUnit (by norm_num : (2 : ℕ) ≠ 0)
  have h4 : ((qRootUnit 2 : ℂˣ) : ℂ) ^ 4 = 1 := h.pow_eq_one
  have h2 : ((qRootUnit 2 : ℂˣ) : ℂ) ^ 2 ≠ 1 :=
    h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h3 : (((qRootUnit 2 : ℂˣ) : ℂ) ^ 2 - 1) * (((qRootUnit 2 : ℂˣ) : ℂ) ^ 2 + 1) = 0 := by
    linear_combination h4
  rcases mul_eq_zero.mp h3 with h5 | h5
  · exact absurd (sub_eq_zero.mp h5) h2
  · exact eq_neg_of_add_eq_zero_left h5

/-- At `r = 2`, `q = i`: the coproduct of `E ^ 2` is `1 ⊗ E² + (1 + q²) E ⊗ E K + E² ⊗ K²` with
`1 + q² = 0`; the outer terms vanish with `E ^ 2`. -/
theorem hopfTwo_comul_E_sq :
    hopfTwo.comul (gen .E ^ 2) =
      1 ⊗ₜ (gen .E * gen .E) + (1 + ((qRootUnit 2 : ℂˣ) : ℂ) ^ 2) • (gen .E ⊗ₜ (gen .E * gen .K)) +
        (gen .E * gen .E) ⊗ₜ (gen .K * gen .K) ∧
      (1 + ((qRootUnit 2 : ℂˣ) : ℂ) ^ 2) = 0 := by
  refine ⟨?_, by rw [qRootUnit_two_sq]; ring⟩
  rw [map_pow, hopfTwo.comul_E, pow_two]
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, KE,
    TensorProduct.tmul_smul]
  module

/-! ### The case `r = 3` over `ℂ` -/

/-- The Hopf structure over `ℂ` at `r = 3`, `q = exp (π i / 3)`. -/
noncomputable def hopfThree : HopfStructure ℂ (qRootUnit 3) 3 :=
  hopfStructureExpPi 3 (by norm_num)

/-- At `r = 3`: `Δ (E ^ 2) = 1 ⊗ E² + (1 + q²) E ⊗ E K + E² ⊗ K²`. The middle coefficient is the
Gaussian binomial `1 + q²`, from `(E ⊗ K) (1 ⊗ E) = q² (1 ⊗ E) (E ⊗ K)`; a coproduct
`1 ⊗ E + E ⊗ 1` would give `2 E ⊗ E` there, and `K E = q⁻² E K` would give `1 + q⁻²`. -/
theorem hopfThree_comul_E_sq :
    hopfThree.comul (gen .E ^ 2) =
      1 ⊗ₜ (gen .E * gen .E) + (1 + ((qRootUnit 3 : ℂˣ) : ℂ) ^ 2) • (gen .E ⊗ₜ (gen .E * gen .K)) +
        (gen .E * gen .E) ⊗ₜ (gen .K * gen .K) := by
  rw [map_pow, hopfThree.comul_E, pow_two]
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, KE,
    TensorProduct.tmul_smul]
  module

/-- At `r = 3` the square of the antipode on `E` is `S² E = K E K⁻¹ = q² E`, so the antipode is
not an involution; an antipode `S E = -E` would give `S² E = E`. -/
theorem hopfThree_antipode_antipode_E :
    MulOpposite.unop (hopfThree.antipode (MulOpposite.unop (hopfThree.antipode (gen .E)))) =
      (((qRootUnit 3 : ℂˣ) : ℂ) ^ 2) • gen .E := by
  rw [hopfThree.antipode_E, MulOpposite.unop_op, neg_eq_smul, map_smul, map_mul,
    hopfThree.antipode_E, hopfThree.antipode_Kinv, MulOpposite.unop_smul, MulOpposite.unop_mul,
    MulOpposite.unop_op, MulOpposite.unop_op, neg_eq_smul, mul_smul_comm, smul_smul,
    ← mul_assoc, KEKinv]
  norm_num

/-- `q - q⁻¹ ≠ 0` at `q = exp (π i / 3)`. -/
theorem qRootUnit_three_sub_inv_ne_zero :
    ((qRootUnit 3 : ℂˣ) : ℂ) - ((qRootUnit 3)⁻¹ : ℂˣ) ≠ 0 := by
  intro h
  have h2 : ((qRootUnit 3 : ℂˣ) : ℂ) ^ 2 = 1 := by
    have := congrArg (· * ((qRootUnit 3 : ℂˣ) : ℂ)) (sub_eq_zero.mp h)
    simpa [pow_two] using this
  exact (isPrimitiveRoot_qRootUnit (by norm_num : (3 : ℕ) ≠ 0)).pow_ne_one_of_pos_of_lt
    (by norm_num : (2 : ℕ) ≠ 0) (by norm_num) h2

/-- At `r = 3`, `E ≠ 0`: the two-dimensional representation with `E`, `F` the matrix units,
`K = diag (q, q⁻¹)` and `H = diag (1, -1)` respects the relations. -/
theorem gen_E_ne_zero_three : (gen .E : Restricted ℂ (qRootUnit 3) 3) ≠ 0 := by
  intro h
  have hne := qRootUnit_three_sub_inv_ne_zero
  set a : ℂ := ((qRootUnit 3 : ℂˣ) : ℂ) with ha
  set b : ℂ := (((qRootUnit 3)⁻¹ : ℂˣ) : ℂ) with hb
  have hab : a * b = 1 := by rw [ha, hb, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hba : b * a = 1 := by rw [mul_comm, hab]
  let m : GeneratorH → Matrix (Fin 2) (Fin 2) ℂ := fun
    | .E => !![0, 1; 0, 0]
    | .F => !![0, 0; 1, 0]
    | .K => !![a, 0; 0, b]
    | .Kinv => !![b, 0; 0, a]
    | .H => !![1, 0; 0, -1]
  let ρ : Restricted ℂ (qRootUnit 3) 3 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ m, fun x y hxy => by
      cases hxy <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [m, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, hab, hba, ← ha, ← hb] <;>
          norm_num <;>
          first
            | rw [inv_mul_cancel₀ hne]
            | rw [← neg_sub a b, mul_neg, inv_mul_cancel₀ hne]⟩
  have h1 : ρ (gen .E) = !![0, 1; 0, 0] := by simp [ρ, m, gen]
  rw [h, map_zero] at h1
  simpa using congrFun (congrFun h1 0) 1

/-- At `r = 3`, `E ^ 2 ≠ 0`: the quotient is by `E ^ 3`, not by `E ^ 2`. The witness is the
three-dimensional module with `H = diag (2, 0, -2)`, `K = diag (q², 1, q⁻²)`, `F` the lowering
matrix and `E` the raising matrix with entries `q + q⁻¹ ≠ 0`. -/
theorem gen_E_sq_ne_zero_three : (gen .E : Restricted ℂ (qRootUnit 3) 3) ^ 2 ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ : ∃ a : ℂ, ((qRootUnit 3 : ℂˣ) : ℂ) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, (((qRootUnit 3)⁻¹ : ℂˣ) : ℂ) = b := ⟨_, rfl⟩
  have hab : a * b = 1 := by rw [← ha, ← hb, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hne : a - b ≠ 0 := by rw [← ha, ← hb]; exact qRootUnit_three_sub_inv_ne_zero
  have hsum : a + b ≠ 0 := by
    intro h0
    have h2 : a ^ 2 = -1 := by linear_combination a * h0 - hab
    have h4 : ((qRootUnit 3 : ℂˣ) : ℂ) ^ 4 = 1 := by
      rw [ha, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]
      norm_num
    exact (isPrimitiveRoot_qRootUnit (by norm_num : (3 : ℕ) ≠ 0)).pow_ne_one_of_pos_of_lt
      (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) h4
  have he : (a - b)⁻¹ * (a ^ 2 - b ^ 2) ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, ← mul_assoc, inv_mul_cancel₀ hne,
      one_mul]
    exact hsum
  let m : GeneratorH → Matrix (Fin 3) (Fin 3) ℂ := fun
    | .E => !![0, (a - b)⁻¹ * (a ^ 2 - b ^ 2), 0; 0, 0, (a - b)⁻¹ * (a ^ 2 - b ^ 2); 0, 0, 0]
    | .F => !![0, 0, 0; 1, 0, 0; 0, 1, 0]
    | .K => !![a ^ 2, 0, 0; 0, 1, 0; 0, 0, b ^ 2]
    | .Kinv => !![b ^ 2, 0, 0; 0, 1, 0; 0, 0, a ^ 2]
    | .H => !![2, 0, 0; 0, 0, 0; 0, 0, -2]
  let ρ : Restricted ℂ (qRootUnit 3) 3 →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ m, fun x y hxy => by
      cases hxy <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [m, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, ha, hb] <;>
          first
            | ring1
            | linear_combination (a * b + 1) * hab⟩
  have h1 : ρ (gen .E ^ 2) 0 2 = ((a - b)⁻¹ * (a ^ 2 - b ^ 2)) ^ 2 := by
    simp [ρ, m, gen, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  rw [h, map_zero] at h1
  exact pow_ne_zero 2 he (by simpa using h1.symm)

/-- At `r = 3` the coproduct of `E` is not zero: the counit recovers `E ≠ 0` from it. -/
theorem hopfThree_comul_E_ne_zero : hopfThree.comul (gen .E) ≠ 0 := by
  intro h
  have h' := congrArg (Algebra.TensorProduct.lid ℂ (Restricted ℂ (qRootUnit 3) 3) ∘
    Algebra.TensorProduct.map hopfThree.counit (AlgHom.id ℂ _)) h
  have hc := DFunLike.congr_fun hopfThree.counit_comul_left (gen .E)
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply] at hc
  simp only [Function.comp_apply, map_zero, hc, Algebra.TensorProduct.lid_tmul, one_smul] at h'
  exact gen_E_ne_zero_three h'

/-- At `r = 3` the left antipode law at `E F`: `μ (S ⊗ id) Δ (E F) = ε (E F) 1 = 0`. -/
theorem hopfThree_antipode_left_EF :
    LinearMap.mul' ℂ (Restricted ℂ (qRootUnit 3) 3)
      (((MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ
        hopfThree.antipode.toLinearMap).rTensor _ (hopfThree.comul (gen .E * gen .F))) = 0 := by
  have h := DFunLike.congr_fun hopfThree.antipode_left (gen .E * gen .F)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply] at h
  exact h.trans (by
    rw [Algebra.linearMap_apply, map_mul, hopfThree.counit_E, zero_mul, map_zero])

/-! ### Mathlib's bialgebras and Hopf algebras -/

section Bialgebra

/-- Mathlib's bialgebra on the algebra at `r = 3`: the structure `hopfThree.toBialgebra`. -/
noncomputable abbrev bialgebraThree : Bialgebra ℂ (Restricted ℂ (qRootUnit 3) 3) :=
  hopfThree.toBialgebra

attribute [local instance] bialgebraThree

/-- In Mathlib's bialgebra `hopfThree.toBialgebra` the coproduct is multiplicative, and its
value on `E F` is the product of the values of Costantino, Geer and Patureau-Mirand. -/
theorem hopfThree_comul_mul :
    Bialgebra.comulAlgHom ℂ (Restricted ℂ (qRootUnit 3) 3) (gen .E * gen .F) =
      (1 ⊗ₜ gen .E + gen .E ⊗ₜ gen .K) * (gen .Kinv ⊗ₜ gen .F + gen .F ⊗ₜ 1) := by
  rw [map_mul]
  exact congrArg₂ (· * ·) hopfThree.comul_E hopfThree.comul_F

/-- In Mathlib's bialgebra `hopfThree.toBialgebra` the coproduct of `E` is `1 ⊗ E + E ⊗ K`, with
`K` to the right of `E`; the co-opposite bialgebra has `E ⊗ 1 + K ⊗ E` here. -/
theorem hopfThree_comul_E :
    Coalgebra.comul (R := ℂ) (gen .E : Restricted ℂ (qRootUnit 3) 3) =
      1 ⊗ₜ gen .E + gen .E ⊗ₜ gen .K :=
  hopfThree.comul_E

/-- The bialgebra `hopfThree.toBialgebra` is not cocommutative: the coproduct of `E` is not its
flip `E ⊗ 1 + K ⊗ E`, the value in the co-opposite bialgebra. -/
theorem hopfThree_comul_E_ne_flip :
    Coalgebra.comul (R := ℂ) (gen .E : Restricted ℂ (qRootUnit 3) 3) ≠
      gen .E ⊗ₜ 1 + gen .K ⊗ₜ gen .E :=
  hopfThree_comul_E.trans_ne (one_tmul_gen_E_add_ne_flip (by norm_num)
    ((isPrimitiveRoot_qRootUnit (by norm_num : (3 : ℕ) ≠ 0)).pow_ne_one_of_pos_of_lt
      (by norm_num) (by norm_num)))

/-- In Mathlib's bialgebra `hopfThree.toBialgebra` the counit is the algebra map with
`ε K = 1` and `ε E = 0`. -/
theorem hopfThree_counitAlgHom :
    Bialgebra.counitAlgHom ℂ (Restricted ℂ (qRootUnit 3) 3) (gen .K) = 1 ∧
      Bialgebra.counitAlgHom ℂ (Restricted ℂ (qRootUnit 3) 3) (gen .K * gen .E) = 0 := by
  refine ⟨hopfThree.counit_K, ?_⟩
  rw [map_mul]
  exact (congrArg₂ (· * ·) hopfThree.counit_K hopfThree.counit_E).trans (mul_zero _)

end Bialgebra

section HopfAlgebra

/-- Mathlib's Hopf algebra on the algebra at `r = 3`: the structure `hopfThree.toHopfAlgebra`. -/
noncomputable abbrev hopfAlgebraThree : HopfAlgebra ℂ (Restricted ℂ (qRootUnit 3) 3) :=
  hopfThree.toHopfAlgebra

attribute [local instance] hopfAlgebraThree

/-- In Mathlib's Hopf algebra `hopfThree.toHopfAlgebra`, `K` is group-like: `ε K = 1` and
`Δ K = K ⊗ K`. -/
theorem hopfThree_K_isGroupLike :
    IsGroupLikeElem ℂ (gen .K : Restricted ℂ (qRootUnit 3) 3) :=
  ⟨hopfThree.counit_K, hopfThree.comul_K⟩

/-- Mathlib's theory of group-like elements on `hopfThree.toHopfAlgebra`: `S K * K = 1` and
`S (S K) = K`, from the Hopf laws and not from the value `S K = K⁻¹`. -/
theorem hopfThree_antipode_K :
    HopfAlgebra.antipode ℂ (gen .K : Restricted ℂ (qRootUnit 3) 3) * gen .K = 1 ∧
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (gen .K : Restricted ℂ (qRootUnit 3) 3)) =
        gen .K :=
  ⟨hopfThree_K_isGroupLike.antipode_mul_cancel, hopfThree_K_isGroupLike.antipode_antipode⟩

/-- The antipode of Mathlib's Hopf algebra `hopfThree.toHopfAlgebra` on `E` is `-E K⁻¹`. -/
theorem hopfThree_antipode_E :
    HopfAlgebra.antipode ℂ (gen .E : Restricted ℂ (qRootUnit 3) 3) = -(gen .E * gen .Kinv) :=
  congrArg MulOpposite.unop hopfThree.antipode_E

/-- Mathlib's `HopfAlgebra.counit_antipode` on `hopfThree.toHopfAlgebra`, at `E F`:
`ε (S (E F)) = ε (E F) = 0`. -/
theorem hopfThree_counit_antipode_EF :
    Coalgebra.counit (R := ℂ)
      (HopfAlgebra.antipode ℂ (gen .E * gen .F : Restricted ℂ (qRootUnit 3) 3)) = 0 := by
  rw [HopfAlgebra.counit_antipode]
  change hopfThree.counit (gen .E * gen .F) = 0
  rw [map_mul, hopfThree.counit_E, zero_mul]

end HopfAlgebra

/-! ### The field with seven elements -/

section Seven

/-- `7` is prime. -/
theorem fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

attribute [local instance] fact_prime_seven

/-- The unit `3` of the field with seven elements, with inverse `5`. -/
def qSeven : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

/-- `3` is a primitive sixth root of unity in the field with seven elements: `3² = 2`,
`3³ = 6`, `3⁶ = 1`. -/
theorem isPrimitiveRoot_qSeven : IsPrimitiveRoot ((qSeven : (ZMod 7)ˣ) : ZMod 7) (2 * 3) :=
  IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l hl0 hl h => by
    interval_cases l <;> revert h <;> decide

/-- `hopfStructure` over the field with seven elements at `q = 3`, `r = 3`: the coproduct of
`E ^ 2` has middle coefficient `1 + q² = 3`. -/
theorem hopfSeven_comul_E_sq :
    (hopfStructure (k := ZMod 7) (q := qSeven) (r := 3) (by norm_num)
      isPrimitiveRoot_qSeven).comul (gen .E ^ 2) =
      1 ⊗ₜ (gen .E * gen .E) + (3 : ZMod 7) • (gen .E ⊗ₜ (gen .E * gen .K)) +
        (gen .E * gen .E) ⊗ₜ (gen .K * gen .K) := by
  rw [map_pow, HopfStructure.comul_E, pow_two]
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, KE,
    TensorProduct.tmul_smul, show ((qSeven : (ZMod 7)ˣ) : ZMod 7) ^ 2 = 2 by decide]
  module

end Seven

end QuantumSl2.Restricted.HopfLawsSanity
