/-
Tests for the quantum group over `ℚ(q)`.
-/
import Canon.StandardForms.CanonicalBasis.RationalQuantumGroup
import Canon.QuantumGroup.RootLattice
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.Crystal.LusztigString
import Canon.Lemmas.StandardForms.CanonicalBasis.RootDatumRelations
import Canon.LinearAlgebra.RootSystem.RootDatumOfType
import Mathlib.Algebra.FreeAlgebra.Cardinality
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Data.Rat.Encodable
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Tests for the quantum group over `ℚ(q)`

The tests are about the algebra alone: its generators are written `Uq.E _ _ R i`, with field and
parameter those of the algebra, and the scalars are written with the variable `RatFunc.X`.

* For all lattice data: generation and `K_μ E_i = q ^ ⟨μ, i'⟩ E_i K_μ`.
* For `𝔰𝔩₂` with the root lattice: `K E = q² E K`, the commutator of `E` and `F` with the
  denominator `q - q⁻¹`, the vector representation `K ↦ diag (q, q⁻¹)`, and the algebra is not
  commutative; it is countable, as `ℚ(q)` is and the generators are finitely many up to powers.
* For a root datum `(Y, X)` of any Cartan datum, with `⟨i, j_X⟩` the Cartan matrix, the algebra is
  presented by the relations i) to v) of the source, with `q_i = q ^ d_i`; for type `B₂` they are
  written out.
* A torus on an uncountable group of lattice data has an uncountable algebra: distinct `μ` give
  distinct `K_μ`, for `μ` in the group of the data and not only in the root lattice.
-/

noncomputable section

namespace StandardForms.CanonicalBasis.RationalQuantumGroupSanity

open QuantumGroup

/-- The lattice data of `U_q(𝔰𝔩₂)` with the root lattice. -/
abbrev slTwoData : LatticeDatum (CartanDatum.typeA 1) (Fin 1 →₀ ℤ) :=
  RootDatum.rootLattice (CartanDatum.typeA 1)

/-- The simple root of `𝔰𝔩₂`, the index of the generator `K`. -/
abbrev simpleRoot : Fin 1 →₀ ℤ :=
  slTwoData.root 0

/-- The generators generate. -/
theorem generators {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ]
    (R : LatticeDatum C Λ) :
    Algebra.adjoin (RatFunc ℚ)
      (Set.range (fun i => (Uq.E _ _ R i : RationalQuantumGroup R)) ∪
        Set.range (fun i => (Uq.F _ _ R i : RationalQuantumGroup R)) ∪
        Set.range (fun μ => (Uq.K _ _ R μ : RationalQuantumGroup R))) = ⊤ :=
  Uq.adjoin_generators

/-- `K_μ E_i = q ^ ⟨μ, i'⟩ E_i K_μ`, with `q` the variable. -/
theorem K_mul_E {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ]
    (R : LatticeDatum C Λ) (μ : Λ) (i : I) :
    (Uq.K _ _ R μ * Uq.E _ _ R i : RationalQuantumGroup R) =
      ((RatFunc.X : RatFunc ℚ) ^ R.pairing i μ) • (Uq.E _ _ R i * Uq.K _ _ R μ) := by
  rw [Uq.K_mul_E, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The parameter is the variable of `ℚ(q)`, the generic parameter of the integral forms. -/
theorem parameter_eq :
    ((parameter : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ∧ parameter = genericParameter ℚ :=
  ⟨rfl, Units.ext rfl⟩

/-- The parameter is not a root of unity: `parameter ^ n` has degree `n`. -/
theorem intDegree_parameter_pow (n : ℕ) :
    (((parameter : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ n).intDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n (Units.ne_zero _)) (Units.ne_zero _), ih]
    simp

/-- Lattice data without roots on the group of all sequences of integers. -/
abbrev torusData : LatticeDatum (CartanDatum.typeA 0) (ℕ → ℤ) :=
  LatticeDatum.mk (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0

/-- `K_μ` is defined for every `μ` of the group of the data and they are distinct: on an
uncountable group the algebra is uncountable. -/
theorem uncountable_torus : Uncountable (RationalQuantumGroup torusData) :=
  have : Uncountable (ℕ → ℤ) :=
    (uncountable_iff_not_countable _).2 fun h => by
      obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → ℤ)
      obtain ⟨n, hn⟩ := hg fun n => g n n + 1
      exact absurd (congrFun hn n) (by simp)
  Function.Injective.uncountable
    (Uq.K_injective (RatFunc ℚ) parameter torusData)

/-- Over `ℚ(q)`, with finitely many roots and a countable group, the algebra is countable. -/
theorem countable_slTwo : Countable (RationalQuantumGroup slTwoData) := by
  have : Countable (Polynomial ℚ) :=
    Cardinal.mk_le_aleph0_iff.1
      (Polynomial.cardinalMk_le_max.trans (by simp))
  have : Countable (RatFunc ℚ) :=
    (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℚ))
      (S := RatFunc ℚ)).countable
  have hfree : Countable (FreeAlgebra (RatFunc ℚ) (Fin 1 ⊕ Fin 1 ⊕ (Fin 1 →₀ ℤ))) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine (FreeAlgebra.cardinalMk_le_max_lift _ _).trans ?_
    simp [Cardinal.mk_le_aleph0]
  exact (RingQuot.mkAlgHom_surjective (RatFunc ℚ)
    (Uq.Rel (RatFunc ℚ) parameter slTwoData)).countable

/-- The pairing of the simple root of `𝔰𝔩₂` with itself is `2`. -/
theorem pairing_simpleRoot : slTwoData.pairing 0 simpleRoot = 2 := by
  rw [simpleRoot, slTwoData.pairing_root]
  rfl

/-- In `U_q(𝔰𝔩₂)` one has `K E = q² E K`. -/
theorem slTwo_K_mul_E :
    (Uq.K _ _ slTwoData simpleRoot * Uq.E _ _ slTwoData 0 : RationalQuantumGroup slTwoData) =
      ((RatFunc.X : RatFunc ℚ) ^ 2) • (Uq.E _ _ slTwoData 0 * Uq.K _ _ slTwoData simpleRoot) := by
  rw [K_mul_E, pairing_simpleRoot]
  rfl

/-- In `U_q(𝔰𝔩₂)` one has `E F - F E = (q - q⁻¹)⁻¹ (K - K⁻¹)`. -/
theorem slTwo_E_mul_F_sub :
    (Uq.E _ _ slTwoData 0 * Uq.F _ _ slTwoData 0 -
        Uq.F _ _ slTwoData 0 * Uq.E _ _ slTwoData 0 : RationalQuantumGroup slTwoData) =
      ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹)⁻¹ •
        (Uq.K _ _ slTwoData simpleRoot - Uq.K _ _ slTwoData (-simpleRoot)) := by
  rw [Uq.E_mul_F_sub]
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0]

/-- The variable is not its own inverse. -/
theorem denominator_ne_zero :
    ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
        (CartanDatum.typeA 1).d default : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
        (CartanDatum.typeA 1).d default)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 :=
  val_sub_val_inv_ne_zero _ fun n hn =>
    pow_zpow_eq_one _ ratFuncX_zpow_eq_one ((CartanDatum.typeA 1).d_pos default).ne' n hn

/-- `U_q(𝔰𝔩₂)` has the vector representation `E ↦ e₀₁`, `F ↦ e₁₀`, `K ↦ diag (q, q⁻¹)`. -/
theorem slTwo_vectorRepresentation :
    ∃ φ : RationalQuantumGroup slTwoData →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ),
      φ (Uq.E _ _ slTwoData 0) = !![0, 1; 0, 0] ∧
      φ (Uq.F _ _ slTwoData 0) = !![0, 0; 1, 0] ∧
      φ (Uq.K _ _ slTwoData simpleRoot) = !![RatFunc.X, 0; 0, RatFunc.X⁻¹] := by
  refine ⟨Sl2Weyl.rootLatticeRep _ 1 denominator_ne_zero, ?_, ?_, ?_⟩
  · rw [Sl2Weyl.rootLatticeRep_E]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.E_apply, qInt_one]
  · rw [Sl2Weyl.rootLatticeRep_F]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.F_apply, qInt_one]
  · refine (Sl2Weyl.rootLatticeRep_K_root _ 1 denominator_ne_zero).trans ?_
    have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.K, hd]

/-- `K` and `E` do not commute. -/
theorem slTwo_K_mul_E_ne :
    (Uq.K _ _ slTwoData simpleRoot * Uq.E _ _ slTwoData 0 : RationalQuantumGroup slTwoData) ≠
      Uq.E _ _ slTwoData 0 * Uq.K _ _ slTwoData simpleRoot := by
  intro h
  obtain ⟨φ, hE, -, hK⟩ := slTwo_vectorRepresentation
  have h01 := congrFun (congrFun (congrArg φ h) 0) 1
  simp only [map_mul, hE, hK, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hX : (RatFunc.X : RatFunc ℚ) = RatFunc.X⁻¹ := by simpa using h01
  have h2 := congrArg RatFunc.intDegree hX
  rw [RatFunc.intDegree_inv, RatFunc.intDegree_X] at h2
  norm_num at h2

/-- `U_q(𝔰𝔩₂)` over `ℚ(q)` is not commutative. -/
theorem slTwo_not_commutative :
    ∃ x y : RationalQuantumGroup slTwoData, x * y ≠ y * x :=
  ⟨_, _, slTwo_K_mul_E_ne⟩

/-! ### Root data -/

section RootDatum

variable {I : Type*} {C : CartanDatum I} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
  (D : C.cartan.RootDatumOfType X Y)

/-- The lattice data of a root datum `(Y, X)`, in which `⟨i, j_X⟩` is the Cartan matrix `a_ij`: the
elements `d_i i` of `Y`, whose pairings with the `j_X` are `d_i a_ij`. -/
abbrev rootDatumData : LatticeDatum C Y :=
  LatticeDatum.mk (fun i => C.d i • D.coroot i)
    (fun j => (D.pairing.flip (D.root j)).toAddMonoidHom) fun i j => by
      simp [D.pairing_coroot_root]

/-- The relations i) to v) of the quantum group of a root datum, for elements of an algebra over
`ℚ(q)`, with `q_i = q ^ d_i`, `K̃_i = K_{d_i i}` and the divided powers `x ^ n / [n]_{q_i}!`. -/
def SatisfiesRelations {B : Type*} [Ring B] [Algebra (RatFunc ℚ) B] (E F : I → B) (K : Y → B) :
    Prop :=
  (K 0 = 1 ∧ ∀ μ ν, K μ * K ν = K (μ + ν)) ∧
  (∀ μ i, K μ * E i = (RatFunc.X : RatFunc ℚ) ^ D.pairing μ (D.root i) • (E i * K μ)) ∧
  (∀ μ i, K μ * F i = (RatFunc.X : RatFunc ℚ) ^ (-D.pairing μ (D.root i)) • (F i * K μ)) ∧
  (∀ i, E i * F i - F i * E i =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        (K (C.d i • D.coroot i) - K (-(C.d i • D.coroot i)))) ∧
  (∀ i j, i ≠ j → E i * F j = F j * E i) ∧
  ∀ i j, i ≠ j → ∀ x ∈ ({E, F} : Set (I → B)),
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (1 - C.cartan i j).toNat, (-1 : RatFunc ℚ) ^ p.1 •
      (dividedPowerB (parameter ^ C.d i) (x i) p.1 * x j *
        dividedPowerB (parameter ^ C.d i) (x i) p.2) = 0

/-- The quantum group over `ℚ(q)` with the lattice data of a root datum is presented by the
relations i) to v) of the source: elements of an algebra satisfy them exactly when they are the
values of a map of algebras on the generators, and that map is unique. -/
theorem satisfiesRelations_iff {B : Type*} [Ring B] [Algebra (RatFunc ℚ) B] (E F : I → B)
    (K : Y → B) : SatisfiesRelations D E F K ↔
      ∃! φ : RationalQuantumGroup (rootDatumData D) →ₐ[RatFunc ℚ] B,
        (∀ i, φ (Uq.E _ _ _ i) = E i) ∧ (∀ i, φ (Uq.F _ _ _ i) = F i) ∧
          ∀ μ, φ (Uq.K _ _ _ μ) = K μ := by
  have hv : ∀ i n, qFactorial (parameter ^ C.d i) n ≠ 0 := fun i n =>
    qFactorial_X_pow_ne_zero (C.d_pos i) n
  have hd : ∀ i, (((parameter ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((parameter ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ := fun i => by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0]
  have hz : ∀ n : ℤ, ((parameter ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ n := fun n => by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  constructor
  · rintro ⟨⟨hK0, hKK⟩, hKE, hKF, hEF, hEF', hS⟩
    have hS' : ∀ x ∈ ({E, F} : Set (I → B)), ∀ i j, i ≠ j →
        qSerre (RatFunc ℚ) (parameter ^ C.d i) (C.serreExp i j) (x i) (x j) = 0 :=
      fun x hx i j hij => (qSerre_eq_zero_iff_sum_dividedPower (hv i) _ _ _).2 (hS i j hij x hx)
    refine ⟨Uq.lift E F K hK0 hKK (fun μ i => ?_) (fun μ i => ?_) (fun i => ?_) hEF'
      (hS' E (by simp)) (hS' F (by simp)), ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩, fun ψ hψ => ?_⟩
    · rw [hz]; exact hKE μ i
    · rw [hz]; exact hKF μ i
    · rw [hd]; exact hEF i
    · exact Uq.lift_E ..
    · exact Uq.lift_F ..
    · exact Uq.lift_K ..
    · exact Uq.hom_ext (fun i => (hψ.1 i).trans (Uq.lift_E ..).symm)
        (fun i => (hψ.2.1 i).trans (Uq.lift_F ..).symm)
        (fun μ => (hψ.2.2 μ).trans (Uq.lift_K ..).symm)
  · rintro ⟨φ, ⟨hE, hF, hK⟩, -⟩
    refine ⟨⟨?_, fun μ ν => ?_⟩, fun μ i => ?_, fun μ i => ?_, fun i => ?_, fun i j hij => ?_,
      fun i j hij x hx => (qSerre_eq_zero_iff_sum_dividedPower (hv i) _ _ _).1 ?_⟩
    · rw [← hK, Uq.K_zero, map_one]
    · rw [← hK, ← hK, ← hK, ← map_mul, Uq.K_mul_K]
    · rw [← hK, ← hE, ← map_mul, Uq.K_mul_E, map_smul, map_mul, hz]; rfl
    · rw [← hK, ← hF, ← map_mul, Uq.K_mul_F, map_smul, map_mul, hz]; rfl
    · rw [← hK, ← hK, ← hE, ← hF, ← map_mul, ← map_mul, ← map_sub, Uq.E_mul_F_sub, map_smul,
        map_sub, hd]
      rfl
    · rw [← hE, ← hF, ← map_mul, Uq.E_mul_F_comm hij, map_mul]
    · rcases hx with rfl | rfl
      · rw [← hE, ← hE, ← map_qSerre]
        exact (congrArg φ (Uq.qSerre_E hij)).trans (map_zero φ)
      · rw [← hF, ← hF, ← map_qSerre]
        exact (congrArg φ (Uq.qSerre_F hij)).trans (map_zero φ)

/-- The root datum of type `B₂` in which the simple coroots are a basis of `Y`. -/
def typeB2Datum : CartanDatum.typeB2.cartan.RootDatumOfType (Fin 2 → ℤ) (Fin 2 → ℤ) where
  pairing := (dotProductEquiv ℤ (Fin 2)).toLinearMap
  isPerfPair := inferInstance
  root j i := CartanDatum.typeB2.cartan i j
  coroot i := Pi.single i 1
  injective_root i j h := by
    have h0 := congrFun h 0
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h0 (by decide)
  injective_coroot i j h := by
    have h0 := congrFun h 0
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h0 (by decide)
  pairing_coroot_root i j := by simp

/-- In type `B₂`, where `a₀₁ = -2`, `a₁₀ = -1` and `d = (1, 2)`: the elements `K_i` of the simple
coroots scale the `E_j` by `q ^ a_ij`, and the commutator of `E_i` and `F_i` has `q_i = q ^ d_i` and
`K̃_i = K_{d_i i}`. -/
theorem typeB2_relations :
    let U := RationalQuantumGroup (rootDatumData typeB2Datum)
    let K : (Fin 2 → ℤ) → U := Uq.K _ _ _
    let E : Fin 2 → U := Uq.E _ _ _
    let F : Fin 2 → U := Uq.F _ _ _
    let q : RatFunc ℚ := RatFunc.X
    K ![1, 0] * E 1 = q ^ (-2 : ℤ) • (E 1 * K ![1, 0]) ∧
      K ![0, 1] * E 0 = q ^ (-1 : ℤ) • (E 0 * K ![0, 1]) ∧
      E 0 * F 0 - F 0 * E 0 = (q - q⁻¹)⁻¹ • (K ![1, 0] - K ![-1, 0]) ∧
      E 1 * F 1 - F 1 * E 1 = (q ^ 2 - (q ^ 2)⁻¹)⁻¹ • (K ![0, 2] - K ![0, -2]) := by
  obtain ⟨-, hKE, -, hEF, -⟩ := (satisfiesRelations_iff typeB2Datum _ _ _).2
    ⟨AlgHom.id (RatFunc ℚ) (RationalQuantumGroup (rootDatumData typeB2Datum)),
      ⟨fun i => rfl, fun i => rfl, fun μ => rfl⟩,
      fun φ hφ => Uq.hom_ext hφ.1 hφ.2.1 hφ.2.2⟩
  have h01 : typeB2Datum.pairing ![1, 0] (typeB2Datum.root 1) = -2 := by decide
  have h10 : typeB2Datum.pairing ![0, 1] (typeB2Datum.root 0) = -1 := by decide
  have e0 : CartanDatum.typeB2.d 0 • typeB2Datum.coroot 0 = ![1, 0] := by decide
  have e0' : -(CartanDatum.typeB2.d 0 • typeB2Datum.coroot 0) = ![-1, 0] := by decide
  have e1 : CartanDatum.typeB2.d 1 • typeB2Datum.coroot 1 = ![0, 2] := by decide
  have e1' : -(CartanDatum.typeB2.d 1 • typeB2Datum.coroot 1) = ![0, -2] := by decide
  refine ⟨h01 ▸ hKE ![1, 0] 1, h10 ▸ hKE ![0, 1] 0, ?_, ?_⟩
  · have h := hEF 0
    rw [e0', e0, show CartanDatum.typeB2.d 0 = 1 from rfl, pow_one] at h
    exact h
  · have h := hEF 1
    rw [e1', e1] at h
    exact h

end RootDatum

end StandardForms.CanonicalBasis.RationalQuantumGroupSanity

end
