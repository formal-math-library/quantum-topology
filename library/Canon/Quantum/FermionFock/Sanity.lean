import Canon.Quantum.FermionFock
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana
import Mathlib.Tactic.NoncommRing

/-!
# Tests for the fermionic Fock space

The annihilation operators satisfy the canonical anticommutation relations, so they form a system
of fermionic modes; the charge counts particles; the operators on a set of modes are local; the
even operators are those that preserve the parity of the number of particles.
-/

namespace Quantum.FermionFockTest
open Fermion

variable {M : Type*} [Fintype M] [LinearOrder M]


/-- Commuting past two anticommuting factors. -/
theorem mul_mul_eq_of_anticomm {R : Type*} [Ring R] {x y z : R} (hy : y * z = -(z * y))
    (hx : x * z = -(z * x)) : x * y * z = z * (x * y) := by
  rw [mul_assoc, hy, mul_neg, ← mul_assoc, hx, neg_mul, neg_neg, mul_assoc]

/-- Operators agreeing on the basis of sets of modes are equal. -/
theorem ext_basis {A B : (EuclideanSpace ℂ (Finset M)) →L[ℂ] EuclideanSpace ℂ (Finset M)}
    (h : ∀ S, A (EuclideanSpace.single S 1) = B (EuclideanSpace.single S 1)) : A = B := by
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Finset M) ℂ).toBasis.ext fun S => ?_)
  simpa using h S

/-- The annihilation operator on a basis vector. -/
theorem annihilation_single (i : M) (S : Finset M) :
    annihilation i (EuclideanSpace.single S 1) =
      if i ∈ S then (-1 : ℂ) ^ (S.filter (· < i)).card • EuclideanSpace.single (S.erase i) 1
      else 0 := by
  ext T
  by_cases h : i ∈ S <;> by_cases hT : T = S.erase i <;>
    simp [annihilation, Matrix.mulVec, dotProduct, h, hT, PiLp.single_apply]

/-- The creation operator on a basis vector. -/
theorem star_annihilation_single (i : M) (S : Finset M) :
    star (annihilation i) (EuclideanSpace.single S 1) =
      if i ∈ S then 0
      else (-1 : ℂ) ^ (S.filter (· < i)).card • EuclideanSpace.single (insert i S) 1 := by
  rw [annihilation, ← map_star]
  ext T
  have key : (i ∈ T ∧ S = T.erase i) ↔ (i ∉ S ∧ T = insert i S) := by
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨Finset.notMem_erase i T, (Finset.insert_erase h).symm⟩
    · rintro ⟨h, rfl⟩
      exact ⟨Finset.mem_insert_self i S, (Finset.erase_insert h).symm⟩
  by_cases h : i ∈ S
  · have : ¬ (i ∈ T ∧ S = T.erase i) := fun hh => (key.1 hh).1 h
    simp [Matrix.mulVec, dotProduct, Matrix.star_apply, h, this]
  · by_cases hT : T = insert i S
    · subst hT
      have hf : (insert i S).filter (· < i) = S.filter (· < i) := by
        rw [Finset.filter_insert, if_neg (lt_irrefl i)]
      simp [Matrix.mulVec, dotProduct, Matrix.star_apply, h, hf, Finset.erase_insert h]
    · have : ¬ (i ∈ T ∧ S = T.erase i) := fun hh => hT (key.1 hh).2
      simp [Matrix.mulVec, dotProduct, Matrix.star_apply, h, hT, this, PiLp.single_apply]

/-- The number operator of a mode is diagonal, one on the sets that contain it. -/
theorem numberOp_single (i : M) (S : Finset M) :
    (star (annihilation i) * annihilation i) (EuclideanSpace.single S 1) =
      if i ∈ S then EuclideanSpace.single S 1 else 0 := by
  rw [mul_apply_eq_comp, annihilation_single]
  by_cases h : i ∈ S
  · simp only [h, if_true, map_smul, star_annihilation_single, Finset.notMem_erase, if_false,
      Finset.insert_erase h, smul_smul, Finset.filter_erase]
    rw [Finset.erase_eq_of_notMem (by simp), ← pow_add, Even.neg_one_pow (Even.add_self _), one_smul]
  · simp [h]

/-- The charge counts the occupied modes of the set. -/
theorem charge_single (X S : Finset M) :
    charge X (EuclideanSpace.single S 1) = ((S ∩ X).card : ℂ) • EuclideanSpace.single S 1 := by
  rw [charge, sum_apply, Finset.sum_congr rfl fun i _ => numberOp_single i S,
    ← Finset.sum_filter, Finset.sum_const, Nat.cast_smul_eq_nsmul, Finset.filter_mem_eq_inter,
    Finset.inter_comm]

omit [Fintype M] in
/-- The sign of an exchange: how removing a mode changes the count of the modes before another. -/
theorem count_erase {i j : M} {S : Finset M} (hi : i ∈ S) :
    ((S.erase i).filter (· < j)).card + (if i < j then 1 else 0) = (S.filter (· < j)).card := by
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_add_one (by simp [hi, h])]
  · rw [Finset.erase_eq_of_notMem (by simp [hi, h])]; rfl

omit [Fintype M] in
/-- Adding a mode changes the count of the modes before another by zero or one. -/
theorem count_insert {i j : M} {S : Finset M} (hi : i ∉ S) :
    ((insert i S).filter (· < j)).card = (S.filter (· < j)).card + (if i < j then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hi])]
  · rfl

omit [Fintype M] in
/-- Of two distinct modes exactly one comes first. -/
theorem ite_lt_add {i j : M} (h : i ≠ j) :
    (if i < j then 1 else 0 : ℕ) + (if j < i then 1 else 0) = 1 := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, lt_asymm h]

/-- The annihilation operators anticommute. -/
theorem anticomm (j k : M) :
    annihilation j * annihilation k + annihilation k * annihilation j = 0 := by
  refine ext_basis fun S => ?_
  simp only [add_apply, mul_apply_eq_comp, annihilation_single,
    zero_apply]
  by_cases hjk : j = k
  · subst hjk
    by_cases h : j ∈ S <;> simp [h, annihilation_single]
  by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;>
    simp [hj, hk, annihilation_single, Finset.mem_erase, hjk, Ne.symm hjk]
  rw [smul_smul, smul_smul, Finset.erase_right_comm, ← add_smul, ← pow_add, ← pow_add]
  convert zero_smul ℂ _
  have a := count_erase (j := k) hj
  have b := count_erase (j := j) hk
  have c := ite_lt_add hjk
  rw [← a, ← b]
  rcases lt_or_gt_of_ne hjk with h | h <;> simp [h, lt_asymm h] <;> ring

/-- The mixed relation: the anticommutator of `aⱼ` and `aₖ*` is one if `j = k`, else zero. -/
theorem anticomm_star (j k : M) :
    annihilation j * star (annihilation k) + star (annihilation k) * annihilation j =
      if j = k then 1 else 0 := by
  refine ext_basis fun S => ?_
  simp only [add_apply, mul_apply_eq_comp, annihilation_single,
    star_annihilation_single]
  by_cases hjk : j = k
  · subst hjk
    by_cases h : j ∈ S
    · simp [h, star_annihilation_single, smul_smul, Finset.filter_erase, ← pow_add, Finset.insert_erase]
    · simp [h, annihilation_single, smul_smul, Finset.filter_insert, ← pow_add]
  · by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;>
      simp [hj, hk, annihilation_single, star_annihilation_single, hjk, Ne.symm hjk]
    rw [smul_smul, smul_smul, ← Finset.erase_insert_of_ne (Ne.symm hjk), ← add_smul, ← pow_add, ← pow_add]
    convert zero_smul ℂ _
    have a := count_erase (j := k) hj
    have b := count_insert (j := j) hk
    rw [b, ← a]
    rcases lt_or_gt_of_ne hjk with h | h <;> simp [h, lt_asymm h] <;> ring

/-- The Fock space carries a system of fermionic modes in the sense of the Majorana module. -/
noncomputable def fockModes : FermionicModes M ((EuclideanSpace ℂ (Finset M)) →L[ℂ] EuclideanSpace ℂ (Finset M)) where
  a := annihilation
  anticomm := anticomm
  anticomm_star := anticomm_star

omit [LinearOrder M] in
/-- The Fock space of `n` modes has dimension `2 ^ n`. -/
theorem finrank_fock : Module.finrank ℂ (EuclideanSpace ℂ (Finset M)) = 2 ^ Fintype.card M := by simp

/-- The empty set is the vacuum. -/
theorem annihilation_vacuum (i : M) : annihilation i (EuclideanSpace.single ∅ 1) = 0 := by
  simp [annihilation_single]

/-- A creation operator makes one particle from the vacuum. -/
theorem creation_vacuum (i : M) :
    star (annihilation i) (EuclideanSpace.single ∅ 1) = EuclideanSpace.single {i} 1 := by
  simp [star_annihilation_single]

/-- With two modes, emptying the later one costs a sign and emptying the earlier one does not. -/
theorem two_modes_sign :
    annihilation (1 : Fin 2) (EuclideanSpace.single {0, 1} 1) =
        -(EuclideanSpace.single {0} 1) ∧
      annihilation (0 : Fin 2) (EuclideanSpace.single {0, 1} 1) =
        EuclideanSpace.single {1} 1 := by
  constructor
  · rw [annihilation_single, show (({0, 1} : Finset (Fin 2)).filter (· < 1)).card = 1 by decide,
      show ({0, 1} : Finset (Fin 2)).erase 1 = {0} by decide]
    simp
  · rw [annihilation_single, show (({0, 1} : Finset (Fin 2)).filter (· < 0)).card = 0 by decide,
      show ({0, 1} : Finset (Fin 2)).erase 0 = {1} by decide]
    simp

/-- The charge of all modes counts the particles. -/
theorem charge_univ (S : Finset M) :
    charge Finset.univ (EuclideanSpace.single S 1) = (S.card : ℂ) • EuclideanSpace.single S 1 := by
  simp [charge_single]

/-- The charges of disjoint sets of modes add. -/
theorem charge_union (X Y : Finset M) (h : Disjoint X Y) :
    charge (X ∪ Y) = charge X + charge Y := Finset.sum_union h

/-- The charge of a set of modes is self-adjoint. -/
theorem isSelfAdjoint_charge (X : Finset M) : IsSelfAdjoint (charge X) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', charge, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ContinuousLinearMap.isSelfAdjoint_iff'.1 (IsSelfAdjoint.star_mul_self (annihilation i))

/-- The charge of a set lies among the operators on it. -/
theorem charge_mem (X : Finset M) : charge X ∈ operatorsOn X :=
  sum_mem fun i hi => mul_mem
    (star_mem (StarAlgebra.subset_adjoin ℂ _ ⟨i, hi, rfl⟩))
    (StarAlgebra.subset_adjoin ℂ _ ⟨i, hi, rfl⟩)

/-- An operator on a set of modes commutes with the number operator of any other mode. -/
theorem commute_numberOp {X : Finset M} {j : M} (hj : j ∉ X) {A : (EuclideanSpace ℂ (Finset M)) →L[ℂ] EuclideanSpace ℂ (Finset M)}
    (hA : A ∈ operatorsOn X) : Commute (star (annihilation j) * annihilation j) A := by
  have base : ∀ i ∈ X, Commute (star (annihilation j) * annihilation j) (annihilation i) := by
    intro i hi
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have h1 := anticomm_star i j
    rw [if_neg hij] at h1
    have h2 : annihilation j * annihilation i = -(annihilation i * annihilation j) :=
      eq_neg_of_add_eq_zero_left (anticomm j i)
    have h3 : star (annihilation j) * annihilation i = -(annihilation i * star (annihilation j)) :=
      eq_neg_of_add_eq_zero_right h1
    exact mul_mul_eq_of_anticomm h2 h3
  have hs : IsSelfAdjoint (star (annihilation j) * annihilation j) := IsSelfAdjoint.star_mul_self _
  induction hA using StarAlgebra.adjoin_induction with
  | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact base i hi
  | algebraMap r => exact (Algebra.commutes r _).symm
  | add x y _ _ hx hy => exact hx.add_right hy
  | mul x y _ _ hx hy => exact hx.mul_right hy
  | star x _ hx =>
    have := hx.star_star
    rwa [hs.star_eq] at this

/-- The operators on a set of modes contain the annihilator of a mode only if it is in the set. -/
theorem annihilation_mem_iff (i : M) (X : Finset M) :
    annihilation i ∈ operatorsOn X ↔ i ∈ X := by
  refine ⟨fun h => ?_, fun h => StarAlgebra.subset_adjoin ℂ _ ⟨i, h, rfl⟩⟩
  by_contra hi
  have := congrArg (fun A : (EuclideanSpace ℂ (Finset M)) →L[ℂ] EuclideanSpace ℂ (Finset M) => A (EuclideanSpace.single {i} 1) ∅)
    (commute_numberOp hi h).eq
  simp [mul_apply_eq_comp, annihilation_single,
    star_annihilation_single] at this

/-- The creation operators of the modes of a set are among the operators on it. -/
theorem creation_mem {i : M} {X : Finset M} (h : i ∈ X) :
    star (annihilation i) ∈ operatorsOn X :=
  star_mem ((annihilation_mem_iff i X).2 h)

/-- Larger sets of modes have more operators. -/
theorem operatorsOn_mono {X Y : Finset M} (h : X ⊆ Y) : operatorsOn X ≤ operatorsOn Y :=
  StarAlgebra.adjoin_le (fun _ ⟨i, hi, e⟩ => e ▸ (annihilation_mem_iff i Y).2 (h hi))

/-- Evenness is commuting with the operator that signs a set by its parity. -/
theorem isEven_iff (A : (EuclideanSpace ℂ (Finset M)) →L[ℂ] EuclideanSpace ℂ (Finset M)) :
    IsEven A ↔ ∀ S T : Finset M, A (EuclideanSpace.single S 1) T ≠ 0 →
      (Even T.card ↔ Even S.card) := by
  have hP : ∀ S : Finset M, Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun S : Finset M => ((-1 : ℂ) ^ S.card)) (EuclideanSpace.single S 1) =
        ((-1 : ℂ) ^ S.card) • EuclideanSpace.single S 1 := by
    intro S; ext T
    by_cases hT : T = S <;> simp [Matrix.mulVec_diagonal, hT]
  have hPv : ∀ (v : EuclideanSpace ℂ (Finset M)) (T : Finset M), Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun S : Finset M => ((-1 : ℂ) ^ S.card)) v T = (-1 : ℂ) ^ T.card * v T := by
    intro v T; simp [Matrix.mulVec_diagonal]
  constructor
  · intro h S T hne
    have := congrArg (fun B : (EuclideanSpace ℂ (Finset M)) →L[ℂ] EuclideanSpace ℂ (Finset M) => B (EuclideanSpace.single S 1) T) h.eq
    simp only [mul_apply_eq_comp, hPv, hP, map_smul, PiLp.smul_apply, smul_eq_mul] at this
    have h2 := mul_right_cancel₀ hne this
    rcases Nat.even_or_odd T.card with hT | hT <;> rcases Nat.even_or_odd S.card with hS | hS <;>
      simp [hT, hS, hT.neg_one_pow, hS.neg_one_pow, Nat.not_even_iff_odd.2] at h2 ⊢ <;>
      norm_num at h2
  · intro h
    refine ext_basis fun S => PiLp.ext fun T => ?_
    simp only [mul_apply_eq_comp, hPv, hP, map_smul, PiLp.smul_apply, smul_eq_mul]
    by_cases hne : A (EuclideanSpace.single S 1) T = 0
    · simp [hne]
    · congr 1
      exact (neg_one_pow_congr (h S T hne))

/-- No annihilation operator is even; the product of two is. -/
theorem isEven_annihilation (i j : M) :
    ¬ IsEven (annihilation i) ∧ IsEven (annihilation i * annihilation j) := by
  constructor
  · intro h
    have := (isEven_iff _).1 h {i} ∅ (by simp [annihilation_single])
    simp at this
  · rw [isEven_iff]
    intro S T hne
    rw [mul_apply_eq_comp, annihilation_single] at hne
    split_ifs at hne with hj
    · rw [map_smul, annihilation_single] at hne
      split_ifs at hne with hi
      · have : T = (S.erase j).erase i := by
          by_contra hc; simp [hc] at hne
        subst this
        obtain ⟨hij, hi'⟩ := Finset.mem_erase.1 hi
        rw [← Finset.card_erase_add_one hj, ← Finset.card_erase_add_one hi]
        simp [parity_simps]
      · simp at hne
    · simp at hne

/-- The identity is even. -/
theorem isEven_one : IsEven (1 : (EuclideanSpace ℂ (Finset M)) →L[ℂ] EuclideanSpace ℂ (Finset M)) := Commute.one_right _

/-- Every charge is even. -/
theorem isEven_charge (X : Finset M) : IsEven (charge X) := by
  rw [isEven_iff]
  intro S T hne
  rw [charge_single] at hne
  have : T = S := by by_contra hc; simp [hc] at hne
  rw [this]

/-- Conjugating by the parity changes the sign of an annihilation operator. -/
theorem parity_conj (i : M) :
    let P := Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun S : Finset M => ((-1 : ℂ) ^ S.card))
    P * annihilation i * P = -annihilation i := by
  intro P
  refine ext_basis fun S => PiLp.ext fun T => ?_
  have hP : P (EuclideanSpace.single S 1) = ((-1 : ℂ) ^ S.card) • EuclideanSpace.single S 1 := by
    ext T
    by_cases hT : T = S <;> simp [P, Matrix.mulVec_diagonal, hT]
  have hPv : ∀ v : EuclideanSpace ℂ (Finset M), P v T = (-1 : ℂ) ^ T.card * v T := by
    intro v; simp [P, Matrix.mulVec_diagonal]
  simp only [mul_apply_eq_comp, hP, map_smul, PiLp.smul_apply, smul_eq_mul, hPv, neg_apply,
    PiLp.neg_apply, annihilation_single]
  by_cases h : i ∈ S
  · by_cases hT : T = S.erase i
    · subst hT
      rw [if_pos h, ← Finset.card_erase_add_one h]
      simp only [PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one, pow_succ]
      have : ((-1 : ℂ) ^ (S.erase i).card) * (-1 : ℂ) ^ (S.erase i).card = 1 := by
        rw [← pow_add, Even.neg_one_pow (Even.add_self _)]
      linear_combination (-((-1 : ℂ) ^ (S.filter (· < i)).card)) * this
    · simp [h, hT]
  · simp [h]

/-- The operator of the matrix with a single `1`, from the basis vector of `T` to that of `S`. -/
noncomputable def unitOp (S T : Finset M) :
    EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single S T 1)

/-- A matrix unit on a basis vector. -/
theorem unitOp_single (S T U : Finset M) :
    unitOp S T (EuclideanSpace.single U 1) = if U = T then EuclideanSpace.single S 1 else 0 := by
  ext V
  by_cases hU : U = T <;> by_cases hV : V = S <;>
    simp [unitOp, Matrix.mulVec, dotProduct, Matrix.single_apply, hU, hV, Ne.symm, eq_comm]

/-- The operators on all the modes are all operators: the annihilation and creation operators
generate the whole algebra of the Fock space. -/
theorem operatorsOn_univ : operatorsOn (Finset.univ : Finset M) = ⊤ := by
  set B := operatorsOn (Finset.univ : Finset M)
  have ha : ∀ i, annihilation i ∈ B := fun i => (annihilation_mem_iff i _).2 (Finset.mem_univ i)
  have hempty : ∀ X : Finset M, ∃ A ∈ B, ∀ S : Finset M, A (EuclideanSpace.single S 1) =
      if Disjoint S X then EuclideanSpace.single S 1 else 0 := by
    intro X
    induction X using Finset.induction with
    | empty => exact ⟨1, one_mem B, fun S => by simp⟩
    | insert j X hj ih =>
      obtain ⟨A, hA, hAv⟩ := ih
      refine ⟨(1 - star (annihilation j) * annihilation j) * A,
        mul_mem (sub_mem (one_mem B) (mul_mem (star_mem (ha j)) (ha j))) hA, fun S => ?_⟩
      rw [mul_apply_eq_comp, hAv]
      by_cases hd : Disjoint S X <;> by_cases hjS : j ∈ S <;>
        simp [hd, hjS, Finset.disjoint_insert_right, sub_apply, numberOp_single, -mul_apply_eq_comp]
  have hraise : ∀ S : Finset M, unitOp S ∅ ∈ B := by
    intro S
    induction S using Finset.induction with
    | empty =>
      obtain ⟨A, hA, hAv⟩ := hempty Finset.univ
      have : unitOp (∅ : Finset M) ∅ = A := ext_basis fun U => by
        rw [unitOp_single, hAv]
        by_cases hU : U = ∅
        · simp [hU]
        · rw [if_neg hU, if_neg fun h => hU (Finset.eq_empty_of_forall_notMem fun a ha' =>
            Finset.disjoint_left.1 h ha' (Finset.mem_univ a))]
      rwa [this]
    | insert i S hi ih =>
      have : unitOp (insert i S) ∅ =
          ((-1 : ℂ) ^ (S.filter (· < i)).card) • (star (annihilation i) * unitOp S ∅) := by
        refine ext_basis fun U => ?_
        by_cases hU : U = ∅ <;>
          simp [unitOp_single, hU, smul_apply, mul_apply_eq_comp, star_annihilation_single, hi,
            smul_smul, ← pow_add]
      rw [this]
      exact B.smul_mem (mul_mem (star_mem (ha i)) ih) _
  have hunit : ∀ S T : Finset M, unitOp S T ∈ B := by
    intro S T
    have : unitOp S T = unitOp S ∅ * star (unitOp T ∅) := by
      rw [unitOp, unitOp, unitOp, ← map_star, ← map_mul]
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]
    rw [this]
    exact mul_mem (hraise S) (star_mem (hraise T))
  refine eq_top_iff.2 fun A _ => ?_
  obtain ⟨N, rfl⟩ : ∃ N, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset M) N = A :=
    ⟨_, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset M)).apply_symm_apply A⟩
  rw [Matrix.matrix_eq_sum_single N, map_sum]
  refine sum_mem fun S _ => ?_
  rw [map_sum]
  refine sum_mem fun T _ => ?_
  have : Matrix.single S T (N S T) = N S T • Matrix.single S T (1 : ℂ) := by
    rw [Matrix.smul_single]; simp
  rw [this, map_smul]
  exact B.smul_mem (hunit S T) _

/-- An operator on a set of modes passes an annihilation or creation operator outside it at the
price of the conjugation by the parity; an even one commutes with it. -/
theorem mul_annihilation_of_notMem {X : Finset M} {j : M} (hj : j ∉ X)
    {A : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M)} (hA : A ∈ operatorsOn X)
    (hE : IsEven A) : Commute A (annihilation j) ∧ Commute A (star (annihilation j)) := by
  set P : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun S : Finset M => ((-1 : ℂ) ^ S.card))
  have hPP : P * P = 1 := by
    rw [← map_mul, Matrix.diagonal_mul_diagonal, ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))]
    congr 1
    rw [← Matrix.diagonal_one]
    congr 1
    funext S
    rw [← pow_add, Even.neg_one_pow (Even.add_self _)]
  have hPs : star P = P := by
    rw [← map_star]
    congr 1
    simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have hPa : ∀ i, P * annihilation i * P = -annihilation i := parity_conj
  have hPa' : ∀ i, P * star (annihilation i) * P = -star (annihilation i) := fun i => by
    have := congrArg star (hPa i)
    rw [star_mul, star_mul, hPs, ← mul_assoc] at this
    rw [this]
    simp only [ContinuousLinearMap.star_eq_adjoint]
    exact map_neg _ _
  have flip : ∀ {x y : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M)},
      P * y * P = -y → y * x = (P * x * P) * y → x * y = y * (P * x * P) := by
    intro x y hy h
    have h1 : P * (y * x) * P = P * ((P * x * P) * y) * P := by rw [h]
    have e1 : P * (y * x) * P = (P * y * P) * (P * x * P) := by
      simp only [mul_assoc]; rw [← mul_assoc P P, hPP, one_mul]
    have e2 : P * ((P * x * P) * y) * P = x * (P * y * P) := by
      simp only [mul_assoc]; rw [← mul_assoc P P, hPP, one_mul]
    rw [e1, e2, hy] at h1
    have n1 : ∀ a b : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M),
        (-a) * b = -(a * b) := fun a b => rfl
    have n2 : ∀ a b : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M),
        a * (-b) = -(a * b) := fun a b => ContinuousLinearMap.ext fun v => by simp [mul_apply_eq_comp]
    rw [n1, n2] at h1
    exact (neg_inj.1 h1).symm
  have key : A * annihilation j = annihilation j * (P * A * P) ∧
      A * star (annihilation j) = star (annihilation j) * (P * A * P) := by
    clear hE
    induction hA using StarAlgebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      have h1 := anticomm_star i j
      rw [if_neg hij] at h1
      have n2 : ∀ a b : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M),
          a * (-b) = -(a * b) := fun a b =>
        ContinuousLinearMap.ext fun v => by simp [mul_apply_eq_comp]
      rw [hPa, n2, n2]
      exact ⟨eq_neg_of_add_eq_zero_left (anticomm i j), eq_neg_of_add_eq_zero_left h1⟩
    | algebraMap r =>
      rw [← Algebra.commutes r P, mul_assoc, hPP, mul_one]
      exact ⟨Algebra.commutes r _, Algebra.commutes r _⟩
    | add x y _ _ hx hy =>
      simp only [add_mul, mul_add]
      exact ⟨by rw [hx.1, hy.1], by rw [hx.2, hy.2]⟩
    | mul x y _ _ hx hy =>
      have e : P * (x * y) * P = (P * x * P) * (P * y * P) := by
        simp only [mul_assoc]; rw [← mul_assoc P P, hPP, one_mul]
      constructor
      · rw [mul_assoc, hy.1, ← mul_assoc, hx.1, e, mul_assoc]
      · rw [mul_assoc, hy.2, ← mul_assoc, hx.2, e, mul_assoc]
    | star x _ hx =>
      constructor
      · refine flip (hPa j) ?_
        have := congrArg star hx.2
        simp only [star_mul, star_star, hPs] at this
        rwa [← mul_assoc] at this
      · refine flip (hPa' j) ?_
        have := congrArg star hx.1
        simp only [star_mul, hPs] at this
        rwa [← mul_assoc] at this
  have hPA : P * A * P = A := by rw [hE.eq, mul_assoc, hPP, mul_one]
  rw [hPA] at key
  exact key

/-- Observables of disjoint regions commute: an even operator on `X` commutes with every operator
on a disjoint set `Y`. -/
theorem commute_of_disjoint {X Y : Finset M} (hXY : Disjoint X Y)
    {A B : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M)} (hA : A ∈ operatorsOn X)
    (hE : IsEven A) (hB : B ∈ operatorsOn Y) : Commute A B := by
  have h : Commute A B ∧ Commute A (star B) := by
    induction hB using StarAlgebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact mul_annihilation_of_notMem (Finset.disjoint_right.1 hXY hj) hA hE
    | algebraMap r =>
      refine ⟨(Algebra.commutes r A).symm, ?_⟩
      rw [← algebraMap_star_comm]
      exact (Algebra.commutes _ A).symm
    | add x y _ _ hx hy =>
      refine ⟨hx.1.add_right hy.1, ?_⟩
      have : star (x + y) = star x + star y := by
        simp only [ContinuousLinearMap.star_eq_adjoint]; exact map_add _ _ _
      rw [this]
      exact hx.2.add_right hy.2
    | mul x y _ _ hx hy => exact ⟨hx.1.mul_right hy.1, by rw [star_mul]; exact hy.2.mul_right hx.2⟩
    | star x _ hx => exact ⟨hx.2, by rw [star_star]; exact hx.1⟩
  exact h.1

/-- The charge of a set of `n` modes takes exactly the values `0, 1, …, n`: a site with `q` modes
is a site of charge `0, …, q`. -/
theorem hasEigenvalue_charge_iff (X : Finset M) (c : ℂ) :
    Module.End.HasEigenvalue
        (charge X : EuclideanSpace ℂ (Finset M) →ₗ[ℂ] EuclideanSpace ℂ (Finset M)) c ↔
      ∃ k ≤ X.card, c = k := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    obtain ⟨S, hS⟩ : ∃ S, v S ≠ 0 := by
      by_contra! hall
      exact hv.2 (PiLp.ext fun S => hall S)
    have hd : charge X v S = ((S ∩ X).card : ℂ) * v S := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Finset M) ℂ).sum_repr v]
      simp [map_sum, charge_single, Pi.single_apply, mul_comm]
    have he : charge X v S = c * v S := by
      have := congrArg (fun w : EuclideanSpace ℂ (Finset M) => w S) hv.apply_eq_smul
      simpa using this
    exact ⟨(S ∩ X).card, Finset.card_le_card Finset.inter_subset_right,
      mul_right_cancel₀ hS (he.symm.trans hd)⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨S, hSX, rfl⟩ := Finset.exists_subset_card_eq hk
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := EuclideanSpace.single S 1)
      ⟨?_, by simp⟩
    rw [Module.End.mem_eigenspace_iff]
    show charge X (EuclideanSpace.single S 1) = _
    rw [charge_single, Finset.inter_eq_left.2 hSX]


end Quantum.FermionFockTest
