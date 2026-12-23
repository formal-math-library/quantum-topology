import Canon.RepresentationTheory.QuantumGroup.HabiroLe.BraidAction
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.Degree


noncomputable section

open scoped Matrix

namespace QuantumGroup.DividedPowerWidening

open QuantumGroup QuantumGroup.DrinfeldJimbo

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

local notation "𝕧" => ratParam k

theorem K_mul_K (μ ν : ι → ℤ) : (K μ * K ν : DrinfeldJimbo k A P C) = K (μ + ν) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_add (k := k) (A := A) (P := P) (C := C) μ ν)
  rw [map_mul] at h
  exact h

theorem K_zero_eq_one : (K 0 : DrinfeldJimbo k A P C) = 1 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_zero (k := k) (A := A) (P := P) (C := C))
  rw [map_one] at h
  exact h

theorem K_mul_K_neg (μ : ι → ℤ) : (K μ * K (-μ) : DrinfeldJimbo k A P C) = 1 := by
  rw [K_mul_K, add_neg_cancel, K_zero_eq_one]

theorem K_neg_mul_K (μ : ι → ℤ) : (K (-μ) * K μ : DrinfeldJimbo k A P C) = 1 := by
  rw [K_mul_K, neg_add_cancel, K_zero_eq_one]

theorem K_mul_K_comm (μ ν : ι → ℤ) : (K μ * K ν : DrinfeldJimbo k A P C) = K ν * K μ := by
  rw [K_mul_K, K_mul_K, add_comm]

theorem K_mul_E (μ : ι → ℤ) (i : ι) : (K μ * E i : DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (E i * K μ) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_E (k := k) (A := A) (P := P) (C := C) μ i)
  simp only [map_mul, map_smul] at h
  exact h

theorem K_mul_F (μ : ι → ℤ) (i : ι) : (K μ * F i : DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (F i * K μ) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.K_F (k := k) (A := A) (P := P) (C := C) μ i)
  simp only [map_mul, map_smul] at h
  exact h

theorem algHom_ext {B : Type*} [Semiring B] [Algebra (RatFunc k) B]
    {f g : DrinfeldJimbo k A P C →ₐ[RatFunc k] B} (hE : ∀ i, f (E i) = g (E i))
    (hF : ∀ i, f (F i) = g (F i)) (hK : ∀ μ, f (K μ) = g (K μ)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  cases x with
  | E i => exact hE i
  | F i => exact hF i
  | K μ => exact hK μ

theorem val_zpow_mul_val_zpow_neg (n : ℤ) :
    (↑(𝕧 ^ n) : RatFunc k) * ↑(𝕧 ^ (-n)) = 1 ∧ (↑(𝕧 ^ (-n)) : RatFunc k) * ↑(𝕧 ^ n) = 1 :=
  ⟨by rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one],
    by rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]⟩

theorem E_mul_F_sub_F_mul_E (i : ι) : (E i * F i - F i * E i : DrinfeldJimbo k A P C) =
    ((↑(𝕧 ^ (A i i / 2)) : RatFunc k) - ↑(𝕧 ^ (-(A i i / 2))))⁻¹ • (K (C i) - K (-C i)) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.E_F (k := k) (A := A) (P := P) (C := C) i i)
  simpa only [map_sub, map_mul, map_smul, if_true] using h

theorem sign_rules {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (r : R) (a b c : S) :
    -(r • (a - b)) = r • (b - a) ∧ -(-a * b) = a * b ∧ -(a * -(b * c)) = a * b * c ∧
      a * -(b * c) = -(a * b * c) ∧ -(r • (a * (b * c))) = r • (-(a * b) * c) ∧
      -a * -b - -b * -a = a * b - b * a :=
  ⟨by rw [← smul_neg, neg_sub], by rw [neg_mul, neg_neg], by rw [mul_neg, neg_neg, mul_assoc],
    by rw [mul_neg, mul_assoc], by rw [neg_mul, mul_assoc, smul_neg],
    by rw [neg_mul_neg, neg_mul_neg]⟩

theorem K_mul_images (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(F i * K ν) : DrinfeldJimbo k A P C) =
        (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (-(F i * K ν) * K μ) ∧
      (K μ * -(K ν * E i) : DrinfeldJimbo k A P C) =
        (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (-(K ν * E i) * K μ) ∧
      (K μ * -(K ν * F i) : DrinfeldJimbo k A P C) =
        (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (-(K ν * F i) * K μ) ∧
      (K μ * -(E i * K ν) : DrinfeldJimbo k A P C) =
        (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (-(E i * K ν) * K μ) := by
  have h1 : (K μ * F i : DrinfeldJimbo k A P C) * K ν =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (F i * (K ν * K μ)) := by
    rw [K_mul_F, smul_mul_assoc, mul_assoc, K_mul_K_comm]
  have h2 : (K μ * K ν : DrinfeldJimbo k A P C) * E i =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (K ν * (E i * K μ)) := by
    rw [K_mul_K_comm, mul_assoc, K_mul_E, mul_smul_comm]
  have h3 : (K μ * K ν : DrinfeldJimbo k A P C) * F i =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (K ν * (F i * K μ)) := by
    rw [K_mul_K_comm, mul_assoc, K_mul_F, mul_smul_comm]
  have h4 : (K μ * E i : DrinfeldJimbo k A P C) * K ν =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (E i * (K ν * K μ)) := by
    rw [K_mul_E, smul_mul_assoc, mul_assoc, K_mul_K_comm]
  exact ⟨((sign_rules (1 : RatFunc k) _ _ _).2.2.2.1).trans ((congrArg Neg.neg h1).trans
      ((sign_rules _ _ _ _).2.2.2.2.1)),
    ((sign_rules (1 : RatFunc k) _ _ _).2.2.2.1).trans ((congrArg Neg.neg h2).trans
      ((sign_rules _ _ _ _).2.2.2.2.1)),
    ((sign_rules (1 : RatFunc k) _ _ _).2.2.2.1).trans ((congrArg Neg.neg h3).trans
      ((sign_rules _ _ _ _).2.2.2.2.1)),
    ((sign_rules (1 : RatFunc k) _ _ _).2.2.2.1).trans ((congrArg Neg.neg h4).trans
      ((sign_rules _ _ _ _).2.2.2.2.1))⟩

theorem braid_E_F (ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * -(K (-ν) * E i) - -(K (-ν) * E i) * -(F i * K ν) : DrinfeldJimbo k A P C) =
        -(E i * F i - F i * E i) ∧
      (-(K (-ν) * F i) * -(E i * K ν) - -(E i * K ν) * -(K (-ν) * F i) :
        DrinfeldJimbo k A P C) = -(E i * F i - F i * E i) := by
  have a1 : (F i * K ν : DrinfeldJimbo k A P C) * (K (-ν) * E i) = F i * E i := by
    rw [← mul_assoc, mul_assoc (F i), K_mul_K_neg, mul_one]
  have a2 : (E i * K ν : DrinfeldJimbo k A P C) * (K (-ν) * F i) = E i * F i := by
    rw [← mul_assoc, mul_assoc (E i), K_mul_K_neg, mul_one]
  have a3 : (K (-ν) * E i : DrinfeldJimbo k A P C) * (F i * K ν) = E i * F i := by
    rw [K_mul_E, smul_mul_assoc, mul_assoc, ← mul_assoc (K (-ν)), K_mul_F, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_assoc, K_neg_mul_K, mul_one,
      (val_zpow_mul_val_zpow_neg _).1, one_smul]
  have a4 : (K (-ν) * F i : DrinfeldJimbo k A P C) * (E i * K ν) = F i * E i := by
    rw [K_mul_F, smul_mul_assoc, mul_assoc, ← mul_assoc (K (-ν)), K_mul_E, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_assoc, K_neg_mul_K, mul_one,
      (val_zpow_mul_val_zpow_neg _).2, one_smul]
  exact ⟨((sign_rules (1 : RatFunc k) _ _ (0 : DrinfeldJimbo k A P C)).2.2.2.2.2).trans (by
      rw [a1, a3]
      exact (neg_sub _ _).symm),
    ((sign_rules (1 : RatFunc k) _ _ (0 : DrinfeldJimbo k A P C)).2.2.2.2.2).trans (by
      rw [a4, a2]
      exact (neg_sub _ _).symm)⟩

variable [Subsingleton ι]

variable (k A P C) in
def braidHom : DrinfeldJimbo k A P C →ₐ[RatFunc k] DrinfeldJimbo k A P C :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (fun
    | .E j => -(F j * K (C j))
    | .F j => -(K (-C j) * E j)
    | .K μ => K (-μ)), by
    intro x y h
    cases h with
    | K_zero => simp only [map_one, FreeAlgebra.lift_ι_apply, neg_zero, K_zero_eq_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [K_mul_K, neg_add]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      exact (K_mul_images (-μ) (C i) i).1.trans
        (congrArg (fun r : RatFunc k => r • (-(F i * K (C i)) * K (-μ)))
          (by rw [Matrix.neg_vecMul, Pi.neg_apply, neg_neg]))
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      exact (K_mul_images (-μ) (-C i) i).2.1.trans
        (congrArg (fun r : RatFunc k => r • (-(K (-C i) * E i) * K (-μ)))
          (by rw [Matrix.neg_vecMul, Pi.neg_apply]))
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, neg_neg]
      exact (braid_E_F (C i) i).1.trans ((congrArg Neg.neg (E_mul_F_sub_F_mul_E i)).trans
        (sign_rules _ _ _ (0 : DrinfeldJimbo k A P C)).1)
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

variable (k A P C) in
def braidInvHom : DrinfeldJimbo k A P C →ₐ[RatFunc k] DrinfeldJimbo k A P C :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (fun
    | .E j => -(K (-C j) * F j)
    | .F j => -(E j * K (C j))
    | .K μ => K (-μ)), by
    intro x y h
    cases h with
    | K_zero => simp only [map_one, FreeAlgebra.lift_ι_apply, neg_zero, K_zero_eq_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [K_mul_K, neg_add]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      exact (K_mul_images (-μ) (-C i) i).2.2.1.trans
        (congrArg (fun r : RatFunc k => r • (-(K (-C i) * F i) * K (-μ)))
          (by rw [Matrix.neg_vecMul, Pi.neg_apply, neg_neg]))
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      exact (K_mul_images (-μ) (C i) i).2.2.2.trans
        (congrArg (fun r : RatFunc k => r • (-(E i * K (C i)) * K (-μ)))
          (by rw [Matrix.neg_vecMul, Pi.neg_apply]))
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, neg_neg]
      exact (braid_E_F (C i) i).2.trans ((congrArg Neg.neg (E_mul_F_sub_F_mul_E i)).trans
        (sign_rules _ _ _ (0 : DrinfeldJimbo k A P C)).1)
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

theorem braidHom_apply (i : ι) :
    braidHom k A P C (E i) = -(F i * K (C i)) ∧ braidHom k A P C (F i) = -(K (-C i) * E i) ∧
      braidInvHom k A P C (E i) = -(K (-C i) * F i) ∧
      braidInvHom k A P C (F i) = -(E i * K (C i)) :=
  ⟨(RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩

theorem braidHom_K (μ : ι → ℤ) :
    braidHom k A P C (K μ) = K (-μ) ∧ braidInvHom k A P C (K μ) = K (-μ) :=
  ⟨(RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩

theorem braidHom_inverse :
    (braidHom k A P C).comp (braidInvHom k A P C) = AlgHom.id (RatFunc k) _ ∧
      (braidInvHom k A P C).comp (braidHom k A P C) = AlgHom.id (RatFunc k) _ := by
  have hK : ∀ μ : ι → ℤ, braidHom k A P C (K (-μ)) = K μ ∧ braidInvHom k A P C (K (-μ)) = K μ :=
    fun μ => ⟨by rw [(braidHom_K (-μ)).1, neg_neg], by rw [(braidHom_K (-μ)).2, neg_neg]⟩
  refine ⟨algHom_ext ?_ ?_ ?_, algHom_ext ?_ ?_ ?_⟩
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, (braidHom_apply i).2.2.1, map_neg,
      map_mul, (hK (C i)).1, (braidHom_apply i).2.1]
    exact ((sign_rules (1 : RatFunc k) _ _ _).2.2.1).trans (by rw [K_mul_K_neg, one_mul])
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, (braidHom_apply i).2.2.2, map_neg,
      map_mul, (braidHom_apply i).1, (braidHom_K (C i)).1]
    exact ((sign_rules (1 : RatFunc k) _ _ (0 : DrinfeldJimbo k A P C)).2.1).trans
      (by rw [mul_assoc, K_mul_K_neg, mul_one])
  · intro μ
    simp only [AlgHom.comp_apply, AlgHom.id_apply, (braidHom_K μ).2, (hK μ).1]
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, (braidHom_apply i).1, map_neg, map_mul,
      (braidHom_apply i).2.2.2, (braidHom_K (C i)).2]
    exact ((sign_rules (1 : RatFunc k) _ _ (0 : DrinfeldJimbo k A P C)).2.1).trans
      (by rw [mul_assoc, K_mul_K_neg, mul_one])
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, (braidHom_apply i).2.1, map_neg, map_mul,
      (hK (C i)).2, (braidHom_apply i).2.2.1]
    exact ((sign_rules (1 : RatFunc k) _ _ _).2.2.1).trans (by rw [K_mul_K_neg, one_mul])
  · intro μ
    simp only [AlgHom.comp_apply, AlgHom.id_apply, (braidHom_K μ).1, (hK μ).2]

theorem simpleReflection_A1 (i : Fin 1) (μ : Fin 1 → ℤ) :
    simpleReflection (!![2] : Matrix (Fin 1) (Fin 1) ℤ) !![2] 1 i μ = -μ := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  funext x
  obtain rfl : x = 0 := Subsingleton.elim x 0
  simp [simpleReflection, Matrix.vecMul, dotProduct]
  omega

theorem X_sub_X_inv_ne_zero (k : Type*) [Field k] : (RatFunc.X : RatFunc k) - RatFunc.X⁻¹ ≠ 0 := by
  intro h
  have h1 := congrArg RatFunc.intDegree (sub_eq_zero.mp h)
  rw [RatFunc.intDegree_inv, RatFunc.intDegree_X] at h1
  omega

def natRep (k : Type*) [Field k] :
    UqRoot k (!![2] : Matrix (Fin 1) (Fin 1) ℤ) →ₐ[RatFunc k] Matrix (Fin 2) (Fin 2) (RatFunc k) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (fun
    | .E _ => !![0, 1; 0, 0]
    | .F _ => !![0, 0; 1, 0]
    | .K μ => !![RatFunc.X ^ μ 0, 0; 0, RatFunc.X ^ (-μ 0)]), by
    have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, zpow_add₀ hX]
      ring
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
        dotProduct, ratParam, Units.val_zpow_eq_zpow_val]
      rw [eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hX), ← zpow_add₀ hX]
      ring_nf
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
        dotProduct, ratParam, Units.val_zpow_eq_zpow_val]
      rw [← zpow_neg, ← zpow_neg, ← zpow_add₀ hX]
      ring_nf
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hd := X_sub_X_inv_ne_zero k
      have hd2 : (RatFunc.X : RatFunc k) ^ 2 - 1 ≠ 0 := by
        rw [show (RatFunc.X : RatFunc k) ^ 2 - 1 = RatFunc.X * (RatFunc.X - RatFunc.X⁻¹) by
          rw [mul_sub, mul_inv_cancel₀ hX, sq]]
        exact mul_ne_zero hX hd
      have hd3 : (-1 + RatFunc.X ^ 2 : RatFunc k) ≠ 0 := by
        rw [neg_add_eq_sub]
        exact hd2
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [ratParam] <;> field_simp
      ring
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

theorem F_mul_K_ne_zero (k : Type*) [Field k] :
    (F 0 * K ((1 : Matrix (Fin 1) (Fin 1) ℤ) 0) : UqRoot k !![2]) ≠ 0 := by
  intro h
  have h2 := congrFun (congrFun (congrArg (natRep k) h) 1) 0
  have hF : natRep k (F 0) = !![0, 0; 1, 0] :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  have hK : natRep k (K ((1 : Matrix (Fin 1) (Fin 1) ℤ) 0)) =
      !![RatFunc.X ^ (1 : ℤ), 0; 0, RatFunc.X ^ (-1 : ℤ)] :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  rw [map_mul, map_zero, hF, hK] at h2
  simp [Matrix.mul_apply, Fin.sum_univ_two, RatFunc.X_ne_zero] at h2


theorem word_A1_twice_not_longest :
    pbwRoot (!![2] : Matrix (Fin 1) (Fin 1) ℤ) !![2] 1 [0, 0] ⟨1, by decide⟩ =
        -(1 : Matrix (Fin 1) (Fin 1) ℤ) 0 ∧
      pbwRoot (!![2] : Matrix (Fin 1) (Fin 1) ℤ) !![2] 1 [0, 0] ⟨1, by decide⟩ 0 < 0 ∧
      (∀ μ, simpleReflection (!![2] : Matrix (Fin 1) (Fin 1) ℤ) !![2] 1 0
        (simpleReflection (!![2] : Matrix (Fin 1) (Fin 1) ℤ) !![2] 1 0 μ) = μ) ∧
      simpleReflection (!![2] : Matrix (Fin 1) (Fin 1) ℤ) !![2] 1 0
        ((1 : Matrix (Fin 1) (Fin 1) ℤ) 0) ≠ (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 := by
  refine ⟨?_, by decide, fun μ => by rw [simpleReflection_A1, simpleReflection_A1, neg_neg], ?_⟩
  · funext x
    fin_cases x
    decide
  · rw [simpleReflection_A1]
    intro h
    have := congrFun h 0
    simp at this


end QuantumGroup.DividedPowerWidening
