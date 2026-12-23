import Canon.RepresentationTheory.QuantumGroup.HabiroLe.IntegralForm
import Mathlib.Algebra.Field.ZMod


noncomputable section

namespace DeConciniProcesiEvenPartCharTwo

open QuantumGroup QuantumGroup.DrinfeldJimbo
open scoped Matrix

section RankOne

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

theorem E_mul_F_sub_F_mul_E (i : ι) : (E i * F i - F i * E i : DrinfeldJimbo k A P C) =
    ((↑(𝕧 ^ (A i i / 2)) : RatFunc k) - ↑(𝕧 ^ (-(A i i / 2))))⁻¹ • (K (C i) - K (-C i)) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.E_F (k := k) (A := A) (P := P) (C := C) i i)
  simpa only [map_sub, map_mul, map_smul, if_true] using h

theorem K_mul_neg_F_mul_K (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(F i * K ν) : DrinfeldJimbo k A P C) =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (-(F i * K ν) * K μ) := by
  have h1 : (K μ * F i : DrinfeldJimbo k A P C) * K ν =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (F i * (K ν * K μ)) := by
    rw [K_mul_F, smul_mul_assoc, mul_assoc, K_mul_K_comm]
  have hn : ∀ a b c : DrinfeldJimbo k A P C, a * -(b * c) = -(a * b * c) := fun a b c =>
    (mul_neg a (b * c)).trans (congrArg Neg.neg (mul_assoc a b c).symm)
  have hs : ∀ (r : RatFunc k) (a b c : DrinfeldJimbo k A P C),
      -(r • (a * (b * c))) = r • (-(a * b) * c) := fun r a b c =>
    (smul_neg r (a * (b * c))).symm.trans (congrArg (r • ·)
      ((congrArg Neg.neg (mul_assoc a b c).symm).trans (neg_mul (a * b) c).symm))
  exact (hn _ _ _).trans ((congrArg Neg.neg h1).trans (hs _ _ _ _))

theorem K_mul_neg_K_mul_E (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(K ν * E i) : DrinfeldJimbo k A P C) =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (-(K ν * E i) * K μ) := by
  have h1 : (K μ * K ν : DrinfeldJimbo k A P C) * E i =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (K ν * (E i * K μ)) := by
    rw [K_mul_K_comm, mul_assoc, K_mul_E, mul_smul_comm]
  have hn : ∀ a b c : DrinfeldJimbo k A P C, a * -(b * c) = -(a * b * c) := fun a b c =>
    (mul_neg a (b * c)).trans (congrArg Neg.neg (mul_assoc a b c).symm)
  have hs : ∀ (r : RatFunc k) (a b c : DrinfeldJimbo k A P C),
      -(r • (a * (b * c))) = r • (-(a * b) * c) := fun r a b c =>
    (smul_neg r (a * (b * c))).symm.trans (congrArg (r • ·)
      ((congrArg Neg.neg (mul_assoc a b c).symm).trans (neg_mul (a * b) c).symm))
  exact (hn _ _ _).trans ((congrArg Neg.neg h1).trans (hs _ _ _ _))

theorem K_mul_neg_K_mul_F (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(K ν * F i) : DrinfeldJimbo k A P C) =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (-(K ν * F i) * K μ) := by
  have h1 : (K μ * K ν : DrinfeldJimbo k A P C) * F i =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (K ν * (F i * K μ)) := by
    rw [K_mul_K_comm, mul_assoc, K_mul_F, mul_smul_comm]
  have hn : ∀ a b c : DrinfeldJimbo k A P C, a * -(b * c) = -(a * b * c) := fun a b c =>
    (mul_neg a (b * c)).trans (congrArg Neg.neg (mul_assoc a b c).symm)
  have hs : ∀ (r : RatFunc k) (a b c : DrinfeldJimbo k A P C),
      -(r • (a * (b * c))) = r • (-(a * b) * c) := fun r a b c =>
    (smul_neg r (a * (b * c))).symm.trans (congrArg (r • ·)
      ((congrArg Neg.neg (mul_assoc a b c).symm).trans (neg_mul (a * b) c).symm))
  exact (hn _ _ _).trans ((congrArg Neg.neg h1).trans (hs _ _ _ _))

theorem K_mul_neg_E_mul_K (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(E i * K ν) : DrinfeldJimbo k A P C) =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (-(E i * K ν) * K μ) := by
  have h1 : (K μ * E i : DrinfeldJimbo k A P C) * K ν =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (E i * (K ν * K μ)) := by
    rw [K_mul_E, smul_mul_assoc, mul_assoc, K_mul_K_comm]
  have hn : ∀ a b c : DrinfeldJimbo k A P C, a * -(b * c) = -(a * b * c) := fun a b c =>
    (mul_neg a (b * c)).trans (congrArg Neg.neg (mul_assoc a b c).symm)
  have hs : ∀ (r : RatFunc k) (a b c : DrinfeldJimbo k A P C),
      -(r • (a * (b * c))) = r • (-(a * b) * c) := fun r a b c =>
    (smul_neg r (a * (b * c))).symm.trans (congrArg (r • ·)
      ((congrArg Neg.neg (mul_assoc a b c).symm).trans (neg_mul (a * b) c).symm))
  exact (hn _ _ _).trans ((congrArg Neg.neg h1).trans (hs _ _ _ _))

theorem braid_E_F_aux (ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * -(K (-ν) * E i) - -(K (-ν) * E i) * -(F i * K ν) : DrinfeldJimbo k A P C) =
      -(E i * F i - F i * E i) := by
  have h1 : (F i * K ν : DrinfeldJimbo k A P C) * (K (-ν) * E i) = F i * E i := by
    rw [← mul_assoc, mul_assoc (F i), K_mul_K_neg, mul_one]
  have h2 : (K (-ν) * E i : DrinfeldJimbo k A P C) * (F i * K ν) = E i * F i := by
    rw [K_mul_E, smul_mul_assoc, mul_assoc, ← mul_assoc (K (-ν)), K_mul_F, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_assoc, K_neg_mul_K, mul_one, ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  have hnn : ∀ a b c d : DrinfeldJimbo k A P C, -a * -b - -c * -d = a * b - c * d :=
    fun a b c d => congrArg₂ (· - ·) (neg_mul_neg a b) (neg_mul_neg c d)
  exact (hnn _ _ _ _).trans (by rw [h1, h2]; exact (neg_sub _ _).symm)

theorem braidInv_E_F_aux (ν : ι → ℤ) (i : ι) :
    (-(K (-ν) * F i) * -(E i * K ν) - -(E i * K ν) * -(K (-ν) * F i) : DrinfeldJimbo k A P C) =
      -(E i * F i - F i * E i) := by
  have h1 : (K (-ν) * F i : DrinfeldJimbo k A P C) * (E i * K ν) = F i * E i := by
    rw [K_mul_F, smul_mul_assoc, mul_assoc, ← mul_assoc (K (-ν)), K_mul_E, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_assoc, K_neg_mul_K, mul_one, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have h2 : (E i * K ν : DrinfeldJimbo k A P C) * (K (-ν) * F i) = E i * F i := by
    rw [← mul_assoc, mul_assoc (E i), K_mul_K_neg, mul_one]
  have hnn : ∀ a b c d : DrinfeldJimbo k A P C, -a * -b - -c * -d = a * b - c * d :=
    fun a b c d => congrArg₂ (· - ·) (neg_mul_neg a b) (neg_mul_neg c d)
  exact (hnn _ _ _ _).trans (by rw [h1, h2]; exact (neg_sub _ _).symm)

variable [Subsingleton ι]

variable (k A P C) in
def braidGen : Generator ι ι → DrinfeldJimbo k A P C
  | .E j => -(F j * K (C j))
  | .F j => -(K (-C j) * E j)
  | .K μ => K (-μ)

variable (k A P C) in
def braidInvGen : Generator ι ι → DrinfeldJimbo k A P C
  | .E j => -(K (-C j) * F j)
  | .F j => -(E j * K (C j))
  | .K μ => K (-μ)

variable (k A P C) in
def braidHom : DrinfeldJimbo k A P C →ₐ[RatFunc k] DrinfeldJimbo k A P C :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (braidGen k A P C), by
    intro x y h
    cases h with
    | K_zero => simp only [map_one, FreeAlgebra.lift_ι_apply, braidGen, neg_zero, K_zero_eq_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, braidGen]
      rw [K_mul_K, neg_add]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, braidGen]
      exact (K_mul_neg_F_mul_K (-μ) (C i) i).trans
        (congrArg (fun r : RatFunc k => r • (-(F i * K (C i)) * K (-μ)))
          (by rw [Matrix.neg_vecMul, Pi.neg_apply, neg_neg]))
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, braidGen]
      exact (K_mul_neg_K_mul_E (-μ) (-C i) i).trans
        (congrArg (fun r : RatFunc k => r • (-(K (-C i) * E i) * K (-μ)))
          (by rw [Matrix.neg_vecMul, Pi.neg_apply]))
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, braidGen,
        neg_neg]
      have hns : ∀ (r : RatFunc k) (a b : DrinfeldJimbo k A P C),
          -(r • (a - b)) = r • (b - a) :=
        fun r a b => (smul_neg r (a - b)).symm.trans (congrArg (r • ·) (neg_sub a b))
      exact (braid_E_F_aux (C i) i).trans ((congrArg Neg.neg (E_mul_F_sub_F_mul_E i)).trans
        (hns _ _ _))
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

variable (k A P C) in
def braidInvHom : DrinfeldJimbo k A P C →ₐ[RatFunc k] DrinfeldJimbo k A P C :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (braidInvGen k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, braidInvGen, neg_zero, K_zero_eq_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, braidInvGen]
      rw [K_mul_K, neg_add]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, braidInvGen]
      exact (K_mul_neg_K_mul_F (-μ) (-C i) i).trans
        (congrArg (fun r : RatFunc k => r • (-(K (-C i) * F i) * K (-μ)))
          (by rw [Matrix.neg_vecMul, Pi.neg_apply, neg_neg]))
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, braidInvGen]
      exact (K_mul_neg_E_mul_K (-μ) (C i) i).trans
        (congrArg (fun r : RatFunc k => r • (-(E i * K (C i)) * K (-μ)))
          (by rw [Matrix.neg_vecMul, Pi.neg_apply]))
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, braidInvGen,
        neg_neg]
      have hns : ∀ (r : RatFunc k) (a b : DrinfeldJimbo k A P C),
          -(r • (a - b)) = r • (b - a) :=
        fun r a b => (smul_neg r (a - b)).symm.trans (congrArg (r • ·) (neg_sub a b))
      exact (braidInv_E_F_aux (C i) i).trans ((congrArg Neg.neg (E_mul_F_sub_F_mul_E i)).trans
        (hns _ _ _))
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

theorem braidHom_E (i : ι) : braidHom k A P C (E i) = -(F i * K (C i)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem braidHom_F (i : ι) : braidHom k A P C (F i) = -(K (-C i) * E i) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem braidHom_K (μ : ι → ℤ) : braidHom k A P C (K μ) = K (-μ) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem braidHom_K_neg (μ : ι → ℤ) : braidHom k A P C (K (-μ)) = K μ := by
  rw [braidHom_K, neg_neg]

theorem braidInvHom_E (i : ι) : braidInvHom k A P C (E i) = -(K (-C i) * F i) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem braidInvHom_F (i : ι) : braidInvHom k A P C (F i) = -(E i * K (C i)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem braidInvHom_K (μ : ι → ℤ) : braidInvHom k A P C (K μ) = K (-μ) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem braidInvHom_K_neg (μ : ι → ℤ) : braidInvHom k A P C (K (-μ)) = K μ := by
  rw [braidInvHom_K, neg_neg]

theorem braidHom_comp_braidInvHom :
    (braidHom k A P C).comp (braidInvHom k A P C) = AlgHom.id (RatFunc k) _ := by
  have hA : ∀ a b c : DrinfeldJimbo k A P C, -(a * -(b * c)) = a * b * c := fun a b c =>
    (congrArg Neg.neg (mul_neg a (b * c))).trans ((neg_neg _).trans (mul_assoc a b c).symm)
  have hB : ∀ a b : DrinfeldJimbo k A P C, -(-a * b) = a * b := fun a b =>
    (congrArg Neg.neg (neg_mul a b)).trans (neg_neg _)
  apply algHom_ext
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidInvHom_E, map_neg, map_mul,
      braidHom_K_neg, braidHom_F]
    exact (hA _ _ _).trans (by rw [K_mul_K_neg, one_mul])
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidInvHom_F, map_neg, map_mul,
      braidHom_E, braidHom_K]
    exact (hB _ _).trans (by rw [mul_assoc, K_mul_K_neg, mul_one])
  · intro μ
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidInvHom_K, braidHom_K_neg]

theorem braidInvHom_comp_braidHom :
    (braidInvHom k A P C).comp (braidHom k A P C) = AlgHom.id (RatFunc k) _ := by
  have hA : ∀ a b c : DrinfeldJimbo k A P C, -(a * -(b * c)) = a * b * c := fun a b c =>
    (congrArg Neg.neg (mul_neg a (b * c))).trans ((neg_neg _).trans (mul_assoc a b c).symm)
  have hB : ∀ a b : DrinfeldJimbo k A P C, -(-a * b) = a * b := fun a b =>
    (congrArg Neg.neg (neg_mul a b)).trans (neg_neg _)
  apply algHom_ext
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidHom_E, map_neg, map_mul,
      braidInvHom_F, braidInvHom_K]
    exact (hB _ _).trans (by rw [mul_assoc, K_mul_K_neg, mul_one])
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidHom_F, map_neg, map_mul,
      braidInvHom_K_neg, braidInvHom_E]
    exact (hA _ _ _).trans (by rw [K_mul_K_neg, one_mul])
  · intro μ
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidHom_K, braidInvHom_K_neg]

end RankOne

def sl2Gram : Matrix Unit Unit ℤ := Matrix.of fun _ _ => 2

theorem simpleReflection_sl2 (i : Unit) (μ : Unit → ℤ) :
    simpleReflection sl2Gram sl2Gram 1 i μ = -μ := by
  funext x
  obtain rfl : x = () := rfl
  simp only [simpleReflection, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Matrix.vecMul,
    dotProduct, Fintype.sum_subsingleton _ (), sl2Gram, Matrix.of_apply,
    Matrix.one_apply_eq, smul_eq_mul]
  omega

def counitMap (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A P C : Matrix ι ι ℤ) : DrinfeldJimbo k A P C →ₐ[RatFunc k] RatFunc k :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) fun
    | .E _ => 0 | .F _ => 0 | .K _ => 1, by
    rintro _ _ ⟨⟩ <;> simp [serre]; split_ifs <;> simp⟩

theorem not_charZero_zmod_two : ¬ CharZero (ZMod 2) := fun _ =>
  absurd (Nat.cast_injective (R := ZMod 2) (by decide : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2)))
    (by decide)

theorem one_ne_zero_charTwo : (1 : DrinfeldJimbo (ZMod 2) sl2Gram sl2Gram 1) ≠ 0 := fun h => by
  have h1 := congrArg (counitMap (ZMod 2) sl2Gram sl2Gram 1) h
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

end DeConciniProcesiEvenPartCharTwo
