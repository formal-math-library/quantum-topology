import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.SmallQuantumGroup
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots


noncomputable section

open TensorProduct
open scoped Matrix

namespace RT.Witnesses.RepresentationTheory.QuantumGroup.RootOfUnity.SmallQuantumGroup

open _root_.QuantumGroup _root_.QuantumGroup.DrinfeldJimbo

variable {k : Type*} [Field k]

local notation "𝕧" => ratParam k


section Relations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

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
    (↑(𝕧 ^ n) : RatFunc k) * ↑(𝕧 ^ (-n)) = 1 := by
  rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]

theorem val_zpow_neg_mul_val_zpow (n : ℤ) :
    (↑(𝕧 ^ (-n)) : RatFunc k) * ↑(𝕧 ^ n) = 1 := by
  rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]

theorem E_mul_F_sub_F_mul_E (i : ι) : (E i * F i - F i * E i : DrinfeldJimbo k A P C) =
    ((↑(𝕧 ^ (A i i / 2)) : RatFunc k) - ↑(𝕧 ^ (-(A i i / 2))))⁻¹ • (K (C i) - K (-C i)) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k) (Rel.E_F (k := k) (A := A) (P := P) (C := C) i i)
  simpa only [map_sub, map_mul, map_smul, if_true] using h


theorem neg_smul_sub {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (r : R) (a b : M) :
    -(r • (a - b)) = r • (b - a) := by
  rw [← smul_neg, neg_sub]

theorem neg_neg_mul {R : Type*} [Ring R] (a b : R) : -(-a * b) = a * b := by
  rw [neg_mul, neg_neg]

theorem neg_mul_neg_assoc {R : Type*} [Ring R] (a b c : R) : -(a * -(b * c)) = a * b * c := by
  rw [mul_neg, neg_neg, mul_assoc]

theorem mul_neg_eq_neg_mul_mul {R : Type*} [Ring R] (a b c : R) : a * -(b * c) = -(a * b * c) := by
  rw [mul_neg, mul_assoc]

theorem neg_smul_mul_eq {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (r : R) (a b c : S) :
    -(r • (a * (b * c))) = r • (-(a * b) * c) := by
  rw [neg_mul, mul_assoc, smul_neg]

theorem neg_mul_neg_sub_neg_mul_neg {R : Type*} [Ring R] (a b : R) :
    -a * -b - -b * -a = a * b - b * a := by
  rw [neg_mul_neg, neg_mul_neg]

theorem neg_mul_eq_neg_mul' {R : Type*} [Ring R] (a b : R) : -a * b = -(a * b) := neg_mul a b

theorem neg_smul_mul_assoc {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (r : R)
    (a b c : S) : -(r • (a * b)) * c = -(r • (a * (b * c))) := by
  rw [neg_mul, smul_mul_assoc, mul_assoc]

end Relations


section Commutation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

theorem K_neg_mul_E (μ : ι → ℤ) (i : ι) : (K (-μ) * E i : DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (E i * K (-μ)) := by
  rw [K_mul_E, Matrix.neg_vecMul, Pi.neg_apply]

theorem K_neg_mul_F (μ : ι → ℤ) (i : ι) : (K (-μ) * F i : DrinfeldJimbo k A P C) =
    (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (F i * K (-μ)) := by
  rw [K_mul_F, Matrix.neg_vecMul, Pi.neg_apply, neg_neg]

theorem K_mul_neg_F_mul_K (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(F i * K ν) : DrinfeldJimbo k A P C) =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (-(F i * K ν) * K μ) := by
  have h1 : (K μ * F i : DrinfeldJimbo k A P C) * K ν =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (F i * (K ν * K μ)) := by
    rw [K_mul_F, smul_mul_assoc, mul_assoc, K_mul_K_comm]
  exact (mul_neg_eq_neg_mul_mul _ _ _).trans ((congrArg Neg.neg h1).trans
    (neg_smul_mul_eq _ _ _ _))

theorem K_mul_neg_K_mul_E (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(K ν * E i) : DrinfeldJimbo k A P C) =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (-(K ν * E i) * K μ) := by
  have h1 : (K μ * K ν : DrinfeldJimbo k A P C) * E i =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (K ν * (E i * K μ)) := by
    rw [K_mul_K_comm, mul_assoc, K_mul_E, mul_smul_comm]
  exact (mul_neg_eq_neg_mul_mul _ _ _).trans ((congrArg Neg.neg h1).trans
    (neg_smul_mul_eq _ _ _ _))

theorem K_mul_neg_K_mul_F (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(K ν * F i) : DrinfeldJimbo k A P C) =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (-(K ν * F i) * K μ) := by
  have h1 : (K μ * K ν : DrinfeldJimbo k A P C) * F i =
      (↑(𝕧 ^ (-(μ ᵥ* P) i)) : RatFunc k) • (K ν * (F i * K μ)) := by
    rw [K_mul_K_comm, mul_assoc, K_mul_F, mul_smul_comm]
  exact (mul_neg_eq_neg_mul_mul _ _ _).trans ((congrArg Neg.neg h1).trans
    (neg_smul_mul_eq _ _ _ _))

theorem K_mul_neg_E_mul_K (μ ν : ι → ℤ) (i : ι) :
    (K μ * -(E i * K ν) : DrinfeldJimbo k A P C) =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (-(E i * K ν) * K μ) := by
  have h1 : (K μ * E i : DrinfeldJimbo k A P C) * K ν =
      (↑(𝕧 ^ (μ ᵥ* P) i) : RatFunc k) • (E i * (K ν * K μ)) := by
    rw [K_mul_E, smul_mul_assoc, mul_assoc, K_mul_K_comm]
  exact (mul_neg_eq_neg_mul_mul _ _ _).trans ((congrArg Neg.neg h1).trans
    (neg_smul_mul_eq _ _ _ _))

theorem F_mul_K_mul_K_neg_mul_E (ν : ι → ℤ) (i : ι) :
    (F i * K ν : DrinfeldJimbo k A P C) * (K (-ν) * E i) = F i * E i := by
  rw [← mul_assoc, mul_assoc (F i), K_mul_K_neg, mul_one]

theorem E_mul_K_mul_K_neg_mul_F (ν : ι → ℤ) (i : ι) :
    (E i * K ν : DrinfeldJimbo k A P C) * (K (-ν) * F i) = E i * F i := by
  rw [← mul_assoc, mul_assoc (E i), K_mul_K_neg, mul_one]

theorem K_neg_mul_E_mul_F_mul_K (ν : ι → ℤ) (i : ι) :
    (K (-ν) * E i : DrinfeldJimbo k A P C) * (F i * K ν) = E i * F i := by
  rw [K_mul_E, smul_mul_assoc, mul_assoc, ← mul_assoc (K (-ν)), K_mul_F, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_assoc, K_neg_mul_K, mul_one, val_zpow_mul_val_zpow_neg,
    one_smul]

theorem K_neg_mul_F_mul_E_mul_K (ν : ι → ℤ) (i : ι) :
    (K (-ν) * F i : DrinfeldJimbo k A P C) * (E i * K ν) = F i * E i := by
  rw [K_mul_F, smul_mul_assoc, mul_assoc, ← mul_assoc (K (-ν)), K_mul_E, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_assoc, K_neg_mul_K, mul_one, val_zpow_neg_mul_val_zpow,
    one_smul]

theorem braid_E_F_aux (ν : ι → ℤ) (i : ι) :
    (-(F i * K ν) * -(K (-ν) * E i) - -(K (-ν) * E i) * -(F i * K ν) : DrinfeldJimbo k A P C) =
      -(E i * F i - F i * E i) :=
  (neg_mul_neg_sub_neg_mul_neg _ _).trans (by
    rw [F_mul_K_mul_K_neg_mul_E, K_neg_mul_E_mul_F_mul_K]
    exact (neg_sub _ _).symm)

theorem braidInv_E_F_aux (ν : ι → ℤ) (i : ι) :
    (-(K (-ν) * F i) * -(E i * K ν) - -(E i * K ν) * -(K (-ν) * F i) : DrinfeldJimbo k A P C) =
      -(E i * F i - F i * E i) :=
  (neg_mul_neg_sub_neg_mul_neg _ _).trans (by
    rw [K_neg_mul_F_mul_E_mul_K, E_mul_K_mul_K_neg_mul_F]
    exact (neg_sub _ _).symm)

end Commutation


section Lusztig

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Subsingleton ι] {A P C : Matrix ι ι ℤ}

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
      exact (braid_E_F_aux (C i) i).trans ((congrArg Neg.neg (E_mul_F_sub_F_mul_E i)).trans
        (neg_smul_sub _ _ _))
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
      exact (braidInv_E_F_aux (C i) i).trans ((congrArg Neg.neg (E_mul_F_sub_F_mul_E i)).trans
        (neg_smul_sub _ _ _))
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
  apply algHom_ext
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidInvHom_E, map_neg, map_mul,
      braidHom_K_neg, braidHom_F]
    exact (neg_mul_neg_assoc _ _ _).trans (by rw [K_mul_K_neg, one_mul])
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidInvHom_F, map_neg, map_mul,
      braidHom_E, braidHom_K]
    exact (neg_neg_mul _ _).trans (by rw [mul_assoc, K_mul_K_neg, mul_one])
  · intro μ
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidInvHom_K, braidHom_K_neg]

theorem braidInvHom_comp_braidHom :
    (braidInvHom k A P C).comp (braidHom k A P C) = AlgHom.id (RatFunc k) _ := by
  apply algHom_ext
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidHom_E, map_neg, map_mul,
      braidInvHom_F, braidInvHom_K]
    exact (neg_neg_mul _ _).trans (by rw [mul_assoc, K_mul_K_neg, mul_one])
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidHom_F, map_neg, map_mul,
      braidInvHom_K_neg, braidInvHom_E]
    exact (neg_mul_neg_assoc _ _ _).trans (by rw [K_mul_K_neg, one_mul])
  · intro μ
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidHom_K, braidInvHom_K_neg]

end Lusztig


inductive Sl2Node
  | α
  deriving DecidableEq

instance : Unique Sl2Node where
  default := .α
  uniq x := by cases x; rfl

def gramSl2 : Matrix Sl2Node Sl2Node ℤ := Matrix.of fun _ _ => 2

theorem simpleReflection_sl2 (i : Sl2Node) (μ : Sl2Node → ℤ) :
    simpleReflection gramSl2 gramSl2 1 i μ = -μ := by
  cases i
  funext x
  cases x
  simp only [simpleReflection, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Matrix.vecMul,
    dotProduct, Fintype.sum_subsingleton _ Sl2Node.α, gramSl2, Matrix.of_apply,
    Matrix.one_apply_eq, smul_eq_mul]
  omega


section Sign

variable {ι : Type*} [Fintype ι]

def sign (μ : ι → ℤ) : RatFunc ℚ := (((∑ j, μ j).negOnePow : ℤˣ) : ℤ)

theorem sign_zero : sign (0 : ι → ℤ) = 1 := by
  simp [sign]

theorem sign_add (μ ν : ι → ℤ) : sign (μ + ν) = sign μ * sign ν := by
  simp only [sign, Pi.add_apply, Finset.sum_add_distrib, Int.negOnePow_add, Units.val_mul,
    Int.cast_mul]

theorem sign_neg (μ : ι → ℤ) : sign (-μ) = sign μ := by
  simp only [sign, Pi.neg_apply, Finset.sum_neg_distrib, Int.negOnePow_neg]

theorem sign_mul_self (μ : ι → ℤ) : sign μ * sign μ = 1 := by
  rw [sign, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

end Sign

section Twist

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Subsingleton ι] {A P C : Matrix ι ι ℤ}


theorem smul_mul_neg_eq {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (e c : R) (k x : S)
    (h : k * x = c • (x * k)) : (e • k) * -x = c • (-x * (e • k)) := by
  rw [smul_mul_assoc, mul_neg, h, neg_mul, mul_smul_comm, smul_neg, smul_neg, smul_comm]

theorem smul_mul_eq {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (e c : R) (k x : S)
    (h : k * x = c • (x * k)) : (e • k) * x = c • (x * (e • k)) := by
  rw [smul_mul_assoc, h, mul_smul_comm, smul_comm]

theorem neg_comm_eq {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (s : R) (a b k k' : S)
    (h : a * b - b * a = s • (k - k')) :
    -a * b - b * -a = s • ((-1 : R) • k - (-1 : R) • k') := by
  rw [neg_one_smul, neg_one_smul, neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub,
    ← neg_sub, h, ← smul_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

theorem neg_mul_neg_one_smul {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (f k : S) :
    -(f * ((-1 : R) • k)) = -(-(f * k)) := by
  rw [neg_one_smul, mul_neg]

theorem neg_neg_one_smul_mul_neg {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (k e : S) :
    -(((-1 : R) • k) * -e) = -(k * e) := by
  rw [neg_one_smul, neg_mul_neg]

theorem neg_one_smul_mem {R S : Type*} [CommRing R] [Ring S] [Algebra R S] (U : Subring S)
    {x : S} (hx : x ∈ U) : (-1 : R) • x ∈ U := by
  rw [neg_one_smul]
  exact neg_mem hx

variable (A P C) in
def twistGen : Generator ι ι → DrinfeldJimbo ℚ A P C
  | .E j => -E j
  | .F j => F j
  | .K μ => sign μ • K μ

variable (A P) in
def twistHom (hC : ∀ i, sign (C i) = -1) :
    DrinfeldJimbo ℚ A P C →ₐ[RatFunc ℚ] DrinfeldJimbo ℚ A P C :=
  RingQuot.liftAlgHom (RatFunc ℚ) ⟨FreeAlgebra.lift (RatFunc ℚ) (twistGen A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, twistGen, sign_zero, one_smul, K_zero_eq_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, twistGen]
      exact (smul_mul_smul_comm _ _ _ _).trans (by rw [K_mul_K, sign_add])
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, twistGen]
      exact smul_mul_neg_eq _ _ _ _ (K_mul_E μ i)
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, twistGen]
      exact smul_mul_eq _ _ _ _ (K_mul_F μ i)
    | E_F i j =>
      obtain rfl : i = j := Subsingleton.elim i j
      simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, twistGen,
        sign_neg, hC]
      exact neg_comm_eq _ _ _ _ _ (E_mul_F_sub_F_mul_E i)
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

variable (hC : ∀ i, sign (C i) = -1)
include hC

theorem twistHom_E (i : ι) : twistHom A P hC (E i) = -E i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem twistHom_F (i : ι) : twistHom A P hC (F i) = F i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem twistHom_K (μ : ι → ℤ) : twistHom A P hC (K μ) = sign μ • K μ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem twistHom_twistHom (x : DrinfeldJimbo ℚ A P C) :
    twistHom A P hC (twistHom A P hC x) = x := by
  suffices h : (twistHom A P hC).comp (twistHom A P hC) = AlgHom.id (RatFunc ℚ) _ from
    DFunLike.congr_fun h x
  apply algHom_ext
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, twistHom_E, map_neg, neg_neg]
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, twistHom_F]
  · intro μ
    simp only [AlgHom.comp_apply, AlgHom.id_apply, twistHom_K, map_smul, smul_smul,
      sign_mul_self, one_smul]


variable (hs : ∀ i μ, simpleReflection A P C i μ = -μ)


variable (R : Type*) [CommRing R] (ζ : Rˣ)


theorem twistHom_mem_positivePart (x : DrinfeldJimbo ℚ A P C) (hx : x ∈ positivePart ℚ A P C) :
    twistHom A P hC x ∈ positivePart ℚ A P C := by
  suffices h : positivePart ℚ A P C ≤ (positivePart ℚ A P C).comap (twistHom A P hC) from h hx
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  show twistHom A P hC (E i) ∈ positivePart ℚ A P C
  rw [twistHom_E]
  exact neg_mem (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem twistHom_mem_negativePart (x : DrinfeldJimbo ℚ A P C) (hx : x ∈ negativePart ℚ A P C) :
    twistHom A P hC x ∈ negativePart ℚ A P C := by
  suffices h : negativePart ℚ A P C ≤ (negativePart ℚ A P C).comap (twistHom A P hC) from h hx
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  show twistHom A P hC (F i) ∈ negativePart ℚ A P C
  rw [twistHom_F]
  exact Algebra.subset_adjoin ⟨i, rfl⟩



omit [DecidableEq ι] [Subsingleton ι] hC in
theorem neg_one_zpow_one_smul {S : Type*} [Ring S] [Algebra R S] (y : S) :
    ((((-1 : Rˣ) ^ (1 : ℤ) : Rˣ) : R)) • y = -y := by
  rw [zpow_one, Units.val_neg, Units.val_one, neg_one_smul]

end Twist


theorem sign_sl2 (i : Sl2Node) : sign ((1 : Matrix Sl2Node Sl2Node ℤ) i) = -1 := by
  cases i
  simp [sign, Int.negOnePow_one]

instance isCyclotomicExtension_three : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

def zeta3 : (CyclotomicField 3 ℚ)ˣ :=
  ((IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).isUnit (by norm_num)).unit

theorem zeta3_isPrimitiveRoot : IsPrimitiveRoot ((zeta3 : (CyclotomicField 3 ℚ)ˣ) :
    CyclotomicField 3 ℚ) 3 :=
  IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)

end RT.Witnesses.RepresentationTheory.QuantumGroup.RootOfUnity.SmallQuantumGroup
