import Canon.RepresentationTheory.QuantumGroup.Forms.UqAt
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Defs


noncomputable section
open FreeAlgebra CategoryTheory
universe u

inductive TaftAlgebra.Gen | g | x

open TaftAlgebra in
inductive TaftAlgebra.Rel (k : Type u) [CommRing k] (q : k) (n : ℕ) :
    FreeAlgebra k Gen → FreeAlgebra k Gen → Prop
  | g_pow : TaftAlgebra.Rel k q n (ι k Gen.g ^ n) 1
  | x_pow : TaftAlgebra.Rel k q n (ι k Gen.x ^ n) 0
  | g_x : TaftAlgebra.Rel k q n (ι k Gen.g * ι k Gen.x) (q • (ι k Gen.x * ι k Gen.g))

abbrev TaftAlgebra (k : Type u) [CommRing k] (q : k) (n : ℕ) : Type u :=
  RingQuot (TaftAlgebra.Rel k q n)

inductive NicholsHopfAlgebra.Gen (n : ℕ) | g | x (i : Fin n)

open NicholsHopfAlgebra in
inductive NicholsHopfAlgebra.Rel (k : Type u) [CommRing k] (n : ℕ) :
    FreeAlgebra k (Gen n) → FreeAlgebra k (Gen n) → Prop
  | g_sq : NicholsHopfAlgebra.Rel k n (ι k Gen.g * ι k Gen.g) 1
  | g_x (i : Fin n) :
      NicholsHopfAlgebra.Rel k n (ι k Gen.g * ι k (Gen.x i)) (-(ι k (Gen.x i) * ι k Gen.g))
  | x_sq (i : Fin n) : NicholsHopfAlgebra.Rel k n (ι k (Gen.x i) * ι k (Gen.x i)) 0
  | x_x (i j : Fin n) :
      NicholsHopfAlgebra.Rel k n (ι k (Gen.x i) * ι k (Gen.x j)) (-(ι k (Gen.x j) * ι k (Gen.x i)))

abbrev NicholsHopfAlgebra (k : Type u) [CommRing k] (n : ℕ) : Type u :=
  RingQuot (NicholsHopfAlgebra.Rel k n)

open NicholsHopfAlgebra TensorProduct in
def NicholsHopfAlgebra.comul (k : Type u) [CommRing k] (n : ℕ) :
    NicholsHopfAlgebra k n →ₐ[k] NicholsHopfAlgebra k n ⊗[k] NicholsHopfAlgebra k n :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .g => RingQuot.mkAlgHom k (Rel k n) (ι k Gen.g) ⊗ₜ RingQuot.mkAlgHom k (Rel k n) (ι k Gen.g)
    | .x i => RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) ⊗ₜ
        RingQuot.mkAlgHom k (Rel k n) (ι k Gen.g) +
          1 ⊗ₜ RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)),
    by
    have hgg : RingQuot.mkAlgHom k (Rel k n) (ι k Gen.g) * RingQuot.mkAlgHom k (Rel k n) (ι k Gen.g)
        = 1 := by
      rw [← map_mul, RingQuot.mkAlgHom_rel k Rel.g_sq, map_one]
    have hgx : ∀ i, RingQuot.mkAlgHom k (Rel k n) (ι k Gen.g) *
        RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) = -(RingQuot.mkAlgHom k (Rel k n)
          (ι k (Gen.x i)) * RingQuot.mkAlgHom k (Rel k n) (ι k Gen.g)) := fun i => by
      rw [← map_mul, RingQuot.mkAlgHom_rel k (Rel.g_x i), map_neg, map_mul]
    have hxx : ∀ i, RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) *
        RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) = 0 := fun i => by
      rw [← map_mul, RingQuot.mkAlgHom_rel k (Rel.x_sq i), map_zero]
    have hxy : ∀ i j, RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) *
        RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x j)) = -(RingQuot.mkAlgHom k (Rel k n)
          (ι k (Gen.x j)) * RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i))) := fun i j => by
      rw [← map_mul, RingQuot.mkAlgHom_rel k (Rel.x_x i j), map_neg, map_mul]
    rintro _ _ ⟨⟩
    · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, Algebra.TensorProduct.tmul_mul_tmul,
        hgg, Algebra.TensorProduct.one_def]
    · simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply, mul_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, hgg, hgx, one_mul, mul_one, neg_tmul, tmul_neg]
      abel
    · simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, mul_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, hgg, hgx, hxx, one_mul, mul_one, tmul_neg, tmul_zero,
        zero_tmul]
      abel
    · rename_i i j
      simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply, mul_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, hgg, hgx, one_mul, mul_one]
      rw [hxy i j]
      simp only [neg_tmul, tmul_neg]
      abel⟩

open NicholsHopfAlgebra in
def NicholsHopfAlgebra.counit (k : Type u) [CommRing k] (n : ℕ) : NicholsHopfAlgebra k n →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun | .g => 1 | .x _ => 0, by
    rintro _ _ ⟨⟩ <;> simp⟩

open NicholsHopfAlgebra in
def NicholsHopfAlgebra.antipode (k : Type u) [CommRing k] (n : ℕ) :
    NicholsHopfAlgebra k n →ₐ[k] (NicholsHopfAlgebra k n)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .g => MulOpposite.op (RingQuot.mkAlgHom k (Rel k n) (ι k Gen.g))
    | .x i => MulOpposite.op (-(RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) *
        RingQuot.mkAlgHom k (Rel k n) (ι k Gen.g))), by
    intro a b h
    apply MulOpposite.unop_injective
    set G := RingQuot.mkAlgHom k (Rel k n) (ι k Gen.g) with hG
    have hgg : G * G = 1 := by rw [hG, ← map_mul, RingQuot.mkAlgHom_rel k Rel.g_sq, map_one]
    have hgx : ∀ i, G * RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) =
        -(RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) * G) := fun i => by
      rw [hG, ← map_mul, RingQuot.mkAlgHom_rel k (Rel.g_x i), map_neg, map_mul]
    have hxx : ∀ i, RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) *
        RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) = 0 := fun i => by
      rw [← map_mul, RingQuot.mkAlgHom_rel k (Rel.x_sq i), map_zero]
    have hxy : ∀ i j, RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) *
        RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x j)) = -(RingQuot.mkAlgHom k (Rel k n)
          (ι k (Gen.x j)) * RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i))) := fun i j => by
      rw [← map_mul, RingQuot.mkAlgHom_rel k (Rel.x_x i j), map_neg, map_mul]
    have hnm : ∀ a b : NicholsHopfAlgebra k n, -a * b = -(a * b) := fun a b => neg_mul a b
    have hmn : ∀ a b : NicholsHopfAlgebra k n, a * -b = -(a * b) := fun a b => mul_neg a b
    have hnmn : ∀ a b : NicholsHopfAlgebra k n, -a * -b = a * b := fun a b => neg_mul_neg a b
    have hnn : ∀ a : NicholsHopfAlgebra k n, -(-a) = a := fun a => neg_neg a
    have hn0 : -(0 : NicholsHopfAlgebra k n) = 0 := neg_zero
    have hS : ∀ a b : NicholsHopfAlgebra k n, G * a = -(a * G) → b * G * (a * G) = -(b * a) := by
      intro a b hab
      rw [mul_assoc, ← mul_assoc G a, hab, hnm, mul_assoc, hgg, mul_one, hmn]
    cases h with
    | g_sq =>
      simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, MulOpposite.unop_mul,
        MulOpposite.unop_op, MulOpposite.unop_one]
      exact hgg
    | g_x i =>
      simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply, MulOpposite.unop_mul,
        MulOpposite.unop_op, MulOpposite.unop_neg]
      show -(RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) * G) * G =
        -(G * -(RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) * G))
      rw [hnm, mul_assoc, hgg, mul_one, hmn, hnn, ← mul_assoc, hgx i, hnm, mul_assoc, hgg,
        mul_one]
    | x_sq i =>
      simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, MulOpposite.unop_mul,
        MulOpposite.unop_op, MulOpposite.unop_zero]
      show -(RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) * G) *
        -(RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) * G) = 0
      rw [hnmn, hS _ _ (hgx i), hxx i, hn0]
    | x_x i j =>
      simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply, MulOpposite.unop_mul,
        MulOpposite.unop_op, MulOpposite.unop_neg]
      show -(RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x j)) * G) *
          -(RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) * G) =
        -(-(RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x i)) * G) *
          -(RingQuot.mkAlgHom k (Rel k n) (ι k (Gen.x j)) * G))
      rw [hnmn, hnmn, hS _ _ (hgx i), hS _ _ (hgx j), hxy i j, hnn]⟩

namespace QuantumGroup

inductive SmallUqsl2.Rel {k : Type u} [CommRing k] (q : kˣ) (ℓ : ℕ) : Uqsl2 q → Uqsl2 q → Prop
  | E_pow : SmallUqsl2.Rel q ℓ ((UqAt.gen _ 1 q (.E ()) : Uqsl2 q) ^ ℓ) 0
  | F_pow : SmallUqsl2.Rel q ℓ ((UqAt.gen _ 1 q (.F ()) : Uqsl2 q) ^ ℓ) 0
  | K_pow : SmallUqsl2.Rel q ℓ ((UqAt.gen _ 1 q (.K ()) : Uqsl2 q) ^ ℓ) 1

abbrev SmallUqsl2 {k : Type u} [CommRing k] (q : kˣ) (ℓ : ℕ) : Type u :=
  RingQuot (SmallUqsl2.Rel q ℓ)

/-- The small quantum group of `sl₂` at a root of unity `q`: the quotient of `U_q(sl₂)` by
`E ^ ℓ = 0`, `F ^ ℓ = 0` and `K ^ ℓ = 1`, where `ℓ` is the order of `q ^ 2`.

If the order of `q` is odd, which is the source's case, `ℓ` is that order. If it is even, which the
source leaves out, `ℓ` is half of it: at `q = i` this makes `E ^ 2` and `F ^ 2` zero. Some authors
ask only `K ^ (2 * ℓ) = 1` for even order; their algebra is larger than this one. At `q = 1` and
`q = -1`, where `ℓ = 1`, the quotient is the ground ring. There is no such algebra for a unit of
infinite order, and the second argument excludes those. -/
abbrev SmallUqsl2.atOrder {k : Type u} [CommRing k] (q : kˣ) (_hq : IsOfFinOrder q) : Type u :=
  SmallUqsl2 q (orderOf (q ^ 2))

variable (k : Type u) [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)

def ratParam : (RatFunc k)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

abbrev Uvrat : Type u := UqAt A d (ratParam k)

abbrev Uvratsl2 (k : Type u) [Field k] : Type u := Uqsl2 (ratParam k)

def deConciniKacForm : Subalgebra k (Uvrat k A d) :=
  Algebra.adjoin k
    ({algebraMap _ _ (RatFunc.X : RatFunc k), algebraMap _ _ (RatFunc.X⁻¹ : RatFunc k)} ∪
      Set.range (UqAt.gen A d (ratParam k)))

def deConciniKacFormsl2 (k : Type u) [Field k] : Subalgebra k (Uvratsl2 k) :=
  deConciniKacForm k (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1

/-- The divided powers `E_i^(n) = E_i^n / [n]!` and `F_i^(n) = F_i^n / [n]!`, the quantum factorial
taken at `v ^ d i`; for the `K_i^{±1}` the ordinary powers.  If the quantum factorial is zero, the
divided power is zero. -/
def Uvrat.dividedPower : Gen I → ℕ → Uvrat k A d
  | .E i, n => (balancedFactorial (ratParam k ^ d i) n)⁻¹ • UqAt.gen A d (ratParam k) (.E i) ^ n
  | .F i, n => (balancedFactorial (ratParam k ^ d i) n)⁻¹ • UqAt.gen A d (ratParam k) (.F i) ^ n
  | g, n => UqAt.gen A d (ratParam k) g ^ n

/-- Lusztig's form of the rational quantum group: the subalgebra over `k[v, v⁻¹]` that the
`K_i^{±1}` and the divided powers of the `E_i` and `F_i` generate.  The form of a semisimple Lie
algebra that the divided powers of all its root vectors generate over `ℚ[v, v⁻¹]` is
`QuantumGroup.Uq.lusztigRootForm`.

See more: egno-tensor-categories p.120
See more: egno-tensor-categories p.118
See more: egno-tensor-categories p.119
Convention: `k` is any field, `A` any integer matrix, and the `d i` are any natural numbers, the source's being positive; if `d i = 0` and `k` has positive characteristic, a quantum factorial can be zero, and the divided power is then zero too. -/
def lusztigForm : Subalgebra k (Uvrat k A d) :=
  Algebra.adjoin k
    ({algebraMap _ _ (RatFunc.X : RatFunc k), algebraMap _ _ (RatFunc.X⁻¹ : RatFunc k)} ∪
      Set.range fun p : Gen I × ℕ => Uvrat.dividedPower k A d p.1 p.2)

/-- The specialisation at `q` of a form `B` of the rational quantum group: the quotient of `B` by
the relation `v = q`. For a form that contains `v` and `v⁻¹`, as the De Concini–Kac and Lusztig
forms do, this is `B ⊗_{k[v,v⁻¹]} k` along `v ↦ q`.

See more: egno-tensor-categories p.120
See more: egno-tensor-categories p.118
See more: egno-tensor-categories p.119
Convention: `B` is any k-subalgebra, the source's being the forms with `v^{±1} ∈ B`, where `v` is central and the quotient by `v - q` is the base change; outside that domain, if `v` or the scalar `q` is not in `B`, nothing is imposed and the value is `B`. -/
abbrev specialize (B : Subalgebra k (Uvrat k A d)) (q : kˣ) : Type u := RingQuot fun a b : B =>
  (a : Uvrat k A d) = algebraMap _ _ (RatFunc.X : RatFunc k) ∧ (b : Uvrat k A d) = algebraMap k _ q

def frobeniusRel (q : kˣ) (a b : lusztigForm k A d) : Prop :=
  ((a : Uvrat k A d) = algebraMap _ _ (RatFunc.X : RatFunc k) ∧
      (b : Uvrat k A d) = algebraMap k _ q) ∨
    ∃ i, (((a : Uvrat k A d) = UqAt.gen A d _ (.E i) ∨
      (a : Uvrat k A d) = UqAt.gen A d _ (.F i)) ∧ b = 0) ∨
      ((a : Uvrat k A d) = UqAt.gen A d _ (.K i) ∧ b = 1)

def quantumFrobenius (q : kˣ) :
    specialize k A d (lusztigForm k A d) q →ₐ[k] RingQuot (frobeniusRel k A d q) :=
  RingQuot.liftAlgHom k ⟨RingQuot.mkAlgHom k _, fun _ _ h => RingQuot.mkAlgHom_rel k (Or.inl h)⟩

variable {k} (q : kˣ)

def IsTypeI (M : Type*) [AddCommGroup M] [Module (UqAt A d q) M] : Prop :=
  ∀ m : M, m ∈ AddSubmonoid.closure {x : M | ∃ n : I → ℤ, ∀ i,
    UqAt.gen A d q (.K i) • x = algebraMap k (UqAt A d q) (((q ^ d i) ^ n i : kˣ) : k) • x}

def vermaIdeal (μ : I → ℤ) : Submodule (UqAt A d q) (UqAt A d q) :=
  Submodule.span _ (Set.range (fun i => UqAt.gen A d q (.E i)) ∪
    Set.range fun i => UqAt.gen A d q (.K i) - algebraMap k _ (((q ^ d i) ^ μ i : kˣ) : k))

abbrev Verma (μ : I → ℤ) : Type u := UqAt A d q ⧸ vermaIdeal A d q μ

abbrev Cq : Type (u + 1) := ObjectProperty.FullSubcategory fun M : ModuleCat.{u} (UqAt A d q) =>
  Module.Finite k ((ModuleCat.restrictScalars (algebraMap k (UqAt A d q))).obj M) ∧ IsTypeI A d q M

/-- The linear span, among all functions on the algebra, of the matrix coefficients of the objects
of `Cq`; only the `k`-module, without any product or coproduct. -/
def matrixCoefficientSpan : Submodule k (UqAt A d q → k) :=
  Submodule.span k {φ | ∃ (X : Cq A d q) (v : X.obj)
    (f : (ModuleCat.restrictScalars (algebraMap k (UqAt A d q))).obj X.obj →ₗ[k] k),
    φ = fun u => f (u • v : X.obj)}

end QuantumGroup
