import Mathlib.Algebra.Quandle
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.LinearCombination

universe u v

open Quandles LaurentPolynomial

/-- The quandle operation in the field's right-operation convention: `x ∗ y = S_y(x)`, which is
Mathlib's left action `y ◃ x`. In this form the quandle axioms read `x ∗ x = x`, `x ↦ x ∗ y`
bijective, and `(x ∗ y) ∗ z = (x ∗ z) ∗ (y ∗ z)`.
See more: ohtsuki-problems-invariants, §5, unnumbered, prose (p. 455).
Catalogue: qt-def-quandle. -/
def Shelf.rightAct {S : Type u} [Shelf S] (x y : S) : S := y ◃ x

/-- `x ∗ y` is the field's right quandle operation `Shelf.rightAct x y`, that is `y ◃ x`.
See more: ohtsuki-problems-invariants, §5, unnumbered, prose (p. 455).
Catalogue: qt-def-quandle. -/
scoped[Quandles] infixl:65 " ∗ " => Shelf.rightAct

/-- An isomorphism of quandles: a bijective homomorphism, that is, a bijection `f` with
`f (a ∗ b) = f a ∗ f b` for all `a`, `b`. A homomorphism is Mathlib's `ShelfHom` (`Q →◃ Q'`), and
an automorphism of `Q` is an element of `Q ≃◃ Q`.
See more: cjkls-quandle-cohomology-state p.20
Convention: the operation is Mathlib's left action, `a ∗ b = b ◃ a`, and the definition is stated for any two shelves (sets with a self-distributive operation), quandles being the source's case.
Catalogue: qt-def-quandle-homomorphism. -/
structure ShelfEquiv (S₁ : Type u) (S₂ : Type v) [Shelf S₁] [Shelf S₂] extends S₁ ≃ S₂ where
  /-- The bijection respects the operation. -/
  map_act' : ∀ {x y : S₁}, toFun (x ◃ y) = toFun x ◃ toFun y

/-- `S₁ ≃◃ S₂` is the type of shelf (rack, quandle) isomorphisms `ShelfEquiv S₁ S₂`.
See more: ohtsuki-problems-invariants, §5, unnumbered, prose (p. 455).
Catalogue: qt-def-quandle-homomorphism. -/
scoped[Quandles] infixr:25 " ≃◃ " => ShelfEquiv

/-- A subquandle of `Q`: a subset closed under the operation and under its inverse, hence itself a
quandle under the restricted operation (`Subquandle.instQuandle`). Closure under `∗` alone makes
the restricted `S_y` injective but not surjective when `Q` is infinite, so both are required.
See more: ohtsuki-problems-invariants, §5, unnumbered, prose (p. 455).
Catalogue: qt-def-quandle-homomorphism. -/
structure Subquandle (Q : Type u) [Quandle Q] where
  /-- The underlying subset. -/
  carrier : Set Q
  /-- Closure under the operation. -/
  act_mem' : ∀ {x y : Q}, x ∈ carrier → y ∈ carrier → x ◃ y ∈ carrier
  /-- Closure under the inverse operation. -/
  invAct_mem' : ∀ {x y : Q}, x ∈ carrier → y ∈ carrier → x ◃⁻¹ y ∈ carrier

/-- A subquandle is a quandle under the restriction of the ambient operation.
See more: ohtsuki-problems-invariants, §5, unnumbered, prose (p. 455).
Catalogue: qt-def-quandle-homomorphism. -/
instance Subquandle.instQuandle {Q : Type u} [Quandle Q] (S : Subquandle Q) :
    Quandle S.carrier where
  act x y := ⟨x.1 ◃ y.1, S.act_mem' x.2 y.2⟩
  self_distrib := Subtype.ext Shelf.self_distrib
  invAct x y := ⟨x.1 ◃⁻¹ y.1, S.invAct_mem' x.2 y.2⟩
  left_inv x y := Subtype.ext (Rack.left_inv x.1 y.1)
  right_inv x y := Subtype.ext (Rack.right_inv x.1 y.1)
  fix := Subtype.ext Quandle.fix

namespace Quandle

/-- The trivial quandle on a set `X`: `x ∗ y = x` for all `x, y`. The trivial quandle `T_n` of
order `n` is `Trivial (Fin n)`; `Trivial (Fin 0)` is the empty quandle.
See more: ohtsuki-problems-invariants, §5.4, unnumbered remark (p. 461).
Catalogue: qt-def-trivial-quandle. -/
def Trivial (X : Type u) : Type u := X

/-- The trivial quandle structure: every `S_y` is the identity.
See more: ohtsuki-problems-invariants, §5.4, unnumbered remark (p. 461).
Catalogue: qt-def-trivial-quandle. -/
instance Trivial.instQuandle (X : Type u) : Quandle (Trivial X) where
  act _ x := x
  self_distrib := rfl
  invAct _ x := x
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  fix := rfl

/-- The Alexander quandle `ℤ[t^{±1}]/J` of an ideal `J` of the Laurent polynomial ring: the
quotient module, with `x ∗ y = t x + (1 - t) y` (so `y ◃ x = t x + (1 - t) y`).
See more: ohtsuki-problems-invariants, §5, unnumbered, prose (p. 455).
Catalogue: qt-def-alexander-quandle. -/
def Alexander (J : Ideal ℤ[T;T⁻¹]) : Type := ℤ[T;T⁻¹] ⧸ J

/-- The Alexander quandle structure `y ◃ x = t x + (1 - t) y`, with inverse
`y ◃⁻¹ x = t⁻¹ x + (1 - t⁻¹) y`.
See more: ohtsuki-problems-invariants, §5, unnumbered, prose (p. 455).
Catalogue: qt-def-alexander-quandle. -/
noncomputable instance Alexander.instQuandle (J : Ideal ℤ[T;T⁻¹]) : Quandle (Alexander J) where
  act (y x : ℤ[T;T⁻¹] ⧸ J) := Ideal.Quotient.mk J (T 1) * x + (1 - Ideal.Quotient.mk J (T 1)) * y
  self_distrib {x y z : ℤ[T;T⁻¹] ⧸ J} := by show (_ : ℤ[T;T⁻¹] ⧸ J) = _; ring
  invAct (y x : ℤ[T;T⁻¹] ⧸ J) :=
    Ideal.Quotient.mk J (T (-1)) * x + (1 - Ideal.Quotient.mk J (T (-1))) * y
  left_inv (y x : ℤ[T;T⁻¹] ⧸ J) := by
    have h : Ideal.Quotient.mk J (T 1) * Ideal.Quotient.mk J (T (-1)) = 1 := by
      rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
    show (_ : ℤ[T;T⁻¹] ⧸ J) = _
    linear_combination (x - y) * h
  right_inv (y x : ℤ[T;T⁻¹] ⧸ J) := by
    have h : Ideal.Quotient.mk J (T 1) * Ideal.Quotient.mk J (T (-1)) = 1 := by
      rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
    show (_ : ℤ[T;T⁻¹] ⧸ J) = _
    linear_combination (x - y) * h
  fix {x : ℤ[T;T⁻¹] ⧸ J} := by show (_ : ℤ[T;T⁻¹] ⧸ J) = _; ring

/-- The conjugation quandle of a group `G` in the field's convention: `x ∗ y = y⁻¹ x y` (so
`y ◃ x = y⁻¹ x y`). Mathlib's `Quandle.Conj G` has `x ∗ y = y x y⁻¹`, which is the dual of this
one; the two are isomorphic through `x ↦ x⁻¹`.
See more: ohtsuki-problems-invariants, §5, unnumbered, prose (p. 455).
Catalogue: qt-def-conjugation-quandle. -/
def RightConj (G : Type u) : Type u := G

/-- The conjugation quandle structure `y ◃ x = y⁻¹ x y`, with inverse `y ◃⁻¹ x = y x y⁻¹`.
See more: ohtsuki-problems-invariants, §5, unnumbered, prose (p. 455).
Catalogue: qt-def-conjugation-quandle. -/
instance RightConj.instQuandle (G : Type u) [Group G] : Quandle (RightConj G) where
  act (y x : G) := y⁻¹ * x * y
  self_distrib {x y z : G} := by
    show (_ : G) = _; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  invAct (y x : G) := y * x * y⁻¹
  left_inv (y x : G) := by
    show (_ : G) = _; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  right_inv (y x : G) := by
    show (_ : G) = _; simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  fix {x : G} := by show (_ : G) = _; simp only [inv_mul_cancel, one_mul]

/-- The generalized conjugation quandle of a group `G` with exponent `m`:
`x ∗ y = y^{-m} x y^m` (so `y ◃ x = y^{-m} x y^m`). For `m = 1` it is the conjugation quandle
`RightConj G`; for `m = 0` it is the trivial quandle on `G`.
See more: ohtsuki-problems-invariants, Problem 5.5, unnumbered construction (J.S. Carter) (p. 460).
Catalogue: qt-def-generalized-conjugation-quandle-s-n-m-of-the-symmetric-group. -/
def ConjPow (G : Type u) (m : ℕ) : Type u := G

/-- The quandle structure `y ◃ x = (y^m)⁻¹ x y^m`, with inverse `y ◃⁻¹ x = y^m x (y^m)⁻¹`.
See more: ohtsuki-problems-invariants, Problem 5.5, unnumbered construction (J.S. Carter) (p. 460).
Catalogue: qt-def-generalized-conjugation-quandle-s-n-m-of-the-symmetric-group. -/
instance ConjPow.instQuandle (G : Type u) [Group G] (m : ℕ) : Quandle (ConjPow G m) where
  act (y x : G) := (y ^ m)⁻¹ * x * y ^ m
  self_distrib {x y z : G} := by
    have h : ∀ a b : G, (a⁻¹ * b * a) ^ m = a⁻¹ * b ^ m * a := fun a b => by
      have := conj_pow (i := m) (a := a⁻¹) (b := b); rwa [inv_inv] at this
    show (_ : G) = _; rw [h]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  invAct (y x : G) := y ^ m * x * (y ^ m)⁻¹
  left_inv (y x : G) := by
    show (_ : G) = _; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  right_inv (y x : G) := by
    show (_ : G) = _; simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  fix {x : G} := by
    show (_ : G) = _; rw [mul_assoc, (Commute.self_pow x m).eq, inv_mul_cancel_left]

/-- The quandle `S_n^m`: the symmetric group `S_n` (Mathlib's `Equiv.Perm (Fin n)`) with
`x ∗ y = y^{-m} x y^m`.
See more: ohtsuki-problems-invariants, Problem 5.5, unnumbered construction (J.S. Carter) (p. 460).
Catalogue: qt-def-generalized-conjugation-quandle-s-n-m-of-the-symmetric-group. -/
abbrev SymmetricConjPow (n m : ℕ) : Type := ConjPow (Equiv.Perm (Fin n)) m

end Quandle
