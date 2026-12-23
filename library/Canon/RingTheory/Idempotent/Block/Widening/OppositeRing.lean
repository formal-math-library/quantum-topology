import Canon.RingTheory.Idempotent.Block
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Ring.Ext
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Matrix.Basis
import Mathlib.SetTheory.Cardinal.Finite

namespace OppositeRingAgreement

open MulOpposite

/-- Mathlib's `Aᵐᵒᵖ` is `A` under the bijection `op`, with the same addition and the reversed
product. Moreover: every
ring `B` with a bijection `e : A → B` that keeps sums and reverses products is isomorphic to
`Aᵐᵒᵖ` by a ring isomorphism that sends `op a` to `e a`.

See more: Webb, *A Course in Finite Group Representation Theory*, §2.1, p. 15 (pdf p. 22).
Catalogue: rt-def-opposite-ring. -/
theorem mulOpposite_agreement (A : Type*) [Ring A] :
    Function.Bijective (op : A → Aᵐᵒᵖ) ∧
      (∀ a b : A, op (a + b) = op a + op b) ∧
      (∀ a b : A, op a * op b = op (b * a)) ∧
      ∀ (B : Type*) [Ring B] (e : A → B), Function.Bijective e →
        (∀ a b : A, e (a + b) = e a + e b) → (∀ a b : A, e (b * a) = e a * e b) →
          ∃ f : Aᵐᵒᵖ ≃+* B, ∀ a : A, f (op a) = e a := by
  refine ⟨op_bijective, fun a b => op_add a b, fun a b => (op_mul b a).symm, ?_⟩
  intro B _ e he hadd hmul
  let g : Aᵐᵒᵖ ≃ B := opEquiv.symm.trans (Equiv.ofBijective e he)
  refine ⟨{ g with
    map_mul' := fun x y => ?_
    map_add' := fun x y => ?_ }, fun a => rfl⟩
  · change e (unop (x * y)) = e (unop x) * e (unop y)
    rw [unop_mul, hmul]
  · change e (unop (x + y)) = e (unop x) + e (unop y)
    rw [unop_add, hadd]

/-- The ring structure `MulOpposite.instRing` carries the reversed product, the unchanged sum,
the unit `op 1` and the zero `op 0`. It is also the only ring structure on `Aᵐᵒᵖ` with the
printed addition and the printed product: any `Ring Aᵐᵒᵖ` in which `op a + op b = op (a + b)`
and `op a * op b = op (b * a)` is `MulOpposite.instRing`.

See more: Webb, *A Course in Finite Group Representation Theory*, §2.1, p. 15 (pdf p. 22).
Catalogue: rt-def-opposite-ring. -/
theorem instRing_agreement (A : Type*) [Ring A] :
    ((∀ a b : A, (MulOpposite.instRing (R := A)).mul (op a) (op b) = op (b * a) ∧
        (MulOpposite.instRing (R := A)).add (op a) (op b) = op (a + b)) ∧
      (MulOpposite.instRing (R := A)).one = op 1 ∧
        (MulOpposite.instRing (R := A)).zero = op 0) ∧
      ∀ inst : Ring Aᵐᵒᵖ,
        (∀ a b : A, inst.add (op a) (op b) = op (a + b)) →
        (∀ a b : A, inst.mul (op a) (op b) = op (b * a)) →
          inst = MulOpposite.instRing := by
  refine ⟨⟨fun a b => ⟨(op_mul b a).symm, (op_add a b).symm⟩, op_one.symm, op_zero.symm⟩, ?_⟩
  intro inst hadd hmul
  refine Ring.ext ?_ ?_
  · funext x y
    induction x using MulOpposite.rec' with | h a => ?_
    induction y using MulOpposite.rec' with | h b => ?_
    exact (hadd a b).trans (op_add a b)
  · funext x y
    induction x using MulOpposite.rec' with | h a => ?_
    induction y using MulOpposite.rec' with | h b => ?_
    exact (hmul a b).trans (op_mul b a)

/-- The product `MulOpposite.instMul` is the one binary operation on `Aᵐᵒᵖ` given by the
printed rule `a · b = ba`: an operation `m` on `Aᵐᵒᵖ` satisfies `m (op a) (op b) = op (b * a)`
for all `a, b` exactly when `m` is the product of `Aᵐᵒᵖ`.

See more: Webb, *A Course in Finite Group Representation Theory*, §2.1, p. 15 (pdf p. 22).
Catalogue: rt-def-opposite-ring. -/
theorem instMul_agreement (A : Type*) [Mul A] (m : Aᵐᵒᵖ → Aᵐᵒᵖ → Aᵐᵒᵖ) :
    (∀ a b : A, m (op a) (op b) = op (b * a)) ↔ m = (· * ·) := by
  constructor
  · intro h
    funext x y
    induction x using MulOpposite.rec' with | h a => ?_
    induction y using MulOpposite.rec' with | h b => ?_
    exact (h a b).trans (op_mul b a)
  · rintro rfl a b
    exact (op_mul b a).symm

/-- The sum `MulOpposite.instAdd` is the addition of `A` carried over by `op`: an operation `s`
on `Aᵐᵒᵖ` satisfies `s (op a) (op b) = op (a + b)` for all `a, b` exactly when `s` is the sum
of `Aᵐᵒᵖ`.

See more: Webb, *A Course in Finite Group Representation Theory*, §2.1, p. 15 (pdf p. 22).
Catalogue: rt-def-opposite-ring. -/
theorem instAdd_agreement (A : Type*) [Add A] (s : Aᵐᵒᵖ → Aᵐᵒᵖ → Aᵐᵒᵖ) :
    (∀ a b : A, s (op a) (op b) = op (a + b)) ↔ s = (· + ·) := by
  constructor
  · intro h
    funext x y
    induction x using MulOpposite.rec' with | h a => ?_
    induction y using MulOpposite.rec' with | h b => ?_
    exact (h a b).trans (op_add a b)
  · rintro rfl a b
    exact (op_add a b).symm

/-- The map `op` identifies the carrier of `A` with that of `Aᵐᵒᵖ`: it is a bijection whose
inverse is `unop`, so the two carriers have the same cardinality.

See more: Webb, *A Course in Finite Group Representation Theory*, §2.1, p. 15 (pdf p. 22).
Catalogue: rt-def-opposite-ring. -/
theorem op_agreement (A : Type*) :
    Function.Bijective (op : A → Aᵐᵒᵖ) ∧ (∀ a : A, unop (op a) = a) ∧
      (∀ x : Aᵐᵒᵖ, op (unop x) = x) ∧ Nat.card Aᵐᵒᵖ = Nat.card A :=
  ⟨op_bijective, unop_op, op_unop, Nat.card_congr opEquiv.symm⟩

/-- A value in a noncommutative ring: for the matrix units `E₀₁, E₁₀` of `M₂(ℚ)`, the
product in the opposite ring is `op E₀₁ * op E₁₀ = op (E₁₀ E₀₁) = op E₁₁`, which differs from
`op (E₀₁ E₁₀) = op E₀₀`. So the product of `Aᵐᵒᵖ` is the reversed one and not `A`'s own.

See more: Webb, *A Course in Finite Group Representation Theory*, §2.1, p. 15 (pdf p. 22).
Catalogue: rt-def-opposite-ring. -/
theorem mulOpposite_matrix_value :
    op (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) *
        op (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ)) =
      op (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ)) ∧
    op (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) *
        op (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ)) ≠
      op (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) *
        Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ)) := by
  refine ⟨?_, ?_⟩
  · rw [← op_mul, Matrix.single_mul_single_same, mul_one]
  · rw [← op_mul, Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one,
      Ne, op_inj]
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [Matrix.single] at h11

end OppositeRingAgreement
