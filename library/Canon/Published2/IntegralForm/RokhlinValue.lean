/-
The Rokhlin value of an even unimodular integral form.
-/
import Canon.LinearAlgebra.BilinearForm.LatticeSignature
import Mathlib.Data.ZMod.Basic

/-!
# The Rokhlin value of an even unimodular form

The signature of an even unimodular symmetric form over `ℤ` is divisible by eight.  The Rokhlin
invariant of an integral homology sphere is one eighth of the signature, modulo two, of the
intersection form of a smooth simply connected 4-manifold with even form that it bounds.  This file
has the algebraic part of that definition, the passage from the form to the class modulo two.

## Main definitions

* `Published2.IntegralForm.IsRokhlinValue B μ`: the class `μ` modulo two is one eighth of the
  signature of the even unimodular form `B`.
-/

namespace Published2.IntegralForm

/-- The class `μ` modulo two is the **Rokhlin value** of the integral form `B` on a free abelian
group of finite rank: the form is symmetric, even (`B(x, x)` is even for every `x`) and unimodular
(`x ↦ B(x, ·)` is a bijection onto the dual group), and `μ` is the class of one eighth of its
signature.

See more: beke-hayden-tour-dimension-four p.15
See more: beke-hayden-tour-dimension-four p.11
Convention: a relation on forms, the source's formula `σ/8 mod 2` for the intersection form of a 4-manifold bounded by a homology sphere; a form that is not even and unimodular has no value. -/
def IsRokhlinValue {V : Type*} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
    (B : LinearMap.BilinForm ℤ V) (μ : ZMod 2) : Prop :=
  B.IsSymm ∧ (∀ x, Even (B x x)) ∧ Function.Bijective B ∧
    ∃ k : ℤ, B.latticeSignature = 8 * k ∧ (k : ZMod 2) = μ

end Published2.IntegralForm
