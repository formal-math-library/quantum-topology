/-
Symmetric quandles and the symmetric double of a quandle.
-/
import Mathlib.Algebra.Quandle
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Int.Order.Units

/-!
# Symmetric quandles

A symmetric quandle is a quandle with a good involution, an involution that turns the action of an
element into the inverse action.  In a group with conjugation as operation the inverse is a good
involution.  Symmetric quandles colour unoriented links, the involution answering to the reversal
of a strand.

Every quandle `X` has a symmetric double, made of two copies of `X` that the good involution
exchanges.

As in Mathlib an element `y` acts on `x` from the left, `y ◃ x`; the sources write `x * y`.

## Main definitions

* `Published2.SymmetricQuandle.GoodInvolution X`: the good involutions of the quandle `X`.
* `Published2.SymmetricQuandle.Double.instQuandle`: the symmetric double of a quandle.
* `Published2.SymmetricQuandle.flip X`: the good involution of the double.
-/

open Quandles

namespace Published2.SymmetricQuandle

/-- A *good involution* of a quandle `X`: a map `ρ : X → X` that is its own inverse, with
`ρ (x * y) = ρ x * y` and with `x * ρ y` the element `z` for which `z * y = x`.  A quandle with a
good involution is a *symmetric quandle*.

Original citation: Kamada, Quandles with good involutions, their homologies and knot invariants.
See more: standard notion (Kamada and Oshiro, Homology groups of symmetric quandles and cocycle invariants of
links and surface-links, arXiv:0902.4277, Definition 2.1 (after Kamada, 2007); Carter, A survey of
quandle ideas, arXiv:1002.4429)
Convention: `x * y` is written `y ◃ x`. -/
structure GoodInvolution (X : Type*) [Quandle X] where
  /-- The involution. -/
  toFun : X → X
  /-- It is its own inverse. -/
  involutive : Function.Involutive toFun
  /-- It commutes with the action of every element. -/
  map_act : ∀ x y, toFun (y ◃ x) = y ◃ toFun x
  /-- The image of an element acts as the inverse of the element. -/
  act_map : ∀ x y, toFun y ◃ x = y ◃⁻¹ x

instance (X : Type*) [Quandle X] : CoeFun (GoodInvolution X) fun _ => X → X :=
  ⟨GoodInvolution.toFun⟩

/-- The elements of the *symmetric double* of a quandle `X`: two copies of `X`, written as the pairs
`(x, ε)` with `x` in `X` and `ε = ±1`.

See more: standard notion (Kamada and Oshiro, Homology groups of symmetric quandles and cocycle invariants of links and surface-links) -/
@[ext]
structure Double (X : Type*) where
  /-- The element of `X`. -/
  elt : X
  /-- The sign `ε`, which tells the two copies apart. -/
  sign : ℤˣ

variable {X : Type*} [Quandle X]

private theorem act_invAct (a b c : X) : a ◃ b ◃⁻¹ c = (a ◃ b) ◃⁻¹ a ◃ c := by
  rw [← Rack.left_cancel (a ◃ b), Rack.act_invAct_eq, ← Rack.self_distrib, Rack.act_invAct_eq]

private theorem invAct_act (a b c : X) : a ◃⁻¹ b ◃ c = (a ◃⁻¹ b) ◃ a ◃⁻¹ c := by
  rw [← Rack.left_cancel a, Rack.act_invAct_eq, Rack.self_distrib, Rack.act_invAct_eq,
    Rack.act_invAct_eq]

private theorem neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by decide

/-- The *symmetric double* of a quandle `X`: the quandle of the pairs `(x, ε)` with `x` in `X` and
`ε = ±1`, in which `(x, ε) * (y, 1) = (x * y, ε)` and `(x, ε) * (y, -1) = (z, ε)` for the element
`z` with `z * y = x`.

See more: standard notion (Kamada and Oshiro, Homology groups of symmetric quandles and cocycle invariants of links and surface-links)
Convention: `x * y` is written `y ◃ x`. -/
instance Double.instQuandle : Quandle (Double X) where
  act p q := ⟨if p.sign = 1 then p.elt ◃ q.elt else p.elt ◃⁻¹ q.elt, q.sign⟩
  self_distrib {p q r} := by
    refine Double.ext ?_ rfl
    rcases Int.units_eq_one_or p.sign with hp | hp <;>
      rcases Int.units_eq_one_or q.sign with hq | hq <;>
      simp only [hp, hq, if_true, if_neg neg_one_ne_one]
    exacts [Rack.self_distrib, act_invAct .., invAct_act .., Rack.self_distrib_inv]
  invAct p q := ⟨if p.sign = 1 then p.elt ◃⁻¹ q.elt else p.elt ◃ q.elt, q.sign⟩
  left_inv p q := Double.ext (by by_cases h : p.sign = 1 <;> simp [h]) rfl
  right_inv p q := Double.ext (by by_cases h : p.sign = 1 <;> simp [h]) rfl
  fix {p} := Double.ext (by by_cases h : p.sign = 1 <;> simp [h]) rfl

/-- The *good involution of the symmetric double*: it exchanges the two copies of `X`, that is, it
changes the sign and keeps the element of `X`.

See more: standard notion (Kamada and Oshiro, Homology groups of symmetric quandles and cocycle invariants of links and surface-links) -/
def flip (X : Type*) [Quandle X] : GoodInvolution (Double X) where
  toFun p := ⟨p.elt, -p.sign⟩
  involutive p := Double.ext rfl (neg_neg p.sign)
  map_act _ _ := rfl
  act_map p q := Double.ext (by
    change ite (-q.sign = 1) _ _ = ite (q.sign = 1) _ _
    rcases Int.units_eq_one_or q.sign with hq | hq <;> simp [hq, neg_one_ne_one]) rfl

end Published2.SymmetricQuandle
