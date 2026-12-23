import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The Verlinde ring of `sl₂` at level `k`

The Verlinde ring `Ver_k(sl₂)` has `k + 1` basis elements `V_0 = 1, V_1, …, V_k`, each of them
its own dual, and they multiply by the Clebsch–Gordan rule of `sl₂` cut off at the level `k`.

Nothing is bundled here.  As for the `ℤ₊`-rings of `Canon.RingTheory.ZPlusRing`, the ring is a
type `A` with Mathlib's `Ring A`, the distinguished basis is a term `V : Module.Basis _ ℤ A`, the
duality is a map of the index set, and the notion is a proposition about them.

## Main definitions

* `IsSl2VerlindeRing k V dual`: the ring with basis `V` and duality `dual` is the Verlinde ring
  of `sl₂` at level `k`.
-/

open Module

/-- A ring `A` with a basis `V 0, …, V k` over `ℤ` and a duality `dual` of the index set is the
**Verlinde ring** `Ver_k(sl₂)` of `sl₂` at level `k` when

* the identity of `A` is the basis element `V 0`;
* the duality fixes every basis element, `dual i = i`;
* basis elements multiply by the truncated Clebsch–Gordan rule
  `V i * V j = ∑ l, V (i + j - 2 l)`, where `l` runs from `i + j - k`, or from `0` if that is
  negative, to `min i j`.

Since `V` is a basis, the rule gives all products in `A`: the multiplication is the additive
extension of the rule in each variable.  The structure constants are `0` or `1`, so `A` with
the basis `V` is a unital `ℤ₊`-ring.  In the rule `i + j - k` is a difference of natural numbers,
which is `0` when `i + j ≤ k`; every index `i + j - 2 l` that occurs is at most `k`, so the
alternative `0` in the sum is never used.

See more: egno-tensor-categories p.96
See more: egno-tensor-categories p.96
Convention: the ring is not constructed; the notion is the property of a ring with a `ℤ`-basis indexed by `Fin (k + 1)` and a map of the index set to be the Verlinde ring with its basis and its duality, which determines them up to a unique isomorphism. -/
def IsSl2VerlindeRing (k : ℕ) {A : Type*} [Ring A] (V : Basis (Fin (k + 1)) ℤ A)
    (dual : Fin (k + 1) → Fin (k + 1)) : Prop :=
  V 0 = 1 ∧ (∀ i, dual i = i) ∧
    ∀ i j : Fin (k + 1), V i * V j =
      ∑ l ∈ Finset.Icc ((i : ℕ) + j - k) (min (i : ℕ) j),
        if h : (i : ℕ) + j - 2 * l < k + 1 then V ⟨i + j - 2 * l, h⟩ else 0
