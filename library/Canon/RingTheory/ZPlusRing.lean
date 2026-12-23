import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Group.Indicator

/-!
# `ℤ₊`-rings, based rings and fusion rings

A `ℤ₊`-ring is a ring `A`, free as a `ℤ`-module, with a chosen basis whose structure
constants are non-negative.  Nothing is bundled here: the ring is a type `A` with Mathlib's
`Ring A`, the chosen basis is a term `b : Module.Basis ι ℤ A`, and every notion of this file is a
proposition about `b`.

## Main definitions

* `IsZPlusBasis b`: the products `b i * b j` have non-negative coordinates.
* `IsZPlusRing b`: moreover `1` has non-negative coordinates.
* `IsUnitalZPlusRing b`: a `ℤ₊`-basis one of whose members is `1`.
* `ZPlusRingB.unitIndices b`, `ZPlusRingB.tau b`: the indices occurring in `1`, and the additive
  map to `ℤ` that sends a basis element to `1` or `0` according to whether its index occurs in `1`.
* `IsBasedRing b`: a `ℤ₊`-ring with an involution of the index set that induces an
  anti-involution of the ring and is dual to the basis under `tau`.
* `IsMultifusionRing b`, `IsFusionRing b`: based rings of finite rank; unital ones.
* `IsBasedRingIso S S' e`: the ring isomorphism `e` carries the distinguished basis `S` onto
  the distinguished basis `S'`.
-/

open Module

variable {ι A : Type*} [Ring A]

/-- A basis `b` of a ring over `ℤ` is a **`ℤ₊`-basis** when each product of two basis
elements is a combination of basis elements with non-negative coefficients: in
`b i * b j = ∑ k, c i j k • b k` every structure constant `c i j k = b.repr (b i * b j) k`
is `≥ 0`.

See more: egno-tensor-categories p.66 -/
def IsZPlusBasis (b : Basis ι ℤ A) : Prop :=
  ∀ i j k, 0 ≤ b.repr (b i * b j) k

/-- A **`ℤ₊`-ring**: a ring together with a `ℤ₊`-basis `b` such that the identity is a
combination of basis elements with non-negative coefficients.  The identity is not required
to be a basis element.

See more: egno-tensor-categories p.66 -/
def IsZPlusRing (b : Basis ι ℤ A) : Prop :=
  IsZPlusBasis b ∧ ∀ i, 0 ≤ b.repr 1 i

/-- A **unital `ℤ₊`-ring**: a ring together with a `ℤ₊`-basis one of whose elements is the
identity.

See more: egno-tensor-categories p.66 -/
def IsUnitalZPlusRing (b : Basis ι ℤ A) : Prop :=
  IsZPlusBasis b ∧ ∃ i, b i = 1

namespace ZPlusRingB

/-- The set `I₀` of indices of the basis elements that occur in the identity, that is whose
coefficient in `1` is not zero. -/
def unitIndices (b : Basis ι ℤ A) : Set ι :=
  {i | b.repr 1 i ≠ 0}

/-- The additive map `τ : A → ℤ` of formula (3.1): it sends `b i` to `1` when `i` lies in
`unitIndices b` and to `0` otherwise, so `τ x` is the sum of the coordinates of `x` at the
indices occurring in the identity. -/
noncomputable def tau (b : Basis ι ℤ A) : A →+ ℤ :=
  (b.constr ℤ ((unitIndices b).indicator fun _ => (1 : ℤ))).toAddMonoidHom

end ZPlusRingB

/-- A `ℤ₊`-ring with basis `b` is a **based ring** when the index set has an involution
`i ↦ i*` such that

* the additive map `∑ aᵢ • b i ↦ ∑ aᵢ • b (i*)` reverses products (being induced by an
  involution it is then an anti-involution of the ring), and
* `τ (b i * b j)` is `1` when `i = j*` and `0` otherwise, formula (3.2).

Only the existence of the involution is asked: a `ℤ₊`-ring has at most one.

See more: egno-tensor-categories p.66 -/
def IsBasedRing (b : Basis ι ℤ A) : Prop :=
  IsZPlusRing b ∧ ∃ star : ι → ι, Function.Involutive star ∧
    (∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
      b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x) ∧
    (∀ j, ZPlusRingB.tau b (b (star j) * b j) = 1) ∧
    ∀ i j, i ≠ star j → ZPlusRingB.tau b (b i * b j) = 0

/-- A **multifusion ring**: a based ring of finite rank.

See more: egno-tensor-categories p.67 -/
def IsMultifusionRing (b : Basis ι ℤ A) : Prop :=
  IsBasedRing b ∧ Finite ι

/-- A **fusion ring**: a based ring of finite rank whose identity is a basis element.

See more: egno-tensor-categories p.67 -/
def IsFusionRing (b : Basis ι ℤ A) : Prop :=
  IsBasedRing b ∧ (∃ i, b i = 1) ∧ Finite ι

/-- An **isomorphism of based rings**: a ring isomorphism `e : A ≃+* A'` that carries the
distinguished basis of `A` onto the distinguished basis of `A'`.

The two bases enter as the sets `S`, `S'` of their members, so that the notion applies to a
basis given as a family `b` (take `Set.range b`) and to one given as a set of elements, such
as the classes of the simple objects in a Grothendieck ring.  Nothing is asked of `S` and
`S'` themselves.

See more: egno-tensor-categories p.95 -/
def IsBasedRingIso {A A' : Type*} [Ring A] [Ring A'] (S : Set A) (S' : Set A')
    (e : A ≃+* A') : Prop :=
  e '' S = S'
