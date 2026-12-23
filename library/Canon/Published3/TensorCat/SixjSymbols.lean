/-
Systems of 6j-symbols: semisimple tensor categories in coordinates.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# 6j-symbols

A semisimple tensor category with finitely many classes of simple objects is given by numbers: a
finite set of labels, the dimensions of the spaces of splittings of a label `c` into labels `a`
and `b`, and the matrices of the associativity isomorphisms in chosen bases of these spaces, the
6j-symbols. This file defines such systems of numbers. The objects of the tensor category of a
system are in `Canon.Published3.TensorCat.SixjCat`, their products in
`Canon.Published3.TensorCat.SixjProduct` and `Canon.Published3.TensorCat.SixjProductMap`, and the
associativity and unit isomorphisms in `Canon.Published3.TensorCat.SixjAssociator` and
`Canon.Published3.TensorCat.SixjUnitor`.

## Main definitions

* `Published3.SixjSymbols k M`: a system of 6j-symbols over the field `k` with label set `M`.
-/

universe u w

namespace Published3

/-- A system of *6j-symbols* over the field `k` with the finite set `M` of labels, the
coordinates of a semisimple tensor category. It consists of

* for labels `a b c` a finite set `V a b c`, a basis of the space `V_c^{ab}` of splittings of `c`
  into `a` followed by `b`;
* the vacuum label `one`, and for each label `a` the only basis vectors `unitL a` and `unitR a`
  of the splittings of `a` into `a` and the vacuum, and into the vacuum and `a`; a label does not
  split into the vacuum and another label;
* for labels `a b c u` the matrix `F a b c u` of the associativity isomorphism, and its inverse
  `Finv a b c u`. The rows of `F a b c u` are the left trees `(e, ξ, η)`, with `ξ ∈ V a b e` and
  `η ∈ V e c u`, which split `u` into `e c` and then `e` into `a b`. Its columns are the right
  trees `(f, ξ', η')`, with `ξ' ∈ V a f u` and `η' ∈ V b c f`, which split `u` into `a f` and then
  `f` into `b c`. The entry `F a b c u l r` is the coefficient of the right tree `r` in the left
  tree `l`.

The laws are the triangle equation, by which the matrix with the vacuum in the middle is the
identity, and the pentagon equation, by which the two ways from the trees `((x y) z) w` to the
trees `x (y (z w))` have the same matrix.

See more: kitaev-anyons p.68 ; kitaev-anyons p.69 ; egno-tensor-categories p.94
Convention: the spaces of splittings are given by bases and the coefficients lie in any field; the matrices are invertible, not unitary, and no dual labels are required, so these are the coordinates of a tensor category that need not be unitary or rigid. -/
structure SixjSymbols (k : Type u) [Field k] (M : Type w) [Fintype M] [DecidableEq M] where
  /-- The basis of the space of splittings of `c` into `a` and `b`. -/
  V : M → M → M → Type
  [fintypeV : ∀ a b c, Fintype (V a b c)]
  [decEqV : ∀ a b c, DecidableEq (V a b c)]
  /-- The vacuum label. -/
  one : M
  /-- The basis vector of the splittings of `a` into `a` and the vacuum. -/
  unitL : ∀ a, V a one a
  /-- The basis vector of the splittings of `a` into the vacuum and `a`. -/
  unitR : ∀ a, V one a a
  /-- The 6j-symbols: the coefficient of a right tree in a left tree. -/
  F : ∀ a b c u : M, (Σ e, V a b e × V e c u) → (Σ f, V a f u × V b c f) → k
  /-- The inverse matrix: the coefficient of a left tree in a right tree. -/
  Finv : ∀ a b c u : M, (Σ f, V a f u × V b c f) → (Σ e, V a b e × V e c u) → k
  unitL_unique : ∀ a (x : V a one a), x = unitL a
  unitR_unique : ∀ a (x : V one a a), x = unitR a
  vacuum_right : ∀ a b, V a one b → a = b
  vacuum_left : ∀ a b, V one a b → a = b
  F_mul_Finv : ∀ (a b c u : M) (l l' : Σ e, V a b e × V e c u),
    ∑ r, F a b c u l r * Finv a b c u r l' = if l = l' then 1 else 0
  Finv_mul_F : ∀ (a b c u : M) (r r' : Σ f, V a f u × V b c f),
    ∑ l, Finv a b c u r l * F a b c u l r' = if r = r' then 1 else 0
  triangle : ∀ (x w u : M) (ψ ψ' : V x w u),
    F x one w u ⟨x, unitL x, ψ⟩ ⟨w, ψ', unitR w⟩ = if ψ = ψ' then 1 else 0
  pentagon : ∀ (x y z w u p q s t : M) (a : V x y p) (b : V p z q) (c : V q w u)
      (a' : V x s u) (b' : V y t s) (c' : V z w t),
    ∑ g : V p t u, F p z w u ⟨q, b, c⟩ ⟨t, g, c'⟩ * F x y t u ⟨p, a, g⟩ ⟨s, a', b'⟩ =
      ∑ r : M, ∑ h : V x r q, ∑ i : V y z r, ∑ j : V r w s,
        F x y z q ⟨p, a, b⟩ ⟨r, h, i⟩ * F x r w u ⟨q, h, c⟩ ⟨s, a', j⟩ *
          F y z w s ⟨r, i, j⟩ ⟨t, b', c'⟩

namespace SixjSymbols

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M]

instance instFintypeV (D : SixjSymbols k M) (a b c : M) : Fintype (D.V a b c) :=
  D.fintypeV a b c

instance instDecidableEqV (D : SixjSymbols k M) (a b c : M) : DecidableEq (D.V a b c) :=
  D.decEqV a b c

end SixjSymbols

end Published3
