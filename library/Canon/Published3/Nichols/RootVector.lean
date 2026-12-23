/-
Root vectors of diagonal braidings of finite Cartan type.
-/
import Canon.Published3.Nichols.Multidegree
import Canon.QuantumGroup.RootVector
import Canon.RootSystem.ReducedWord
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# Root vectors of diagonal braidings of Cartan type

Let `x i` be generators of an algebra with a braiding of diagonal type and of finite Cartan type,
such as a Nichols algebra or a lifting of it. A twist by a matrix of scalars compares the braiding
with the one of the positive part of a quantized enveloping algebra. Both have the same iterated
braided commutators up to scalars, and so Lusztig's root vectors have counterparts in the given
algebra.

## Main definitions

* `Published3.Nichols.twist σ e`: the comparison map, a twisted evaluation of the free algebra.
* `Published3.Nichols.IsRootVector q C ζ w r x y`: `y` is a root vector for the position `r` of the
  word `w`.
* `Published3.Nichols.IsRootPower q C ζ w r x z`: `z` is the power of such a root vector that
  commutes with all root vectors up to scalars.
-/

namespace Published3.Nichols

open QuantumGroup

variable {k I : Type*} [Field k]

/-- The product of the scalars `σ i_a i_b` over all `a < b`, for a word `i₁ … iₙ`. -/
def wordTwist (σ : I → I → kˣ) : List I → kˣ
  | [] => 1
  | i :: w => (w.map (σ i)).prod * wordTwist σ w

/-- The evaluation of the free algebra on generators `x i` at elements `e i` of an algebra,
**twisted** by a matrix `σ` of scalars: the linear map `φ` that sends the word `x i₁ ⋯ x iₙ` to
`e i₁ ⋯ e iₙ` times the product of the `σ i_a i_b` with `a < b`. So `φ (x i) = e i`, and `φ (a b)`
is `φ (a) φ (b)` times the value at `μ`, `ν` of the bicharacter given by `σ`, for `a` and `b`
homogeneous of degrees `μ`, `ν`.

See more: mpsw-cohomology-finite-dimensional p.9 -/
noncomputable def twist {B : Type*} [Ring B] [Algebra k B] (σ : I → I → kˣ) (e : I → B) :
    FreeAlgebra k I →ₗ[k] B :=
  (FreeAlgebra.basisFreeMonoid k I).constr k fun w =>
    (wordTwist σ w.toList : k) • (w.toList.map e).prod

variable [DecidableEq I] {A : Type*} [Ring A] [Algebra k A]

/-- The element `y` of an algebra with generators `x i` is a **root vector** `x_β` for the braiding
matrix `q`, where `β = s_{i₁} ⋯ s_{i_{r-1}} (α_{i_r})` is the root at the position `r` of the word
`w = i₁ … iₙ` in the simple reflections of a Cartan datum `C` with Cartan matrix `a` and
symmetrizers `d`.

This means that `y` is the value at the `x i` of a noncommutative polynomial `p`, homogeneous of
degree `β`, and that a twist by scalars `σ i j` which turns the braiding `q i j` into
`ζ ^ (d i * a i j)` sends `p` to a multiple `c E_β`, `c ≠ 0`, of Lusztig's root vector
`E_β = T_{i₁} ⋯ T_{i_{r-1}} (E_{i_r})` of the quantized enveloping algebra at `ζ`. The twist
preserves braided commutators up to scalars, so that `x_β` and `E_β` are the same iterated
commutator of generators.

Only the letters in the support of `β` matter, and so the parameter `ζ` may change from one
connected component of the Dynkin diagram to the next.

See more: mpsw-cohomology-finite-dimensional p.7
Convention: root vectors are given up to nonzero scalars, as the source's isomorphism preserves commutators only up to scalars; any word is allowed, the source takes a reduced word of the longest element of the Weyl group; positions are counted from `0`. -/
def IsRootVector (q : I → I → kˣ) (C : CartanDatum I) (ζ : kˣ) (w : List I) (r : Fin w.length)
    (x : I → A) (y : A) : Prop :=
  ∃ p ∈ multidegreePart k (FreeAlgebra.ι k) (C.wordRoot w r), FreeAlgebra.lift k x p = y ∧
    ∃ (σ : I → I → kˣ) (c : kˣ),
      (∀ i ∈ (C.wordRoot w r).support, ∀ j ∈ (C.wordRoot w r).support,
        ζ ^ C.pairing i j * σ i j = q i j * σ j i) ∧
      twist σ (Uq.E k ζ (RootDatum.rootLattice C)) p = c • Uq.posRootVector k ζ C w r

/-- The element `z` of an algebra with generators `x i` is the **power** `x_β ^ N_β` **of a root
vector** `x_β` at the position `r` of the word `w`, where `N_β` is the order of `q i i` for the
letter `i` at that position. In the Nichols algebra it is zero, and in its liftings it is a
combination of group elements.

See more: mpsw-cohomology-finite-dimensional p.7
Convention: the source's `N_β` is the common order of the `q j j` for `j` in the connected component of `β`, which contains the letter `i`. The orders are finite there; for `q i i` of infinite order the power is `1`. -/
def IsRootPower (q : I → I → kˣ) (C : CartanDatum I) (ζ : kˣ) (w : List I) (r : Fin w.length)
    (x : I → A) (z : A) : Prop :=
  ∃ y, IsRootVector q C ζ w r x y ∧ y ^ orderOf (q (w.get r) (w.get r)) = z

end Published3.Nichols
