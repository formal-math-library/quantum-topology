/-
The perverse filtration and the hard Lefschetz property of the perverse cohomology groups.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The hard Lefschetz property of the perverse cohomology groups

Let `f : X → Y` be a map of projective varieties, with `X` smooth of dimension `n`. The perverse
filtration of the groups `H^r(X)` is given by the kernels and images of the cup products with the
powers of `L`, the pullback of an ample class on `Y`. Its graded pieces are the perverse cohomology
groups: the cohomology groups of `Y` with values in the perverse cohomology sheaves of `f`. The hard
Lefschetz theorems for these groups say that the powers of an ample class `η` on `X`, and those of
`L`, are isomorphisms between them.

This file defines the filtration and the groups, and states the property for two classes of degree
two of any graded algebra.

## Main definitions

* `Published.HodgeTheory.perverseFiltration`: the perverse filtration.
* `Published.HodgeTheory.PerverseCohomology`: the perverse cohomology groups.
* `Published.HodgeTheory.HasPerverseHardLefschetz`: the hard Lefschetz property of these groups.
-/

namespace Published.HodgeTheory

section Module

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The **perverse filtration** `P^p H^r` of the groups `H^r` of a graded module with an operator
`N` of degree two:

`P^p H^r = ∑ ker N^{a+1} ∩ im N^{-b}`, the sum over the integers `a` and `b` with
`a + b = n - (p + r)`.

A power with a negative exponent is the identity, and the kernels and images are taken in `H^r`. For
a map from a smooth projective variety `X` of dimension `n` to a projective variety, `H^r` is the
cohomology of `X`, and `N` is the cup product with the pullback of an ample class.

See more: decataldo-migliorini-decomposition p.45
Convention: for any submodules `H r` and any operator `N`; the source has the cohomology groups of `X` and the cup product. -/
def perverseFiltration (H : ℤ → Submodule R V) (n : ℤ) (N : Module.End R V) (p r : ℤ) :
    Submodule R V :=
  ⨆ (a : ℤ) (b : ℤ) (_ : a + b = n - (p + r)),
    H r ⊓ LinearMap.ker (N ^ (a + 1).toNat) ⊓ LinearMap.range (N ^ (-b).toNat)

end Module

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A] (H : ℤ → Submodule R A)
  (n : ℤ)

/-- The **perverse cohomology group** `H^a_b = P^{-b} H^a / P^{-b+1} H^a` of a graded algebra with
the groups `H^a` and a class `L` of degree two, where `P` is the perverse filtration of the product
with `L`.

For a map `f` from a smooth projective variety `X` of dimension `n` to a projective variety `Y`, it
is a cohomology group of `Y` with values in the perverse cohomology sheaf of `f` of index `b`.

See more: decataldo-migliorini-decomposition p.44
Convention: for any submodules `H a` of an algebra; the source has the cohomology ring of `X` and the pullback `L` of an ample class of `Y`. -/
abbrev PerverseCohomology (L : H 2) (a b : ℤ) : Type v :=
  perverseFiltration H n (Algebra.lmul R A L) (-b) a ⧸
    (perverseFiltration H n (Algebra.lmul R A L) (-b + 1) a).submoduleOf
      (perverseFiltration H n (Algebra.lmul R A L) (-b) a)

/-- The product with `x` induces an isomorphism from the perverse cohomology group `H^a_b` to
`H^c_d`. -/
def IsPerverseIso (L : H 2) (x : A) (a b c d : ℤ) : Prop :=
  ∃ φ : PerverseCohomology H n L a b ≃ₗ[R] PerverseCohomology H n L c d, ∀ u, ∃ v,
    φ (Submodule.Quotient.mk u) = Submodule.Quotient.mk v ∧ (v : A) = x * u

/-- The **hard Lefschetz property of the perverse cohomology groups** `H^a_b` of a graded algebra
with two classes `η` and `L` of degree two: the powers of both classes are isomorphisms between
opposite groups. For `η` these are the groups of the indices `-i` and `i`, for `L` the cohomology
groups in the degrees `-l` and `l` with values in one perverse cohomology sheaf.

See more: decataldo-migliorini-decomposition p.45
See more: decataldo-migliorini-decomposition p.44
Convention: for any submodules `H a` of an algebra and any classes in `H 2`; the source has the cohomology ring of `X`, an ample class `η` of `X` and the pullback `L` of one of `Y`. The cohomology of `Y` in degree `l` with values in the perverse cohomology sheaf of index `i` is `H^{n+i+l}_i`. -/
structure HasPerverseHardLefschetz (η L : H 2) : Prop where
  /-- The product with `η ^ i` is an isomorphism from `H^a_{-i}` to `H^{a+2i}_i`. -/
  eta (i : ℕ) (a : ℤ) : IsPerverseIso H n L ((η : A) ^ i) a (-i) (a + 2 * i) i
  /-- The product with `L ^ l` is an isomorphism from `H^{n+i-l}_i` to `H^{n+i+l}_i`. -/
  lef (l : ℕ) (i : ℤ) : IsPerverseIso H n L ((L : A) ^ l) (n + i - l) i (n + i + l) i

end Published.HodgeTheory
