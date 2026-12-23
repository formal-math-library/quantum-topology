import Canon.Lemmas.Hecke.Seminormal.Shift
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Parabolic subalgebras of the Hecke algebra of type A

Elements of Hecke algebras on few strands can be placed on a bundle of neighbouring strands of the
Hecke algebra on `N` strands, and elements on two neighbouring bundles commute.

## Main definitions

* `Published2.HeckeA.shift a b h`: the algebra map that places an element on the strands after the
  first `o` ones.
* `Published2.HeckeA.parabolic a b h`: the algebra map `H_m ⊗ H_n → H_N` that places two elements on
  the first `m` strands and on the next `n` strands.
-/

open TensorProduct

namespace Published2.HeckeA

variable {R : Type*} [CommRing R] (a b : R)

/-- The Hecke algebra on `n` strands, placed on the strands `o + 1, …, o + n` of the Hecke algebra
on `N ≥ o + n` strands: the algebra map that sends the generator `T i` to `T (o + i)`.

See more: crampe-d-andecy-fused-braids-centralisers p.24
Convention: generators are numbered from 0; the source places the last factor of a parabolic subalgebra on the last strands, here there may be further strands. -/
def shift {o n N : ℕ} (h : o + n ≤ N) : HeckeAlgebraB R a b n →ₐ[R] HeckeAlgebraB R a b N :=
  (HeckeAlgebraB.incl a b h).comp (HeckeAlgebraB.shift a b o)

/-- **The parabolic embedding** `H_m ⊗ H_n → H_N` of Hecke algebras of type A, for `m + n ≤ N`: the
algebra map that sends `x ⊗ y` to the product of `x` on the first `m` strands and `y` on the next
`n` strands.  For `N = m + n` its image is the parabolic subalgebra of this decomposition.

See more: crampe-d-andecy-fused-braids-centralisers p.42
Convention: there may be further strands, which are left alone. -/
noncomputable def parabolic {m n N : ℕ} (h : m + n ≤ N) :
    HeckeAlgebraB R a b m ⊗[R] HeckeAlgebraB R a b n →ₐ[R] HeckeAlgebraB R a b N :=
  (HeckeAlgebraB.incl a b h).comp <|
    Algebra.TensorProduct.lift (HeckeAlgebraB.incl a b (Nat.le_add_right m n))
      (HeckeAlgebraB.shift a b m) (HeckeAlgebraB.commute_incl_shift a b)

end Published2.HeckeA
