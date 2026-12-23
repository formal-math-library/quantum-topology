/-
Linear locally nilpotent derivations of a polynomial ring in Jordan form.
-/
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Weitzenböck derivations

## Main definitions

* `Published3.weitzenbockDerivation k n`: the derivation of a polynomial ring that moves every
  variable to the next one of its block.
-/

noncomputable section

namespace Published3

open MvPolynomial

/-- The **Weitzenböck derivation** with Jordan blocks of the sizes `n i`: the derivation over `k` of
the polynomial ring in the variables `x(i, a)`, where `a < n i`, that sends `x(i, a)` to
`x(i, a + 1)`, and to zero when `x(i, a)` is the last variable of its block.

See more: standard notion (linear locally nilpotent derivations, or Weitzenböck derivations; Dangovski, Drensky
and Fındık, Weitzenböck derivations of free metabelian associative algebras, arXiv:1308.6596, §1)
Convention: the derivation is given in Jordan form over any commutative semiring `k`, where the literature has a field of characteristic zero and also the conjugates by linear changes of variables; the index rises, where some authors let it fall. -/
def weitzenbockDerivation (k : Type*) [CommSemiring k] {ι : Type*} (n : ι → ℕ) :
    Derivation k (MvPolynomial (Σ i, Fin (n i)) k) (MvPolynomial (Σ i, Fin (n i)) k) :=
  mkDerivation k fun x => if h : (x.2 : ℕ) + 1 < n x.1 then X ⟨x.1, ⟨x.2 + 1, h⟩⟩ else 0

end Published3
