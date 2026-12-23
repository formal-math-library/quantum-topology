/-
The central character of a weight of `SL_N`.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic

/-!
# The central character of a weight of `SL_N`

The centre of `SL_N` is the cyclic group of the scalar matrices `ζ` with `ζ ^ N = 1`.  It acts by
scalars on every irreducible representation, through a character that depends only on the highest
weight modulo the root lattice.

## Main definition

* `Published3.slCentralCharacter N`: this character as an element of `ℤ/N`.
-/

namespace Published3

/-- The **central character** of a weight `x` of `SL_N`, its congruence class or `N`-ality: the
class `c` of `∑ i, (i + 1) x_i` in `ℤ/N`.  A scalar matrix `ζ` of `SL_N` acts on the vectors of
weight `x` by `ζ ^ c`, where only the class of the exponent matters since `ζ ^ N = 1`.

Original citation: Bourbaki, Lie Groups and Lie Algebras.
See more: standard notion (Gannon, The Classification of SU(m)_k Automorphism Invariants, arXiv:hep-th/9408119,
(3a), (3b))
Convention: a weight is given by its coordinates `x i` in the fundamental weights; the one of index `i`, counted from `0`, is the highest weight of the exterior power of degree `i + 1` of the defining representation. -/
def slCentralCharacter (N : ℕ) : (Fin (N - 1) → ℤ) →+ ZMod N :=
  AddMonoidHom.mk' (fun x => ((∑ i : Fin (N - 1), ((i : ℤ) + 1) * x i : ℤ) : ZMod N)) fun x y => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Int.cast_add]

end Published3
