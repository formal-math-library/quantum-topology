import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Data.Complex.Basic

/-!
# The normaliser of a star subalgebra

The unitaries of a von Neumann algebra `M` that map a subalgebra `N` onto itself by conjugation are
a group, the normaliser of `N` in `M`.  It tells regular from singular maximal abelian subalgebras,
and for a subfactor it gives the automorphisms of `N` that unitaries of `M` implement.

## Main definition

* `Published2.unitaryNormalizer N M`: the normaliser of `N` in `M`.
-/

namespace Published2

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- The **normaliser** of a unital `*`-subalgebra `N` in a unital `*`-subalgebra `M` of the same
complex `*`-algebra: the group of the unitary elements `u` of `M` with `u N u* = N`.

Original citation: Dixmier, Sous-anneaux abéliens maximaux dans les facteurs de type fini.
See more: standard notion (Fang, Smith, White and Wiggins, Groupoid normalizers of tensor products,
arXiv:0810.0252, §1 (after Dixmier, 1954); Anantharaman and Popa, An introduction to II1 factors,
12.1.1)
Convention: it is a subgroup of the unitaries of the ambient algebra, and `N` need not lie in `M`. -/
def unitaryNormalizer (N M : StarSubalgebra ℂ B) : Subgroup (unitary B) where
  carrier := {u | (u : B) ∈ M ∧ ∀ x, Unitary.conjStarAlgAut ℂ B u x ∈ N ↔ x ∈ N}
  mul_mem' hu hv := ⟨mul_mem hu.1 hv.1, fun x => by
    rw [map_mul, StarAlgEquiv.mul_apply, hu.2, hv.2]⟩
  one_mem' := ⟨one_mem M, fun x => by rw [map_one, StarAlgEquiv.one_apply]⟩
  inv_mem' {u} hu := ⟨star_mem hu.1, fun x => by
    rw [← hu.2, ← StarAlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, StarAlgEquiv.one_apply]⟩

end Published2
