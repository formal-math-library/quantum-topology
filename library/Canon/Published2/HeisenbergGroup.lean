/-
The Heisenberg group of a bilinear form.
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Abel

/-!
# The Heisenberg group of a bilinear form

## Main definition

* `Published2.HeisenbergGroup B`: the group of the pairs `(v, s)` of a vector and a scalar with the
  law `(v, s) (w, t) = (v + w, s + t + B v w)`, a central extension of the group of vectors by the
  group of scalars.
-/

namespace Published2

universe u v

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- The **Heisenberg group** of the bilinear form `B` on the module `V` over `R`, for instance of a
pairing on a lattice (`R = ℤ`) or of its reduction modulo `n`.  Its elements are the pairs `(v, s)`
with `v` in `V` and `s` in `R`, and its law is `(v, s) (w, t) = (v + w, s + t + B v w)`.  The pairs
`(0, s)` are central, and the quotient by them is the additive group `V`.  The group is bundled, so
that the definition carries its law.

See more: standard textbooks
See more: fock-goncharov-cluster-ensembles p.32
Convention: stated for every bilinear form on a module over a commutative ring; the source takes a skew-symmetric pairing on a lattice. -/
def HeisenbergGroup (B : LinearMap.BilinForm R V) : GrpCat.{max u v} :=
  @GrpCat.of (V × R)
    { mul := fun p q => (p.1 + q.1, p.2 + q.2 + B p.1 q.1)
      one := (0, 0)
      inv := fun p => (-p.1, -p.2 + B p.1 p.1)
      mul_assoc := fun p q r => by
        refine Prod.ext (add_assoc _ _ _) ?_
        change p.2 + q.2 + B p.1 q.1 + r.2 + B (p.1 + q.1) r.1 =
          p.2 + (q.2 + r.2 + B q.1 r.1) + B p.1 (q.1 + r.1)
        rw [map_add, LinearMap.add_apply, map_add]
        abel
      one_mul := fun p => by
        refine Prod.ext (zero_add _) ?_
        change 0 + p.2 + B 0 p.1 = p.2
        rw [map_zero, LinearMap.zero_apply, add_zero, zero_add]
      mul_one := fun p => by
        refine Prod.ext (add_zero _) ?_
        change p.2 + 0 + B p.1 0 = p.2
        rw [map_zero, add_zero, add_zero]
      inv_mul_cancel := fun p => by
        refine Prod.ext (neg_add_cancel _) ?_
        change -p.2 + B p.1 p.1 + p.2 + B (-p.1) p.1 = 0
        rw [map_neg, LinearMap.neg_apply]
        abel }

end Published2
