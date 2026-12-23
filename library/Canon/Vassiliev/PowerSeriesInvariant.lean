/-
Power series Vassiliev invariants of knots.
-/
import Canon.Vassiliev.KnotInvariants

/-!
# Power series Vassiliev invariants

The modules `V_n` of the Vassiliev invariants of knots of degree at most `n` are the pieces of a
graded module: the direct sum of the `V_n`, whose elements, the polynomial Vassiliev invariants,
are the finite sums of invariants of given degrees. A power series Vassiliev invariant is an
element of the graded completion of this direct sum: a formal sum, possibly infinite, with one
summand in every degree.

## Main definitions

* `Vassiliev.powerSeriesInvariants F`: the module of the power series Vassiliev invariants of
  knots with values in the commutative ring `F`.
-/

open scoped Manifold

namespace Vassiliev

/-- The module of the power series Vassiliev invariants of knots with values in the commutative
ring `F`. A power series invariant is a sequence `f` of functions of knots in `ℝ³` whose member
`f n` lies, for every natural number `n`, in the module `V_n` of the Vassiliev invariants of knots
of degree at most `n`. It stands for the formal infinite sum of its members, in which `f n` is the
summand of degree `n`; infinitely many members may be nonzero. Sums and scalar multiples are taken
member by member, so that the power series invariants form a submodule of the module of all
sequences of functions of knots.

See more: cdm-vassiliev-book p.77
See more: cdm-vassiliev-book p.78
See more: cdm-vassiliev-book p.78
Convention: a formal infinite sum with exactly one summand in each degree is given by the sequence `f` of its summands, `f n` in `V_n` being the one of degree `n`; the sequences with finitely many nonzero members make up the direct sum of the `V_n`, and all of them its graded completion. -/
def powerSeriesInvariants (F : Type*) [CommRing F] :
    Submodule F
      (ℕ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → F) where
  carrier := {f | ∀ n, f n ∈ knotInvariantsOfDegreeLE F n}
  add_mem' hf hg n := add_mem (hf n) (hg n)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hf n := Submodule.smul_mem _ c (hf n)

end Vassiliev
