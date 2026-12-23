import Canon.GridConcordance.FilteredComplex
import Canon.KnotFloer.MappingCone

/-!
# The column of a knot complex

The full complex `CFK^∞` of a knot is filtered by the pairs `(i, j)` of integers.  Its part with
`i = 0`, filtered by `j`, is the hat complex of the ambient manifold with the filtration of the
knot.

## Main definitions

* `Published2.KnotComplex.column C`: the column `C{i = 0}` of the knot complex `C`, as a filtered
  complex.
-/

noncomputable section

namespace Published2.KnotComplex

open KnotFloer

/-- The levels of the column form a convex set. -/
private theorem ordConnected_column : {p : ℤ × ℤ | p.1 = 0}.OrdConnected :=
  ⟨fun _ hp _ hq _ hr => le_antisymm (hr.2.1.trans_eq hq) (hp.symm.trans_le hr.1.1)⟩

/-- The *column* `C{i = 0}` of the knot complex `C`, a filtered complex: the part of the full
complex `CFK^∞` at the levels `(i, j)` with `i = 0`.  It is spanned by the basis elements `[x, 0]`,
one for each generator `x` of `C`; its differential is that of the full complex without the terms
with `i < 0`; it is graded by the Maslov grading and filtered by `j`, which at `[x, 0]` is the
Alexander grading of `x`.

See more: ozsvath-szabo-knot-invariants p.14 ; ozsvath-szabo-knot-floer-four-ball-genus p.13
Convention: the coefficients are the field with two elements, and the part with `i = 0` is a subcomplex of the quotient of `CFK^∞` by the part with `i < 0`. -/
def column {G : Type} (C : KnotFloer.KnotComplex G) : GridConcordance.FilteredComplex where
  Generator := (region C {p | p.1 = 0} ordConnected_column).basis
  finite_generator := by
    have := C.finite_generator
    exact .of_injective (fun p => p.1.1) fun p q h =>
      Subtype.ext (Prod.ext h (Eq.trans p.2 (Eq.symm q.2)))
  maslov := (region C {p | p.1 = 0} ordConnected_column).grading
  level p := p.1.2 + C.alexander p.1.1
  d := (region C {p | p.1 = 0} ordConnected_column).differential
  d_comp_d := (region C {p | p.1 = 0} ordConnected_column).differential_sq
  maslov_of_mem_support := (region C {p | p.1 = 0} ordConnected_column).differential_homogeneous
  level_le_of_mem_support p q hq := by
    rw [Finsupp.mem_support_iff, projection_apply_single] at hq
    exact (C.mem_support_infinityDifferential (Finsupp.mem_support_iff.2 hq)).1.2

end Published2.KnotComplex
