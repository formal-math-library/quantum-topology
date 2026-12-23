/-
The planar algebra on 1-boxes of an algebra with a trace, after V. F. R. Jones, Planar
algebras I, Example 2.2.
-/
import Canon.PlanarAlgebra.Presented

/-!
# The planar algebra on 1-boxes

Let `A` be an algebra over a field `K` with a linear functional `tr`.  The planar algebra on
`1`-boxes of `(A, tr)` is given by generators and relations: the labels are the elements of
`A`, each labelling a box on one string, and the relations say that the label of a box is
linear, that two boxes that follow each other on a string are the box of the product, that the
box of the unit is the plain string, and that a closed string with one box labelled `a` is the
scalar `tr a`.

## Main definitions

* `PlanarAlgebraB.oneBoxLabels`, `PlanarAlgebraB.oneBox`: the labels, and the tangle that
  consists of one box on one string.
* `PlanarAlgebraB.oneBoxRelations`: the four families of relations.
* `PlanarAlgebraB.oneBoxPlanar`: the algebras of the planar algebra on `1`-boxes.
-/

universe u w

namespace PlanarAlgebraB

/-- The labels of the planar algebra on `1`-boxes of `A`: the elements of `A` label the boxes
of size one, and a box of any other size has no label. -/
abbrev oneBoxLabels (A : Type u) : ℕ → Type u
  | 1 => A
  | _ => PEmpty

/-- The tangle on one string that consists of one box labelled `a`. -/
def oneBox (A : Type u) (a : A) : TangleB (oneBoxLabels A) false 1 1 :=
  TangleB.box (L := oneBoxLabels A) (k := 1) a

variable (K : Type w) [Field K] (A : Type u) [Ring A] [Algebra K A]

/-- The relations of the planar algebra on `1`-boxes of `A` with the functional `tr`, for all
`a`, `b` in `A` and all scalars `c`:

* the box labelled `c • a + b` is `c` times the box labelled `a` plus the box labelled `b`;
* the box labelled `b` above the box labelled `a` on the same string is the box labelled
  `b * a`;
* the box labelled `1` is the string without a box;
* the closed string with one box labelled `a` is `tr a` times the picture without it, both
  when the closed string lies in an unshaded region, as a tangle without end points, and when
  it lies in a shaded one, on the right of a straight string. -/
def oneBoxRelations (tr : A →ₗ[K] K) :
    Set (Σ j : ℕ, MonoidAlgebra K (TangleB (oneBoxLabels A) false j j)) :=
  {x | (∃ (c : K) (a b : A), x = ⟨1, MonoidAlgebra.of K _ (oneBox A (c • a + b)) -
        c • MonoidAlgebra.of K _ (oneBox A a) - MonoidAlgebra.of K _ (oneBox A b)⟩) ∨
      (∃ a b : A, x = ⟨1, MonoidAlgebra.of K _ (oneBox A b * oneBox A a) -
        MonoidAlgebra.of K _ (oneBox A (b * a))⟩) ∨
      x = ⟨1, MonoidAlgebra.of K _ (oneBox A 1) - 1⟩ ∨
      (∃ a : A, x = ⟨0, MonoidAlgebra.of K _ (oneBox A a).closeRight - algebraMap K _ (tr a)⟩) ∨
      ∃ a : A, x = ⟨1, MonoidAlgebra.of K _ (oneBox A a).capLeft - algebraMap K _ (tr a)⟩}

/-- The planar algebra on `1`-boxes of an algebra `A` over the field `K` with a linear
functional `tr`, level by level: its `n`-th algebra is the algebra of formal combinations of
`n`-tangles whose boxes all sit on one string each and are labelled by elements of `A`, divided
by the ideal that the following relations generate through all annular tangles.  The label of
a box is linear; a box labelled `b` above a box labelled `a` on the same string is the box
labelled `b * a`; the box labelled `1` is the plain string; and a closed string with one box
labelled `a` is the scalar `tr a`.  In particular a closed string is the scalar `tr 1`.

See more: jones-planar-algebras-i p.29
See more: jones-planar-algebras-i p.30
See more: jones-planar-algebras-i p.29
Convention: a box has an unshaded region on its left and its string is read upwards, so the box b above the box a is the box ba; the loop relation is imposed in both shadings, the shaded loop beside a through string; tr may be any linear functional, the source's case being tr(ab) = tr(ba). -/
noncomputable def oneBoxPlanar (tr : A →ₗ[K] K) (n : ℕ) : AlgCat.{max u w} K :=
  Presented K (oneBoxRelations K A tr) n

end PlanarAlgebraB
