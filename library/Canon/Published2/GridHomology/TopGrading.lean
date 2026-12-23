/-
The top total Alexander grading of grid homology.
-/
import Canon.Grid.Homology

/-!
# The top total Alexander grading

The grid homology of a link has an Alexander grading for every component; their sum is the total
Alexander grading. For a knot the greatest total grading in which the hat version does not vanish is
the genus.

## Main definitions

* `Published2.GridHomology.IsTopTotalGrading G k S Z g`: the greatest total Alexander grading of the
  grid homology of `G` is `g`.
-/

namespace Published2.GridHomology

open Grid

/-- The number `g` is the **top total Alexander grading** of the grid homology of the diagram `G`
with the variables of the columns in `Z` set to zero: it is the greatest sum `∑ c, s c` of an
Alexander multi-grading `s` in which this homology, with coefficients in `k` and signs `S`, is not
zero.

See more: Ozsváth and Szabó, Holomorphic disks, link invariants and the multi-variable Alexander polynomial, Section 1 ; bdlls-khovanov-homology-detects p.2
Convention: the hat version, where `Z` has one column on every component, is that of the source. -/
def IsTopTotalGrading {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) (g : ℚ) : Prop :=
  IsGreatest {a | ∃ (d : ℤ) (s : G.Component → ℚ),
    ∑ c, s c = a ∧ Nontrivial (G.gridHomology k S Z d s)} g

end Published2.GridHomology
