/-
The Gauss sum of a linking pairing.
-/
import Canon.Algebra.QuadraticForm.GaussSum

/-!
# The Gauss sum of a linking pairing

The linking pairing of a closed oriented 3-manifold is a pairing of the torsion subgroup of its
first homology, a finite abelian group, with values in `ℚ/ℤ`. Its Gauss sum occurs in the values of
the quantum `SU(2)` invariants at low levels.

## Main definition

* `Published3.linkingGaussSum b ε`: the Gauss sum of the pairing `b` for the sign `ε`.
-/

namespace Published3

/-- The **Gauss sum of the pairing** `b : G × G → ℚ/ℤ` on a finite abelian group `G`, for a sign
`ε`: the number `∑_y exp (2πi ε b(y, y))`, where `y` runs over `G`.

See more: standard textbooks
Convention: the pairing need not be symmetric or non-degenerate; for the sign `-1` this is the Gauss sum of the opposite pairing, as of the manifold with the other orientation. -/
noncomputable def linkingGaussSum {G : Type*} [AddCommGroup G] [Finite G]
    (b : G →+ G →+ AddCircle (1 : ℚ)) (ε : ℤˣ) : ℂ :=
  QuadraticFunction.gaussBrown
    { toFun := fun y => (ε : ℤ) • b y y
      polar_add_left := fun x y z => by
        simp only [map_add, AddMonoidHom.add_apply, smul_add]
        abel }

end Published3
