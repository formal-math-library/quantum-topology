/-
The objects of the complex of bimodules of an unoriented tangle diagram.
-/
import Canon.Khovanov.ArcAlgebra.TangleComplex

/-!
# The objects of the complex of the resolutions of a tangle diagram

The resolutions of a tangle diagram give graded bimodules over the arc algebras.  Those with the
same number of 1-resolutions are added up to one object of a complex, before this complex is shifted
according to an orientation.

## Main definitions

* `Published3.Khovanov.chainObject D k`: the object in degree `k`.
-/

open TangleB RightGradedModuleCat KhovanovArc

namespace Published3.Khovanov

variable {m n : ℕ}

/-- The object in degree `k` of Khovanov's complex of graded `Hᵐ`-`Hⁿ`-bimodules of an unoriented
tangle diagram `D` with `2 n` bottom and `2 m` top end points, before the shifts that depend on an
orientation: the direct sum of the bimodules `F(D(T)){-k}` over the sets `T` of `k` crossings,
where `D(T)` is the flat tangle with the 1-resolution at the crossings in `T` and the 0-resolution
at the others.

See more: khovanov-functor-valued-tangles p.34
See more: khovanov-functor-valued-tangles p.33
See more: khovanov-functor-valued-tangles p.32
Convention: `k` is an integer, as for all complexes; below zero and above the number of crossings the sum is empty. -/
noncomputable def chainObject (D : PD (2 * n) (2 * m)) (k : ℤ) :
    GradedBimodule (ArcAlgebra.grading m) (ArcAlgebra.grading n) ℤ :=
  GradedBimodule.sum fun T : {T : Finset D.Crossing // (T.card : ℤ) = k} =>
    (resolutionBimodule D (resolutionAt D T.1)).shift (-k)

end Published3.Khovanov
