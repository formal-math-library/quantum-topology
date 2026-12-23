/-
Khovanov's cube of bimodules of a tangle diagram.
-/
import Canon.Khovanov.ArcAlgebra.TangleComplex
import Canon.Khovanov.CommutativeCube

/-!
# The cube of bimodules of a tangle diagram

The resolutions of a tangle diagram with `2 n` bottom and `2 m` top end points are flat tangles.
Their bimodules form a commutative cube with the maps of the saddles at the crossings.  Khovanov's
complex of the diagram is made from this cube.

## Main definitions

* `Published3.ArcAlgebra.bimoduleCube D`: the cube.
-/

open CategoryTheory KhovanovArc TangleB RightGradedModuleCat

namespace Published3.ArcAlgebra

variable {m n : ℕ}

/-- The **cube of bimodules** `V_D` of a tangle diagram `D` with `2 n` bottom and `2 m` top end
points, a commutative cube of graded `Hᵐ`-`Hⁿ`-bimodules over the set of crossings.

At a set `L` of crossings stands the bimodule `F(D(L)){-|L|}` of the resolution `D(L)`, the
1-resolution at the crossings in `L` and the 0-resolution at the others.  The structure map that
adds the crossing `k` to `L` is the map of bimodules of the saddle at `k`, which keeps the degree.

See more: khovanov-functor-valued-tangles p.33
See more: khovanov-functor-valued-tangles p.34 -/
def bimoduleCube (D : PD (2 * n) (2 * m)) : KhovanovB.CommutativeCube D.Crossing
    (GradedBimodule (ArcAlgebra.grading m) (ArcAlgebra.grading n) ℤ) where
  obj L := (resolutionBimodule D (resolutionAt D L)).shift (0 - L.card)
  map _ k hk := cubeEdge D 0 k hk rfl
  comm L k l hk hl hkl hlk :=
    (cubeEdge_comm D 0 k l hk hl hkl hlk rfl (Finset.insert_comm l k L)).trans
      (congrArg (cubeEdge D 0 l hl rfl ≫ ·)
        (cubeEdge_eqToHom D 0 k hlk rfl (Finset.insert_comm k l L)).symm)

end Published3.ArcAlgebra
