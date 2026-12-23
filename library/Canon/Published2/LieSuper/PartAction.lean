/-
The action of the even part of a Lie superalgebra on the homogeneous parts.
-/
import Canon.LieSuper.Basic

/-!
# The parts of a Lie superalgebra as modules over the even part

The even part of a Lie superalgebra is a Lie algebra, and the bracket makes the odd part, and the
even part itself, a module over it.

## Main definition

* `Published2.LieSuper.partAction g i`: the representation `x ↦ [x, ·]` of the even part of `g` on
  the part of degree `i`.
-/

namespace Published2.LieSuper

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The **action of the even part on a homogeneous part** of the Lie superalgebra `g`: the even
element `x` acts on the part of degree `i` by `y ↦ [x, y]`.  In degree `1` this is the odd part as a
module over the even part, in degree `0` the adjoint representation of the even part.

See more: standard textbooks
Convention: the even part acts from the left; the action is given as the linear map into the endomorphisms. -/
def partAction (g : LieSuperalgebraB R L) (i : ZMod 2) :
    g.part 0 →ₗ[R] Module.End R (g.part i) where
  toFun x := (g.bracket x).restrict fun y hy => zero_add i ▸ g.bracket_mem 0 i x y x.2 hy
  map_add' x y := LinearMap.ext fun z => Subtype.ext (g.bracket.map_add₂ x y z)
  map_smul' c x := LinearMap.ext fun z => Subtype.ext (g.bracket.map_smul₂ c x z)

end Published2.LieSuper
