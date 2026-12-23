import Canon.LieSuper.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The structure form of a metrized Lie superalgebra

The weight system of a metrized Lie superalgebra puts a tensor at every trivalent vertex of a Jacobi
diagram.  Read through the form, it is a trilinear form, made of the bracket and of the invariant
form of the Lie superalgebra.
-/

namespace Published2.LieSuper

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The **structure form** of a Lie superalgebra `g` with a bilinear form `B`: the trilinear form
`(x, y, z) ↦ -B([x, y], z)`.  If `B` metrizes `g`, this is the tensor `-J` that the weight system of
`g` assigns to a tripod, where `J` is the tensor of the bracket and `g` is identified with its dual
by `B`.

Convention: the sign is the one that belongs to the orientation of the trivalent vertices and to the relation STU; `B` may be any bilinear form.

See more: cdm-vassiliev-book p.182 ; cdm-vassiliev-book p.198 -/
def structureForm (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L) :
    L →ₗ[R] L →ₗ[R] L →ₗ[R] R :=
  g.bracket.compr₂ (-B)

end Published2.LieSuper
