import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Congruence subgroups

For an ideal `I` of a commutative ring `R`, the congruence subgroup of level `I` consists of the
`R`-points of a group that are congruent to `1` modulo `I`. It is defined here for the general
linear group, and for every group that is given by its functor of points.
-/

universe u v w

open CategoryTheory

namespace Published2.CongruenceSubgroup

/-- The *principal congruence subgroup* of level `I` in `GL_n(R)`: the invertible matrices over the
commutative ring `R` that are congruent to the identity matrix modulo the ideal `I`, that is, the
kernel of the reduction `GL_n(R) → GL_n(R / I)`. For the ring of power series over a finite field
and `I = (t ^ N)` these are the open subgroups `K_N` of the general linear group of the local field.

See more: frenkel-langlands-loop-groups p.16 -/
def generalLinear (n : Type*) [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] (I : Ideal R) :
    Subgroup (GL n R) :=
  (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker

/-- The *congruence subgroup* of level `I` in the group `G(R)`, where `G` is a group over `k` given
by its functor of points, `R` is a commutative `k`-algebra and `I` is an ideal of `R`: the points of
`G` over `R` that are congruent to `1` modulo `I`, that is, the kernel of `G(R) → G(R / I)`. For the
power series over `k` and `I = (t ^ N)` it is the subgroup `K_N` of the loop group of `G`.

See more: frenkel-langlands-loop-groups p.33 -/
def ofFunctor {k : Type u} [CommRing k] (G : CommAlgCat.{v} k ⥤ GrpCat.{w}) (R : CommAlgCat.{v} k)
    (I : Ideal R) : Subgroup (G.obj R) :=
  (G.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))).hom.ker

end Published2.CongruenceSubgroup
