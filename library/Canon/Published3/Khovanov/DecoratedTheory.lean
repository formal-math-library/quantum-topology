/-
The field theory of the Frobenius algebra `R[X]/(X² - t)` on Wehrli's decorated cobordisms.
-/
import Canon.Lemmas.Links3.Khovanov.DecoratedMatrix

/-!
# The field theory of a rank two Frobenius algebra on decorated cobordisms

In Wehrli's category of decorated cobordisms a sphere with three dots is a free parameter.  For an
element `t` of a commutative algebra `R` over the field with two elements, the Frobenius algebra
`R[X]/(X² - t)` gives a functor from this category to the modules over `R`: a dot stands for
multiplication by `X`, and the sphere with three dots for `t`.

## Main definitions

* `Published3.decoratedFieldTheory t`: the functor of `R[X]/(X² - t)` on the decorated cobordisms
  between collections of circles.
-/

open CategoryTheory BarNatan KhovanovB

namespace Published3

universe u

variable {R : Type u} [CommRing R] [Algebra (ZMod 2) R] (t : R)

/-- The **field theory of the Frobenius algebra `A = R[X]/(X² - t)` on decorated cobordisms**
modulo the local relations, for a commutative algebra `R` over the field with two elements.  A
collection of circles is sent to the tensor power of `A` over the circles, the free module on the
states of the collection; a state is the set of the circles that carry `X`, the other circles
carrying `1`.  A dotted cobordism acts on row vectors by its matrix `Published3.dottedEntry`: a dot
multiplies by `X`, a disk is the unit or the counit, and a pair of pants is the product or the
coproduct.

See more: wehrli-mutation-invariance-khovanov p.7 ; khovanov-link-homology-frobenius p.4
Convention: the source takes `t = 0` and `t = 1` in the field with two elements; here `R` and `t` are any. The source's module of a collection `O` of circles, the morphisms from the empty collection to `O` tensored with `R`, is written as the tensor power of `A`. -/
noncomputable def decoratedFieldTheory : Wehrli.CobEll 0 ⥤ ModuleCat.{u} R :=
  CategoryTheory.Quotient.lift (Wehrli.localRel 0)
    { obj := fun X => ModuleCat.of R (Finset (Cob3Dot.smoothing X).Loop → R)
      map := fun {X Y} f => ModuleCat.ofHom (Matrix.vecMulLinear
        (decoratedMatrix t (Cob3Dot.smoothing X) (Cob3Dot.smoothing Y) f))
      map_id := fun X => ModuleCat.hom_ext <| LinearMap.ext fun v =>
        (congrArg (Matrix.vecMul v) (decoratedMatrix_id t (Cob3Dot.smoothing X))).trans
          (Matrix.vecMul_one v)
      map_comp := fun {X Y Z} f g => ModuleCat.hom_ext <| LinearMap.ext fun v =>
        (congrArg (Matrix.vecMul v) (decoratedMatrix_comp t (O := Cob3Dot.smoothing X)
          (O' := Cob3Dot.smoothing Y) (O'' := Cob3Dot.smoothing Z) f g)).trans
          (Matrix.vecMul_vecMul v _ _).symm }
    fun X Y f g h => ModuleCat.hom_ext <| LinearMap.ext fun v =>
      congrArg (Matrix.vecMul v) (decoratedMatrix_eq_of_localRel t (O := Cob3Dot.smoothing X)
        (O' := Cob3Dot.smoothing Y) f g h)

end Published3
