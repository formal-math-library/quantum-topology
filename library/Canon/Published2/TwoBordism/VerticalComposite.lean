/-
The vertical composition of classes of bordisms with corners.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus

/-!
# Vertical composition in the bordism bicategory

The 2-morphisms of the oriented bordism bicategory from the bordism `S` to the bordism `T` are the
classes of bordisms with corners from `S` to `T`.  They are composed by gluing the target of one
bordism with corners to the source of the next; the class does not depend on the gluing chosen.

## Main definition

* `Published2.TwoBordism.vcomp f g`: the vertical composite, `f` first.
-/

noncomputable section

namespace Published2.TwoBordism

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} {S T U : BordismB M N}

/-- The **vertical composite** of the classes `f`, from `S` to `T`, and `g`, from `T` to `U`, of
bordisms with corners: the class of a bordism glued along `T` from a bordism of the class `f` and a
bordism of the class `g`.

See more: schommer-pries-thesis-2d-extended-tqft p.209 -/
def vcomp (f : BordismB.TwoBordism.Class S T) (g : BordismB.TwoBordism.Class T U) :
    BordismB.TwoBordism.Class S U :=
  f.vcomp g

end Published2.TwoBordism
