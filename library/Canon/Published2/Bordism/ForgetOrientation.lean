/-
The forgetful functor from the oriented bordism category to the unoriented one.
-/
import Canon.Bordism.Unoriented.Forget

/-!
# Forgetting orientations

Dropping the orientations turns closed oriented manifolds into closed manifolds and oriented
bordisms into bordisms.  This is the forgetful functor from the bordism category of manifolds
with the structure group `SO` to the bordism category of all manifolds, in its one-categorical
form.

## Main definitions

* `Published2.Bordism.underlyingManifold M`: the closed manifold of a closed oriented one.
* `Published2.Bordism.forgetOrientation m`: the forgetful functor.
-/

open CategoryTheory

noncomputable section

namespace Published2.Bordism

variable {m : ℕ}

/-- The closed manifold of a closed oriented manifold `M`: the same compact space with the same
smooth structure, without its orientation.

See more: lurie-classification-tft-cobordism-hypothesis p.57 -/
def underlyingManifold (M : BordismB.ClosedOrientedManifold m) :
    Unoriented.BordismB.ClosedManifold m :=
  M.forget

/-- The forgetful functor from the oriented bordism category, with closed oriented manifolds of
dimension `m` as objects and classes of oriented bordisms of dimension `m + 1` as morphisms, to
the unoriented bordism category of the same dimension.  It keeps the manifold of an object, and
the manifold and both collars of a bordism, and drops the orientations.

See more: schommer-pries-thesis-2d-extended-tqft p.249
See more: lurie-classification-tft-cobordism-hypothesis p.57
Convention: of the functors of the second source this is the one of the inclusion of the special orthogonal group in the orthogonal group, on the ordinary bordism category. -/
def forgetOrientation (m : ℕ) :
    BordismB.ClosedOrientedManifold m ⥤ Unoriented.BordismB.ClosedManifold m where
  obj := underlyingManifold
  map f := BordismB.Hom.forget f
  map_id _ := rfl
  map_comp f g := BordismB.Hom.forget_comp f g

end Published2.Bordism

end
