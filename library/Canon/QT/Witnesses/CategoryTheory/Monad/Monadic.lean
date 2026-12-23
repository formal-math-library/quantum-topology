import Canon.CategoryTheory.Monad.Monadic
import Mathlib.Algebra.Category.MonCat.Adjunctions
import Mathlib.Algebra.Category.MonCat.FilteredColimits
import Mathlib.CategoryTheory.Adjunction.Limits

open CategoryTheory Limits

namespace QT.Witnesses.CategoryTheory.Monad.Monadic

/-- The free-monoid (list) monad on `Type`: the monad of `MonCat.free ⊣ forget MonCat`. -/
def freeMonoidMonad : _root_.CategoryTheory.Monad (Type) :=
  MonCat.adj.{0}.toMonad

/-- The free-monoid monad sends a type `X` to the free monoid `FreeMonoid X` on it. -/
theorem freeMonoidMonad_obj (X : Type) : (freeMonoidMonad.toFunctor).obj X = FreeMonoid X :=
  rfl

/-- The free-monoid (list) monad on `Type` is finitary: `MonCat.free` is a left adjoint and
`forget MonCat` preserves filtered colimits.

Catalogue: qt-def-finitary-monad. -/
theorem freeMonoidMonad_isFinitary : _root_.CategoryTheory.Monad.IsFinitary freeMonoidMonad :=
  have : PreservesColimitsOfSize.{0, 0} MonCat.free.{0} := MonCat.adj.leftAdjoint_preservesColimits
  ⟨show PreservesFilteredColimits (MonCat.free.{0} ⋙ forget MonCat.{0}) from
    comp_preservesFilteredColimits _ _⟩

/-- The underlying functor of the free-monoid monad does not preserve the initial object: it
sends `PEmpty` to the inhabited type `FreeMonoid PEmpty`. -/
theorem freeMonoidMonad_obj_pempty_nonempty :
    Nonempty ((freeMonoidMonad.toFunctor).obj PEmpty) :=
  ⟨(1 : FreeMonoid PEmpty)⟩

end QT.Witnesses.CategoryTheory.Monad.Monadic
