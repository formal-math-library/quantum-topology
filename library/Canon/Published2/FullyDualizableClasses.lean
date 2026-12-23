import Canon.HigherCat.DualizableCore
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Equivalence classes of fully dualizable objects

The cobordism hypothesis compares field theories with fully dualizable objects, both up to
equivalence.  In a symmetric monoidal `(∞, n)`-category the equivalence classes of objects are the
path components of the `∞`-groupoid of objects.

## Main definitions

* `Published2.FullyDualizableClasses.classes A hA`: the set of the equivalence classes of fully
  dualizable objects.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2.FullyDualizableClasses

variable {n : ℕ}

/-- The set of **equivalence classes of fully dualizable objects** of a symmetric monoidal
`(∞, n)`-category `A`, as a set of path components of the space of objects of `A⟨1⟩`: a component
belongs to it when it contains a fully dualizable object.

See more: lurie-classification-tft-cobordism-hypothesis p.14
Convention: a symmetric monoidal (∞,n)-category is a symmetric monoidal complete n-fold Segal space A; as A⟨1⟩ is complete, two objects are equivalent exactly when they lie in one path component of its space of objects. -/
def classes (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hA : IsSymmetricMonoidalComplete A) :
    Set (SSet.π₀ (A.obj (1 : ℕ)).core) :=
  SSet.π₀.mk '' (fullyDualizableCore A hA).obj (op ⦋0⦌)

end Published2.FullyDualizableClasses
