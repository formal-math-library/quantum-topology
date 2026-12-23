import Canon.CobordismLow.DimensionOne
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# The classes of dualizable objects

The objects of a symmetric monoidal `(∞, 1)`-category `C` that have duals are classified by the path
components of the space of objects that they make up.

## Main definitions

* `Published2.DualizableClasses.dualizableClasses hC`: the classes of dualizable objects of `C`.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.DualizableClasses

/-- The **classes of dualizable objects** of a symmetric monoidal Segal space `C`: the path
components of the space of objects of `C⟨1⟩` that contain a dualizable object.  Every object of such
a component is dualizable.  When `C` is complete, so that it is a symmetric monoidal
`(∞, 1)`-category, two objects lie in one path component exactly when they are isomorphic in the
homotopy category, and these are the isomorphism classes of dualizable objects.

See more: lurie-classification-tft-cobordism-hypothesis p.14
See more: lurie-classification-tft-cobordism-hypothesis p.38
Convention: stated for every symmetric monoidal Segal space; the source takes an (∞, 1)-category, a complete one, where path components are isomorphism classes. -/
def dualizableClasses {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (hC : IsSymmetricMonoidal C) :
    Set (SSet.π₀ (C.obj (1 : ℕ)).core) :=
  {c | ∃ x : (C.obj (1 : ℕ)).Obj, CobordismLow.IsDualizable hC x ∧ SSet.π₀.mk x = c}

end Published2.DualizableClasses
