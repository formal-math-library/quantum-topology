import Canon.Other.Proofs.LinkHomology.BarNatan.TautologicalFunctor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Additive

/-!
# The tautological functor on complexes

The tautological functor of the empty smoothing turns a formal complex over dotted cobordisms
without boundary into a complex of modules.

## Main definitions

* `Canon.BarNatan.tautologicalComplexFunctor`: `F_∅` on formal complexes over dotted
  cobordisms.
-/

noncomputable section

open CategoryTheory

namespace Canon.BarNatan

universe u

variable (k : Type u) [CommRing k]

/-- The tautological functor `F_∅` of the empty smoothing on formal complexes over dotted
cobordisms without boundary: degree by degree, a formal sum of smoothings goes to the families of
morphisms from the empty smoothing to its summands.


-/
abbrev tautologicalComplexFunctor :
    CochainComplex (Mat_ (DottedCob k 0)) ℤ ⥤ CochainComplex (ModuleCat.{u} k) ℤ :=
  (LocalCob.tautologicalMatFunctor (LocalCob.mk (R := dottedRelations k)
    Smoothing.empty)).mapHomologicalComplex _

end Canon.BarNatan

end
