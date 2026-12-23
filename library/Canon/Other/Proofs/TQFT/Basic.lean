import Canon.Other.Proofs.TQFT.BordismCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Oriented closed topological field theories

A topological field theory is a symmetric monoidal functor from the bordism category to modules.

## Main definitions

* `Canon.TQFT k d`, with its category of monoidal natural transformations.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace Canon

/-- The structure that makes a functor symmetric monoidal: strong monoidal and compatible with the
symmetries of both categories. -/
abbrev TQFT.SymmetricMonoidal {k : Type u} [CommRing k] {d : ℕ}
    (F : Bord d ⥤ ModuleCat.{u} k) :=
  F.Braided

/-- An oriented closed topological field theory in dimension `d + 1` with values in `k`-modules: a
symmetric monoidal functor from the category of bordisms to the category of `k`-modules with its
tensor product. Morphisms of theories are monoidal natural transformations.

-/
structure TQFT (k : Type u) [CommRing k] (d : ℕ) where
  /-- The underlying functor. -/
  toFunctor : Bord d ⥤ ModuleCat.{u} k
  /-- The functor is symmetric monoidal. -/
  [braided : TQFT.SymmetricMonoidal toFunctor]

namespace TQFT

variable {k : Type u} [CommRing k] {d : ℕ}

instance (Z : TQFT k d) : SymmetricMonoidal Z.toFunctor := Z.braided

/-- The tensorators and the unit map of a theory. -/
instance laxMonoidal (Z : TQFT k d) : Z.toFunctor.LaxMonoidal := inferInstance

instance : Category (TQFT k d) :=
  inferInstanceAs (Category (InducedCategory (LaxBraidedFunctor (Bord d) (ModuleCat.{u} k))
    fun Z : TQFT k d => letI := Z.braided; LaxBraidedFunctor.of Z.toFunctor))

end TQFT

end Canon
