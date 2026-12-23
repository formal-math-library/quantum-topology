/-
Adding a handle to the relator of a surface group.
-/
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Adding a handle to a word

The group of a closed oriented surface of genus `g` has one relator, a product of `g` commutators of
generators.  A further handle of the surface brings two new generators `x` and `y` and puts their
commutator in front of the relator.

## Main definitions

* `Published2.SurfaceGroup.addHandle s`: the word `⁅x, y⁆ s` for new generators `x`, `y`.
-/

open commutatorElement

namespace Published2.SurfaceGroup

/-- The word `⁅x, y⁆ s` that arises from the word `s` by **adding a handle**: `x` and `y` are two
new generators, and the generators in `s` are kept.

See more: standard textbooks
Convention: `⁅x, y⁆` is `x * y * x⁻¹ * y⁻¹`; words are elements of free groups, the new generators are `inl 0` and `inl 1`, and an old generator `a` becomes `inr a`. -/
def addHandle {α : Type*} (s : FreeGroup α) : FreeGroup (Fin 2 ⊕ α) :=
  ⁅(FreeGroup.of (Sum.inl 0) : FreeGroup (Fin 2 ⊕ α)), FreeGroup.of (Sum.inl 1)⁆ *
    FreeGroup.map Sum.inr s

end Published2.SurfaceGroup
