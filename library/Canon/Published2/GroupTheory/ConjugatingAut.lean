import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Automorphisms that preserve conjugacy classes

## Main definitions

* `Published2.ConjugatingAut.classStabilizer w`: the automorphisms of a group that preserve the
  conjugacy classes of the elements `w i`.
* `Published2.ConjugatingAut.basisConjugating α`: the basis-conjugating automorphisms of the free
  group on `α`.
-/

namespace Published2.ConjugatingAut

/-- The stabiliser of the conjugacy classes of a family of elements `w i` of a group `G`: the
subgroup of the automorphisms of `G` that send each `w i` to a conjugate of `w i`.  The conjugating
elements may differ.

See more: J. McCool, Some finitely presented subgroups of the automorphism group of a free group (1975) -/
def classStabilizer {G ι : Type*} [Group G] (w : ι → G) : Subgroup (MulAut G) where
  carrier := {φ | ∀ i, IsConj (w i) (φ (w i))}
  mul_mem' {φ ψ} hφ hψ i := (hφ i).trans (φ.toMonoidHom.map_isConj (hψ i))
  one_mem' i := .refl (w i)
  inv_mem' {φ} hφ i := by
    simpa using (φ⁻¹.toMonoidHom.map_isConj (hφ i)).symm

/-- The group of the **basis-conjugating automorphisms** of the free group on `α`: those that send
every generator to a conjugate of itself.

See more: garoufalidis-kricker-rational-noncommutative-invariant p.38
See more: garoufalidis-kricker-rational-noncommutative-invariant p.8 -/
def basisConjugating (α : Type*) : Subgroup (MulAut (FreeGroup α)) :=
  classStabilizer FreeGroup.of

end Published2.ConjugatingAut
