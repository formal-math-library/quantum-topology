/-
The relations of Milnor's presentation of the nilpotent quotients of a link group.
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Nilpotent

/-!
# Milnor's presentation

By the theorem of Chen and Milnor every nilpotent quotient of the group of a link has one generator
`xᵢ` for each component, a meridian, and is presented by two kinds of relations: `xᵢ` commutes with
a word `wᵢ` for the longitude of the same component, and a term of the lower central series of the
free group is trivial.

## Main definitions

* `Published2.MilnorPresentation.relations w n`: the normal subgroup of the free group that these
  relations generate.
-/

open scoped commutatorElement

namespace Published2.MilnorPresentation

/-- The normal subgroup of relations of *Milnor's presentation*.  For a word `w i` in the generators
`xᵢ` of a free group `F`, one for each `i`, it is generated, as a normal subgroup, by the
commutators `[xᵢ, w i]` and by the term `Γₙ₊₁ F` of the lower central series `Γ₁ F = F`,
`Γₖ₊₁ F = [Γₖ F, F]`.  If the generators are meridians of the components of a link and the words are
longitudes, then the quotient of `F` by it is the largest quotient of the link group that is
nilpotent of class at most `n`.

See more: meilhan-linking-number-milnor p.4 -/
def relations {ι : Type*} (w : ι → FreeGroup ι) (n : ℕ) : Subgroup (FreeGroup ι) :=
  Subgroup.normalClosure (Set.range fun i => ⁅FreeGroup.of i, w i⁆) ⊔
    (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries n

end Published2.MilnorPresentation
