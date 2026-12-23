/-
The components of a quantum moment map.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The components of a quantum moment map

Let a monoidal category `A` act on a category `M` from the right. An automorphism `Γ` of the action,
such as the monodromy of a disc round a puncture, determines for each object `N` of `M` a quantum
moment map. Its source is the coend of the objects `V* ⊗ V`, so it is given by one component for
each dualisable object `V`.

## Main definitions

* `Published2.MomentMap.component Γ N V`: the component at `V`.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory MonoidalRightAction

namespace Published2.MomentMap

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {M : Type u'} [Category.{v'} M] [MonoidalRightAction A M]

/-- The *component* at a dualisable object `V` of the quantum moment map of an object `N`, for
isomorphisms `Γ` of the values of the action, such as an automorphism of the action. The dual `V*`
and then `V` act on `N`. The component applies `Γ` to `V*` acting on `N`, joins `V*` and `V` and
contracts them by the evaluation.

See more: bzbj-quantum-character-varieties p.26
Convention: the source has the free module `N = B` over an algebra `B` and precedes this map by the unit of `B`, so that it starts at `V* ⊗ V`; any family of isomorphisms `Γ` is allowed, that of the source being natural. -/
def component (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) (N : M) (V : A) [HasRightDual V] :
    (N ⊙ᵣ (Vᘁ : A)) ⊙ᵣ V ⟶ N :=
  (Γ N (Vᘁ : A)).hom ⊵ᵣ V ≫ (αᵣ N (Vᘁ : A) V).inv ≫ N ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ N).hom

end Published2.MomentMap
