import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.CategoryTheory.ConcreteCategory.Basic

/-!
# Sheaves on a topological space, by gluing of sections

The sheaf condition for a presheaf on a topological space, stated with elements: compatible
sections on an open cover of an open set come from exactly one section on that set. The
presheaf may take values in any concrete category, the condition being imposed on underlying
sets; for presheaves of sets this is the usual notion, and for presheaves of abelian groups,
rings or modules it gives sheaves of these structures. `Sanity.lean` compares it with Mathlib's
`TopCat.Presheaf.IsSheaf`.
-/

open CategoryTheory TopologicalSpace Opposite

universe u

namespace TopCat.Presheaf

variable {C : Type*} [Category C] {FC : C → C → Type*} {CC : C → Type*}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory C FC]

/-- A presheaf `F` on a topological space `X`, with values in a concrete category, is a sheaf
when for every open `U`, every family `V i` of opens contained in `U` with union `U`, and every
choice of elements `a i` of `F (V i)` whose restrictions to `V i ⊓ V j` agree for all `i`, `j`,
exactly one element of `F U` restricts to `a i` on each `V i`. Elements and restriction maps are
those of the underlying sets; for a presheaf of sets they are the sections and restriction maps
themselves.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.91.
See more: Stacks Project, Tag 006T and Tag 0073 -/
def IsSheafByGluing {X : TopCat.{u}} (F : TopCat.Presheaf C X) : Prop :=
  ∀ (U : Opens X) (ι : Type u) (V : ι → Opens X) (hV : ∀ i, V i ≤ U), (⨆ i, V i) = U →
    ∀ a : ∀ i, ToType (F.obj (op (V i))),
      (∀ i j, F.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (a i) =
        F.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (a j)) →
      ∃! s : ToType (F.obj (op U)), ∀ i, F.map (homOfLE (hV i)).op s = a i

end TopCat.Presheaf
