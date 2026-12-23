/-
Excisive presheaves of spaces on the open subsets of a space.
-/
import Canon.HigherCat.HomotopyPullback
import Canon.Published2.HomotopyLimit
import Mathlib.Topology.Sets.Opens

/-!
# Excisive presheaves of spaces

A presheaf of spaces on the open subsets of a topological space is excisive if its value at a union
of two open sets is the homotopy fibre product over the value at their intersection, and its value
at an increasing union is the homotopy limit. Immersions of one manifold in another form such a
presheaf in the source manifold; this reduces a computation of it to small discs.

## Main definitions

* `Published2.HomotopySheaf.IsExcisive F`: the presheaf `F` of simplicial sets is excisive.
-/

universe u v

open CategoryTheory Limits Opposite TopologicalSpace HigherCat

namespace Published2.HomotopySheaf

/-- The presheaf `F` of spaces on the open subsets of `X` is *excisive*: its value at `U ∪ V` is
the homotopy fibre product of its values at `U` and `V` over its value at `U ∩ V`, and its value at
the union of an increasing sequence of open sets is the homotopy limit of its values at them.

See more: standard notion (M. Weiss, Embeddings from the point of view of immersion theory I)
Convention: spaces are simplicial sets. Nothing is asked of the value at the empty set. -/
structure IsExcisive {X : Type v} [TopologicalSpace X] (F : (Opens X)ᵒᵖ ⥤ SSet.{u}) : Prop where
  /-- The value at `U ∪ V` is the homotopy fibre product over the value at `U ∩ V`. -/
  isHomotopyPullback (U V : Opens X) :
    IsHomotopyPullback (F.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
      (F.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)
      (F.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
      (F.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)
  /-- The value at an increasing union is the homotopy limit of the values. -/
  isHomotopyLimit (U : ℕ →o Opens X) :
    HomotopyLimit.IsHomotopyLimit (F.mapCone (Cocone.op (F := U.monotone.functor)
      { pt := ⨆ n, U n
        ι := { app := fun n => homOfLE (le_iSup U n) } }))

end Published2.HomotopySheaf
