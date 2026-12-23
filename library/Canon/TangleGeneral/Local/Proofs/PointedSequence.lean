import Canon.TangleGeneral.Local.Proofs.Pointed

/-!
# Unions of increasing sequences of subdiagrams

The union of an increasing sequence of subdiagrams is its colimit, so pointed maps out of it are
the limit of those out of the steps.

## Main definitions

* `TangleGeneral.Local.Sub.chainCocone`: an increasing sequence of subdiagrams with its union.
* `TangleGeneral.Local.Sub.isColimitChainCocone`: it is a colimit.
-/

open CategoryTheory Opposite Limits

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ}

namespace Sub

variable {F : Diagram N} {s : ℕ → Sub F}

/-- An increasing sequence of subdiagrams, as a diagram. -/
@[simps]
def chainFunctor (hs : Monotone s) : ℕ ⥤ Diagram N where
  obj n := (s n).toDiagram
  map f := homOfLE (hs (leOfHom f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The union of an increasing sequence of subdiagrams, as a cocone on it. -/
@[simps]
def chainCocone (hs : Monotone s) : Cocone (chainFunctor hs) where
  pt := (iUnion s).toDiagram
  ι :=
    { app := fun n ↦ homOfLE fun _ _ _ h ↦ ⟨n, h⟩
      naturality := fun _ _ _ ↦ rfl }

/-- The union of an increasing sequence of subdiagrams is its colimit. -/
def isColimitChainCocone (hs : Monotone s) : IsColimit (chainCocone hs) :=
  evaluationJointlyReflectsColimits _ fun _ ↦ evaluationJointlyReflectsColimits _ fun _ ↦
    Types.FilteredColimit.isColimitOf' _ _
      (fun z ↦ ⟨z.2.choose, ⟨z.1, z.2.choose_spec⟩, rfl⟩)
      fun n _ _ e ↦ ⟨n, 𝟙 n, Subtype.ext (congrArg Subtype.val e :)⟩

end Sub

end TangleGeneral.Local
