import Canon.TangleGeneral.Labels.Proofs.Descent

/-!
# Excision passes along levelwise weak equivalences

A presheaf of Kan complexes on the open sets of a space, with fibrations as restrictions, is
excisive when a map from it to an excisive presheaf is a weak equivalence on every open set.

## Main results

* `TangleGeneral.Labels.IsExcisive.of_levelwise`
-/

open CategoryTheory Opposite Limits TopologicalSpace HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace TangleGeneral.Labels.IsExcisive

variable {X : Type} [TopologicalSpace X] {F G : (Opens X)ᵒᵖ ⥤ SSet.{0}}

/-- A presheaf of Kan complexes with fibrations as restrictions and a map to an excisive one that
is a weak equivalence on every open set is excisive. -/
theorem of_levelwise (hG : IsExcisive G) (η : F ⟶ G)
    (hη : ∀ U, HigherCat.IsWeakEquivalence (η.app (op U)))
    (hK : ∀ U, SSet.KanComplex (F.obj (op U)))
    (hp : ∀ {U V : Opens X} (h : U ≤ V), Fibration (F.map (homOfLE h).op)) : IsExcisive F where
  kanComplex := hK
  fibration := hp
  sup U V := by
    have := hK V
    have := hG.kanComplex V
    have := hK (U ⊓ V)
    have := hG.kanComplex (U ⊓ V)
    have := hp (inf_le_left : U ⊓ V ≤ U)
    have := hG.fibration (inf_le_left : U ⊓ V ≤ U)
    refine ((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Canon.IsWeakEquivalence.pullback_map (η.naturality (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
      (η.naturality (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (hη U))
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (hη V))
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (hη (U ⊓ V))))).of_comp_right ?_
    rw [← restrictionPair_naturality η U V]
    exact (hη _).comp (hG.sup U V)
  iSup {U} hU := by
    refine (isWeakEquivalence_of_towers (fun _ ↦ hK _) (fun m ↦ hp (hU (Nat.le_succ m)))
      (fun _ ↦ hG.kanComplex _) (fun m ↦ hG.fibration (hU (Nat.le_succ m)))
      (Functor.whiskerLeft (openSequence hU).op η) (fun m ↦ hη (U m.unop)) (limit.isLimit _)
      (limit.isLimit _) (limMap (Functor.whiskerLeft (openSequence hU).op η))
      fun m ↦ limMap_π _ m).of_comp_right ?_
    rw [← restrictionLimit_naturality η hU]
    exact (hη _).comp (hG.iSup hU)

end TangleGeneral.Labels.IsExcisive
