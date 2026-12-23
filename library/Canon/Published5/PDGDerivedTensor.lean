/-
Derived tensor functors of p-DG bimodules.
-/
import Canon.Lemmas.Checks.PDG.DerivedIsomorphisms
import Canon.Published5.PDGBarResolution
import Canon.Published5.PDGTensor

/-!
# Derived tensor functors of p-DG bimodules

Over a field the tensor functor `X ⊗_B -` of a p-DG bimodule has a left derived functor on derived
categories, the tensor product with the bar resolution.

## Main definitions

* `Published5.PDG.derivedTensor X`: the functor `X ⊗^L_B -`.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- The **derived tensor functor** `X ⊗^L_B -` from the derived category of `B` to that of `A`: it
takes the bar resolution, applies `X ⊗_B -` and passes to the derived category.

See more: khovanov-qi-approach-categorification-some p.21
See more: qi-hopfological-algebra p.39
Convention: determined up to isomorphism, as the bar resolution is. -/
def derivedTensor (X : Bimodule A B) : DerivedCategory B ⥤ DerivedCategory A :=
  barResolution B ⋙ homotopyTensor X ⋙ derivedQ A

/-- The natural map from the derived tensor functor to the tensor functor. -/
def derivedTensorCounit (X : Bimodule A B) :
    derivedQ B ⋙ derivedTensor X ⟶ homotopyTensor X ⋙ derivedQ A :=
  Functor.whiskerRight (barResolutionAdjunction B).counit (homotopyTensor X ⋙ derivedQ A)

/-- It is universal: the derived tensor functor is a left derived functor. -/
instance isLeftDerivedFunctor_derivedTensor (X : Bimodule A B) :
    (derivedTensor X).IsLeftDerivedFunctor (derivedTensorCounit X) (quasiIso B) := by
  let adj := barResolutionAdjunction B
  have h (N : HomotopyCategory B) : IsIso ((derivedQ B).map (adj.counit.app N)) :=
    adj.isIso_map_counit (quasiIso B) N
  refine Functor.isLeftDerivedFunctor_of_isIso_app (derivedQ B) (quasiIso B) adj.counit
    (fun N => ?_) _ _ fun N => ?_
  · obtain ⟨f, hf⟩ := (toHomotopy B).map_surjective (adj.counit.app N)
    exact ⟨f, (Checks.PDGDerived.isIso_toDerivedMap_iff f).1 (by
      have := h N
      rwa [← hf] at this), hf⟩
  · have hP := adj.leftOrthogonal_obj_of_isLocalization (quasiIso B)
    let P := (barResolution B).obj ((derivedQ B).obj N)
    have := h P
    have : IsIso (adj.counit.app P) :=
      MorphismProperty.isIso_of_leftOrthogonal (derivedQ B) (hP _) (hP _) _
    exact inferInstanceAs (IsIso ((homotopyTensor _ ⋙ derivedQ A).map (adj.counit.app P)))

end Published5.PDG
