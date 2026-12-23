/-
Maps of simplicial sets that preserve the colimit of one diagram.
-/
import Canon.InfinityCat.Colimit

/-!
# Preservation of the colimit of a diagram

A map of simplicial sets, for example a functor between infinity-categories, preserves the colimit
of a diagram `p` if it sends the colimit cocones under `p` to colimit cocones.

## Main definitions

* `Published3.PreservesColimitOf p F`: the map `F` preserves the colimit of the diagram `p`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet

namespace Published3

/-- A map `F : C ⟶ D` of simplicial sets *preserves the colimit of the diagram* `p : K ⟶ C` if it
carries every colimit cocone under `p` to a colimit cocone.

See more: lurie-htt p.66
Convention: a diagram without a colimit is no condition on `F`; colimits being unique up to equivalence, every colimit cocone under `p` is tested instead of one; stated for any simplicial sets. -/
def PreservesColimitOf {K C D : SSet.{u}} (p : K ⟶ C) (F : C ⟶ D) : Prop :=
  ∀ (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₀ ≫ h = p → InfinityCat.IsColimitCocone h x →
    InfinityCat.IsColimitCocone (h ≫ F) (F.app _ x)

end Published3
