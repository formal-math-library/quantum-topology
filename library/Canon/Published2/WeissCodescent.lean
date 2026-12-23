/-
Functors on open sets that satisfy codescent for Weiss covers.
-/
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.NerveHomotopy
import Canon.Published2.WeissBasis
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.Topology.Sets.Opens

/-!
# Weiss cosheaves

A functor on the open subsets of a space is a Weiss cosheaf when its value at an open set is glued
together from its values inside the members of any Weiss cover.  The colimit that glues them may
also be taken over simple open sets only, such as the finite disjoint unions of discs of a manifold,
and the functor need not be defined at all open sets.

## Main definitions

* `Published2.WeissCodescent.HasWeissCodescent j 𝔅 F`: codescent of the functor `F` along the family
  `𝔅` of open sets.
* `Published2.WeissCodescent.IsWeissCosheaf F`: the functor `F` on all open sets is a Weiss cosheaf.
-/

universe u

open CategoryTheory Set TopologicalSpace InfinityCat Published2.WeissBasis

namespace Published2.WeissCodescent

/-- Let `P` be a partially ordered set of open subsets of `X`, let `𝔅` be a family of members of
`P`, and let `F` be a functor from `P` to an ∞-category `C`.  The functor has **Weiss codescent**
along `𝔅` if, for every `U` in `P` and every Weiss cover of `U`, the object `F(U)` is the colimit of
the objects `F(B)` over the members `B` of `𝔅` that are contained in a member of the cover.

See more: ayala-francis-primer p.17
Convention: the source takes for `P` and `𝔅` all open subsets of a manifold, which is `IsWeissCosheaf`; with fewer open sets it is the same condition on a functor known only on these, glued from a chosen basis. The embedding `j` says which open sets the members of `P` are; `C` may be any simplicial set. -/
def HasWeissCodescent {X : Type*} [TopologicalSpace X] {P : Type u} [PartialOrder P]
    (j : P ↪o Opens X) (𝔅 : Set P) {C : SSet.{u}} (F : nerve P ⟶ C) : Prop :=
  ∀ (U : P) (𝒱 : Set (Set X)) (h : IsWeissCover 𝒱 (j U)),
    IsColimitCocone
      (nerveCocone (Preorder.coconeOfUpperBound
        (Subtype.mono_coe fun B => B ∈ 𝔅 ∧ ∃ V ∈ 𝒱, (j B : Set X) ⊆ V).functor
        (x := U) (by
          rintro _ ⟨⟨B, -, V, hV, hBV⟩, rfl⟩
          exact j.le_iff_le.1 (hBV.trans (h.1 V hV).2))) ≫ F)
      (F.app _ (nerveEquiv.symm U))

/-- A functor `F` from the partially ordered set of all open subsets of `X` to an ∞-category `C` is
a **Weiss cosheaf** on `X` if, for every open set `U` and every Weiss cover of `U`, the object
`F(U)` is the colimit of the objects `F(W)` over the open sets `W` contained in a member of the
cover.

See more: ayala-francis-primer p.11
See more: ayala-francis-primer p.17
Convention: on one space, which need not be a manifold, where the first passage has all manifolds of a dimension; a covering sieve is given by a cover that generates it. -/
def IsWeissCosheaf {X : Type u} [TopologicalSpace X] {C : SSet.{u}} (F : nerve (Opens X) ⟶ C) :
    Prop :=
  HasWeissCodescent (OrderIso.refl (Opens X)).toOrderEmbedding univ F

end Published2.WeissCodescent
