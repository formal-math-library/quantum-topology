/-
The last vertex map of the twisted simplices.
-/
import Canon.Published3.InfinityCategory.TwistedSimplex

/-!
# The last vertex map of the twisted simplices

A non-empty subset of `{0, …, n}` has a largest element.  This gives a map from the twisted
simplices to the standard simplices, which compares straightening over a point with the identity.

## Main definitions

* `Published3.twistedSimplex.lastVertex`: the map from the twisted simplices to the standard ones.
-/

universe u

namespace Published3.twistedSimplex

open CategoryTheory PartialOrder

variable {n m : SimplexCategory} {k : SimplexCategoryᵒᵖ}

/-- The largest element of a non-empty subset of `{0, …, n}`. -/
def largest (n : ℕ) : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) →o Fin (n + 1) where
  toFun I := (I.finset.max' I.nonempty).down
  monotone' I _ h := Finset.max'_subset I.nonempty h

private theorem largest_le {n : ℕ} {I : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))}
    {a : Fin (n + 1)} (h : ∀ j ∈ I.finset, j.down ≤ a) : largest n I ≤ a :=
  Finset.max'_le _ I.nonempty ⟨a⟩ h

private theorem le_largest {n : ℕ} {I : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))}
    {j : ULift.{u} (Fin (n + 1))} (h : j ∈ I.finset) : j.down ≤ largest n I :=
  Finset.le_max' _ j h

private theorem largest_map (f : n ⟶ m)
    (I : NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1)))) :
    largest m.len (I.map f.toOrderHom.uliftMap) = f.toOrderHom (largest n.len I) := by
  refine (largest_le fun j hj => ?_).antisymm (le_largest (j := ⟨f.toOrderHom (largest n.len I)⟩)
    ((I.mem_map_iff _ _).2 ⟨_, Finset.max'_mem _ I.nonempty, rfl⟩))
  obtain ⟨i, hi, rfl⟩ := (I.mem_map_iff _ j).1 hj
  exact f.toOrderHom.monotone (le_largest hi)

private theorem AgreeAbove.largest_eq {σ τ : (SimplexCategory.sd.{u}.obj n).obj k}
    (h : AgreeAbove σ τ) (l : Fin (k.unop.len + 1)) :
    largest n.len (σ.obj l) = largest n.len (τ.obj l) := by
  obtain ⟨i, h⟩ := h
  have key {I J : NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1)))}
      (hJ : i ∈ J.finset) (h : ∀ j > i, j ∈ I.finset → j ∈ J.finset) :
      largest n.len I ≤ largest n.len J := largest_le fun j hj => by
    rcases le_or_gt j i with hji | hij
    · exact hji.trans (le_largest hJ)
    · exact le_largest (h j hij hj)
  exact (key (h l).2.1 fun j hj => ((h l).2.2 j hj).1).antisymm
    (key (h l).1 fun j hj => ((h l).2.2 j hj).2)

/-- The **last vertex map** `π : Q^n ⟶ Δ[n]` from the twisted simplices to the standard simplices.
The simplex of a chain `I₀ ⊆ ⋯ ⊆ I_k` goes to the simplex of `Δ[n]` with the vertices
`max I₀ ≤ ⋯ ≤ max I_k`.

See more: lurie-htt p.94 -/
noncomputable def lastVertex : twistedSimplex.{u} ⟶ SSet.stdSimplex where
  app n := desc
    { app := fun k => ↾fun σ => SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
        ⟨fun l => largest n.len (σ.obj l), fun _ _ h =>
          (largest n.len).monotone (leOfHom (σ.map (homOfLE h)))⟩) }
    fun k σ τ h => congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext h.largest_eq)))
  naturality n m f := by
    ext k ⟨σ⟩
    exact congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun l => largest_map f (σ.obj l))))

end Published3.twistedSimplex
