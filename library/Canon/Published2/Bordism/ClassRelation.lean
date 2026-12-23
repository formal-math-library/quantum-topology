/-
The Lagrangian relation of a morphism of the oriented bordism category.
-/
import Canon.Bordism.Category
import Canon.Export.TQFT.BoundaryRelation
import Canon.Lemmas.SingularCohomology.Basic

/-!
# The Lagrangian relation of a class of bordisms

A bordism `W` from `M` to `N` determines a linear relation between the first real cohomologies of
its ends, the pairs of restrictions of one class of `W`.  A diffeomorphism which respects the ends
does not change it, so the relation belongs to the morphism of the bordism category which `W`
represents.

## Main definitions

* `Published2.Bordism.boundaryRelation f`: the relation of a morphism `f` of the oriented bordism
  category.

## Main results

* `Published2.Bordism.boundaryRelation_eq_of_equiv`: equivalent bordisms have the same relation.
-/

noncomputable section

namespace Published2.Bordism

open scoped Manifold ContDiff
open AlgebraicTopology

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}

/-- The relation of a bordism is contained in that of an equivalent one: pull the classes back
along the inverse diffeomorphism. -/
private theorem boundaryRelation_le_of_equiv {W W' : BordismB M N} (h : W.Equiv W') :
    Export.boundaryRelation W' ≤ Export.boundaryRelation W := by
  obtain ⟨ψ, -, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  have h₁ : (⟨ψ, ψ.continuous⟩ : C(W.carrier, W'.carrier)).comp W.inEnd = W'.inEnd :=
    ContinuousMap.ext fun x => hin (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk])
  have h₂ : (⟨ψ, ψ.continuous⟩ : C(W.carrier, W'.carrier)).comp W.outEnd = W'.outEnd :=
    ContinuousMap.ext fun x => hout (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk])
  rintro _ ⟨c, rfl⟩
  refine ⟨singularCohomologyB.map ℝ ℝ 1 ⟨ψ, ψ.continuous⟩ c, ?_⟩
  rw [LinearMap.prod_apply, LinearMap.prod_apply, ← h₁, ← h₂, singularCohomologyB.map_comp,
    singularCohomologyB.map_comp]
  rfl

/-- Equivalent bordisms determine the same relation between the cohomologies of their ends. -/
theorem boundaryRelation_eq_of_equiv {W W' : BordismB M N} (h : W.Equiv W') :
    Export.boundaryRelation W = Export.boundaryRelation W' :=
  le_antisymm (boundaryRelation_le_of_equiv h.symm) (boundaryRelation_le_of_equiv h)

/-- The **relation determined by a morphism** `f` from `M` to `N` of the oriented bordism
category: the pairs `(a, b)` of classes in the first real cohomology of `M` and of `N` which are
the restrictions to the two ends of one class of a bordism that represents `f`.  Every bordism
which represents `f` gives the same pairs.

See more: standard textbooks
Convention: as for `Export.boundaryRelation`, the dimension is free, and for surfaces homology classes are replaced by their Poincaré dual cohomology classes. -/
def boundaryRelation (f : M ⟶ N) :
    Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1 × singularCohomologyB ℝ N.carrier ℝ 1) :=
  Quotient.lift (s := BordismB.setoid M N) Export.boundaryRelation
    (fun _ _ h => boundaryRelation_eq_of_equiv h) f

end Published2.Bordism
