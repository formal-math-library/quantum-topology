import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.TangleGeneral.Continuous.Proofs.Model
import Canon.TangleGeneral.Continuous.Proofs.Simplex
import Canon.TangleGeneral.Labels.Proofs.Framed
import Canon.TangleGeneral.Labels.Proofs.LabelModel

/-!
# Labelled tangles as continuous families

Simplices of labelled tangles over extended simplices restrict to topological simplices as
continuous families of labelled members, and this restriction is a weak equivalence at every
level.  For one label over the base plane these are the framed tangles.

## Main definitions

* `TangleGeneral.Continuous.toLabelDiagram π`: the restriction.
* `TangleGeneral.Continuous.tangToDiagram k n`: the restriction of framed tangles.

## Main results

* `TangleGeneral.Continuous.isWeakEquivalence_toLabelDiagram`
* `TangleGeneral.Continuous.isWeakEquivalence_tangToDiagram`
-/

open CategoryTheory Opposite Simplicial HigherBord
open TangleGeneral.Labels (Labelled LabelledSimplex labelModel pathStart baseMap)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n))

/-- The restriction of labelled simplices to topological simplices at a level. -/
def labelRestrict (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    (Labelled (r := 0) (pathStart π)).obj K ⟶ (labelModel π).diagram.obj K where
  app L := ↾fun σ ↦ ⟨simplexMembers σ ∘ stdToExt,
    (isTangFamily_simplexMembers σ).comp ⟨_, continuous_stdToExt⟩⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun (σ : LabelledSimplex _ _ _) ↦
    Subtype.ext <| funext fun s ↦ by
      change simplexMembers (σ.spatial f.unop.toOrderHom) (stdToExt s) =
        simplexMembers σ (stdToExt (Canon.TopologicalSimplex.map f.unop s))
      rw [simplexMembers_spatial, stdToExt_map]
      rfl

/-- Labelled tangles restricted to continuous families, naturally in the intervals. -/
def toLabelDiagram : Labelled (r := 0) (pathStart π) ⟶ (labelModel π).diagram where
  app K := labelRestrict π K
  naturality _ _ g := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext <| funext fun s ↦
      congrFun (simplexMembers_reindex (fun i ↦ (g.unop i).toOrderHom) σ) (stdToExt s)

/-- Labelled tangles are weakly equivalent to the continuous families of labelled members at
every level. -/
theorem isWeakEquivalence_toLabelDiagram (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toLabelDiagram π).app K) := by
  let F := tangModel π fun i ↦ (K.unop i).len
  let e : (Labelled (r := 0) (pathStart π)).obj K ⟶ F.smooth :=
    { app := fun _ ↦ ↾fun σ ↦ ⟨simplexMembers σ, isTangFamily_simplexMembers σ,
        stableTuple σ.toPBordSimplex, rfl⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        Subtype.ext (simplexMembers_spatial f.unop.toOrderHom σ) }
  have : ∀ L, IsIso (e.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun _ _ h ↦ simplexMembers_injective (congrArg Subtype.val h),
      fun ⟨_, hv, hT⟩ ↦ (exists_simplexMembers_eq hv hT).imp fun _ h ↦ Subtype.ext h⟩
  have := NatIso.isIso_of_isIso_app e
  have h : labelRestrict π K = e ≫ F.restrict :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext rfl
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1 ?_
  change Canon.IsWeakEquivalence (labelRestrict π K)
  rw [h]
  exact (Canon.IsWeakEquivalence.of_isIso e).comp F.isWeakEquivalence_restrict

/-- Framed tangles restricted to continuous families with the one label over the base plane. -/
def tangToDiagram (k n : ℕ) : HigherTangle.Tang 0 k n ⟶ (labelModel (baseMap 0 k n)).diagram :=
  Labels.ofTang 0 k n ≫ toLabelDiagram (baseMap 0 k n)

/-- Framed tangles are weakly equivalent to the continuous families with one label at every
level. -/
theorem isWeakEquivalence_tangToDiagram (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((tangToDiagram k n).app K) :=
  (HigherCat.isWeakEquivalence_of_isIso ((Labels.tangIso 0 k n).app K).inv).comp
    (isWeakEquivalence_toLabelDiagram (baseMap 0 k n) K)

end TangleGeneral.Continuous
