import Canon.TangleGeneral.Descent.Proofs.Restriction
import Canon.TangleGeneral.Glued.Proofs.SectionsCover
import Mathlib.Topology.Sets.Opens

/-!
# The presheaf of sections of values

The sections over the singular simplices of open sets of a space over the planes of the theories
over simplices form a presheaf, since restriction of sections along maps over the planes is
functorial.

## Main definitions

* `TangleGeneral.Descent.valueSections c π`: the presheaf of sections on open sets.

## Main results

* `TangleGeneral.Descent.restrictSections_comp`: restriction along composable maps.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open TopologicalSpace HigherTangle TangleGeneral.Labels TangleGeneral.Local
open TangleGeneral.Glued (sectionSpace sectionSpaceι sectionSpaceRestrict sectionSpaceRestrict_ι
  sectionSpaceRestrict_comp mono_sectionSpaceι_map)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable {r e n : ℕ} {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  {π : C(X, Planes r e n)} {π' : C(Y, Planes r e n)} {π'' : C(W, Planes r e n)}

/-- Values carried along composable maps. -/
theorem valueMap_comp (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) (g : C(Y, W))
    (hg : ∀ y, π'' (g y) = π' y) :
    valueMap c f hf ≫ valueMap c g hg =
      valueMap c (g.comp f) fun x ↦ (hg (f x)).trans (hf x) := by
  refine pullback.hom_ext ?_ ?_
  · simp only [valueMap, pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id]
  · simp only [valueMap, pullback.map, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, ← Functor.map_comp]
    rfl

/-- Restriction along the identity. -/
theorem restrictSections_id (f : C(X, X)) (hf : ∀ x, π (f x) = π x)
    (h : f = ContinuousMap.id X) : restrictSections c f hf = 𝟙 _ := by
  subst h
  have := mono_sectionSpaceι_map (isPullback_valueMap c (ContinuousMap.id X) hf)
  refine (cancel_mono (sectionSpaceι _ ≫ (ihom (singularSpace X)).map
    (valueMap c (ContinuousMap.id X) hf))).1 ?_
  have e : valueMap c (ContinuousMap.id X) hf = 𝟙 (valueSpace c π) :=
    pullback.hom_ext (by simp [valueMap]) (by simp [valueMap])
  rw [restrictSections, sectionSpaceRestrict_ι, TopCat.ofHom_id, CategoryTheory.Functor.map_id,
    MonoidalClosed.pre_id, e, CategoryTheory.Functor.map_id, NatTrans.id_app]
  simp

/-- Restriction along composable maps. -/
theorem restrictSections_comp (f : C(X, Y)) (hf : ∀ x, π' (f x) = π x) (g : C(Y, W))
    (hg : ∀ y, π'' (g y) = π' y) :
    restrictSections c g hg ≫ restrictSections c f hf =
      restrictSections c (g.comp f) fun x ↦ (hg (f x)).trans (hf x) :=
  sectionSpaceRestrict_comp _ _ _ (Functor.map_comp _ _ _).symm (valueMap_comp c f hf g hg)

/-- The inclusion of an open set in a larger one. -/
abbrev openIncl {U V : Opens X} (h : U ≤ V) : C((U : Set X), (V : Set X)) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

/-- **The presheaf of sections** over the singular simplices of open sets of the values. -/
def valueSections (π : C(X, Planes r e n)) : (Opens X)ᵒᵖ ⥤ SSet.{0} where
  obj U := sectionSpace (pullback.snd (proj r c) (singPlanes (π.restrict (U.unop : Set X))))
  map h := restrictSections c (openIncl h.unop.le) fun _ ↦ rfl
  map_id _ := restrictSections_id c _ _ rfl
  map_comp h h' := (restrictSections_comp c (openIncl h'.unop.le) (fun _ ↦ rfl)
    (openIncl h.unop.le) fun _ ↦ rfl).symm

end TangleGeneral.Descent
