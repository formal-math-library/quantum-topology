import Canon.Bridge.Proofs.HigherCat.Tower.Cocone
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Sets.Opens
import Mathlib.Algebra.Order.SuccPred.PartialSups
import Mathlib.Order.PartialSups

/-!
# Descent along a cover closed under intersection

A presheaf of Kan complexes on the open sets of a space is excisive when its restrictions are Kan
fibrations, it sends two open sets to the fibre product over their intersection and an increasing
sequence to its limit, up to weak equivalence. A map of excisive presheaves that is a weak
equivalence on the members of an open cover closed under intersection is one on every finite
union of them, hence, for a Lindelöf space, on the whole space.

## Main definitions

* `TangleGeneral.Labels.IsExcisive F`: excisive presheaves.

## Main results

* `TangleGeneral.Labels.isWeakEquivalence_of_towers`: limits of towers of Kan fibrations.
* `TangleGeneral.Labels.isWeakEquivalence_app_top_of_cover`: the descent.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra TopologicalSpace
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Labels

/-- A map of towers of Kan fibrations that is a weak equivalence at every stage induces a weak
equivalence of the limits. -/
theorem isWeakEquivalence_of_towers {Y Y' : ℕᵒᵖ ⥤ SSet.{0}}
    (hY : ∀ m, SSet.KanComplex (Y.obj m))
    (hp : ∀ m : ℕ, Fibration (Y.map (homOfLE (Nat.le_succ m)).op))
    (hY' : ∀ m, SSet.KanComplex (Y'.obj m))
    (hp' : ∀ m : ℕ, Fibration (Y'.map (homOfLE (Nat.le_succ m)).op)) (g : Y ⟶ Y')
    (hg : ∀ m, HigherCat.IsWeakEquivalence (g.app m)) {c : Cone Y} (hc : IsLimit c) {c' : Cone Y'}
    (hc' : IsLimit c') (f : c.pt ⟶ c'.pt) (hf : ∀ m, f ≫ c'.π.app m = c.π.app m ≫ g.app m) :
    HigherCat.IsWeakEquivalence f := by
  have := Canon.mapSpace.isIso_coneMap hc
  have := Canon.mapSpace.isIso_coneMap hc'
  refine (HigherCat.isWeakEquivalence_of_isIso (Canon.mapSpace.coneMap c')).of_comp_right ?_
  have e := Canon.mapSpace.comp_coneMap (c := (Cone.postcompose g).obj c) (c' := c') f hf
  rw [e, ← Canon.mapSpace.coneMap_postcomp]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (fun m ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hg m))
      (Canon.isInjectivelyFibrant_of_fibrations hY hp)
      (Canon.isInjectivelyFibrant_of_fibrations hY' hp') _))

variable {X : Type} [TopologicalSpace X]

/-- An increasing sequence of open sets, as a functor to the category of open sets. -/
abbrev openSequence {U : ℕ → Opens X} (hU : Monotone U) : ℕ ⥤ Opens X :=
  hU.functor

/-- The cone of restrictions from the union of an increasing sequence. -/
@[simps]
def restrictionCone (F : (Opens X)ᵒᵖ ⥤ SSet.{0}) {U : ℕ → Opens X} (hU : Monotone U) :
    Cone ((openSequence hU).op ⋙ F) where
  pt := F.obj (op (⨆ m, U m))
  π :=
    { app := fun m ↦ F.map (homOfLE (le_iSup U m.unop)).op
      naturality := fun m m' f ↦ by
        refine (Category.id_comp _).trans ((congrArg F.map (Subsingleton.elim _ _)).trans
          (F.map_comp _ _)) }

/-- The map of restrictions from the union of two open sets to the fibre product over their
intersection. -/
def restrictionPair (F : (Opens X)ᵒᵖ ⥤ SSet.{0}) (U V : Opens X) :
    F.obj (op (U ⊔ V)) ⟶ pullback (F.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
      (F.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) :=
  pullback.lift (F.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
    (F.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op) (by rw [← F.map_comp, ← F.map_comp]; rfl)

/-- The map of restrictions from the union of an increasing sequence to the limit of its terms. -/
def restrictionLimit (F : (Opens X)ᵒᵖ ⥤ SSet.{0}) {U : ℕ → Opens X} (hU : Monotone U) :
    F.obj (op (⨆ m, U m)) ⟶ limit ((openSequence hU).op ⋙ F) :=
  limit.lift _ (restrictionCone F hU)

/-- A presheaf of simplicial sets on open sets is excisive: its values are Kan complexes, its
restrictions are Kan fibrations, and it turns the union of two open sets into the fibre product
over their intersection and that of an increasing sequence into the limit, up to weak
equivalence. -/
structure IsExcisive (F : (Opens X)ᵒᵖ ⥤ SSet.{0}) : Prop where
  /-- The values are Kan complexes. -/
  kanComplex : ∀ U, SSet.KanComplex (F.obj (op U))
  /-- The restrictions are Kan fibrations. -/
  fibration : ∀ {U V : Opens X} (h : U ≤ V), Fibration (F.map (homOfLE h).op)
  /-- Two open sets give a fibre product. -/
  sup : ∀ U V : Opens X, HigherCat.IsWeakEquivalence (restrictionPair F U V)
  /-- An increasing sequence gives a limit. -/
  iSup : ∀ {U : ℕ → Opens X} (hU : Monotone U),
    HigherCat.IsWeakEquivalence (restrictionLimit F hU)

variable {F G : (Opens X)ᵒᵖ ⥤ SSet.{0}} (η : F ⟶ G)

/-- Restriction to two open sets is natural. -/
theorem restrictionPair_naturality (U V : Opens X) :
    η.app (op (U ⊔ V)) ≫ restrictionPair G U V =
      restrictionPair F U V ≫ pullback.map _ _ _ _ (η.app (op U)) (η.app (op V))
        (η.app (op (U ⊓ V))) (η.naturality (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
        (η.naturality (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) :=
  pullback.hom_ext
    (((Category.assoc _ _ _).trans (congrArg (η.app _ ≫ ·) (pullback.lift_fst _ _ _))).trans
      ((η.naturality _).symm.trans (((Category.assoc _ _ _).trans
        ((congrArg (restrictionPair F U V ≫ ·) (pullback.lift_fst _ _ _)).trans
          (pullback.lift_fst_assoc _ _ _ _))).symm)))
    (((Category.assoc _ _ _).trans (congrArg (η.app _ ≫ ·) (pullback.lift_snd _ _ _))).trans
      ((η.naturality _).symm.trans (((Category.assoc _ _ _).trans
        ((congrArg (restrictionPair F U V ≫ ·) (pullback.lift_snd _ _ _)).trans
          (pullback.lift_snd_assoc _ _ _ _))).symm)))

/-- Restriction to an increasing sequence is natural. -/
theorem restrictionLimit_naturality {U : ℕ → Opens X} (hU : Monotone U) :
    η.app (op (⨆ m, U m)) ≫ restrictionLimit G hU =
      restrictionLimit F hU ≫ limMap (Functor.whiskerLeft (openSequence hU).op η) :=
  limit.hom_ext fun m ↦ by
    have w := (congrArg (η.app (op (⨆ m, U m)) ≫ ·) (limit.lift_π (restrictionCone G hU) m)).trans
      (η.naturality (homOfLE (le_iSup U m.unop)).op).symm
    refine ((Category.assoc _ _ _).trans w).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (restrictionLimit F hU ≫ ·) (limMap_π _ m)).symm
    exact (limit.lift_π_assoc (restrictionCone F hU) m _).symm

/-- A map of excisive presheaves that is a weak equivalence on two open sets and on their
intersection is one on their union. -/
theorem isWeakEquivalence_app_sup (hF : IsExcisive F) (hG : IsExcisive G) {U V : Opens X}
    (hU : HigherCat.IsWeakEquivalence (η.app (op U)))
    (hV : HigherCat.IsWeakEquivalence (η.app (op V)))
    (hUV : HigherCat.IsWeakEquivalence (η.app (op (U ⊓ V)))) :
    HigherCat.IsWeakEquivalence (η.app (op (U ⊔ V))) := by
  have := hF.kanComplex V
  have := hG.kanComplex V
  have := hF.kanComplex (U ⊓ V)
  have := hG.kanComplex (U ⊓ V)
  have := hF.fibration (inf_le_left : U ⊓ V ≤ U)
  have := hG.fibration (inf_le_left : U ⊓ V ≤ U)
  refine (hG.sup U V).of_comp_right ?_
  rw [restrictionPair_naturality η U V]
  exact (hF.sup U V).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.pullback_map _ _
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hU)
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hV)
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hUV)))

/-- A map of excisive presheaves that is a weak equivalence on the members of an increasing
sequence is one on their union. -/
theorem isWeakEquivalence_app_iSup (hF : IsExcisive F) (hG : IsExcisive G) {U : ℕ → Opens X}
    (hU : Monotone U) (h : ∀ m, HigherCat.IsWeakEquivalence (η.app (op (U m)))) :
    HigherCat.IsWeakEquivalence (η.app (op (⨆ m, U m))) := by
  refine (hG.iSup hU).of_comp_right ?_
  rw [restrictionLimit_naturality η hU]
  exact (hF.iSup hU).comp (isWeakEquivalence_of_towers (fun _ ↦ hF.kanComplex _)
    (fun m ↦ hF.fibration (hU (Nat.le_succ m))) (fun _ ↦ hG.kanComplex _)
    (fun m ↦ hG.fibration (hU (Nat.le_succ m))) _ (fun m ↦ h m.unop) (limit.isLimit _)
    (limit.isLimit _) _ fun m ↦ limMap_π _ m)

variable {ι : Type*} {W : ι → Opens X}

/-- A map of excisive presheaves that is a weak equivalence on a family of open sets closed under
intersection is one on all its finite unions. -/
theorem isWeakEquivalence_app_partialSups (hF : IsExcisive F) (hG : IsExcisive G)
    (hinter : ∀ i j, ∃ k, W i ⊓ W j = W k)
    (hW : ∀ i, HigherCat.IsWeakEquivalence (η.app (op (W i))))
    (s : ℕ → ι) (m : ℕ) :
    HigherCat.IsWeakEquivalence (η.app (op (partialSups (W ∘ s) m))) := by
  induction m generalizing s with
  | zero =>
    rw [partialSups_zero]
    exact hW _
  | succ m ih =>
    rw [partialSups_add_one]
    refine isWeakEquivalence_app_sup η hF hG (ih s) (hW _) ?_
    choose k hk using fun j ↦ hinter (s j) (s (m + 1))
    have e : ∀ i, partialSups (W ∘ s) i ⊓ (W ∘ s) (m + 1) = partialSups (W ∘ k) i := by
      intro i
      induction i with
      | zero =>
        rw [partialSups_zero, partialSups_zero]
        exact hk 0
      | succ i ihi =>
        rw [partialSups_add_one, partialSups_add_one, inf_sup_right, ihi]
        exact congrArg (_ ⊔ ·) (hk (i + 1))
    rw [e]
    exact ih k

/-- **Descent.** A map of excisive presheaves on a Lindelöf space that is a weak equivalence on
the members of an open cover closed under intersection is one on the whole space. -/
theorem isWeakEquivalence_app_top_of_cover [LindelofSpace X] [Nonempty ι] (hF : IsExcisive F)
    (hG : IsExcisive G) (hcover : ∀ z, ∃ i, z ∈ W i) (hinter : ∀ i j, ∃ k, W i ⊓ W j = W k)
    (hW : ∀ i, HigherCat.IsWeakEquivalence (η.app (op (W i)))) :
    HigherCat.IsWeakEquivalence (η.app (op ⊤)) := by
  obtain ⟨s, hs⟩ := (isLindelof_univ (X := X)).indexed_countable_subcover
    (fun i ↦ (W i : Set X)) (fun i ↦ (W i).2) fun z _ ↦ Set.mem_iUnion.2 (hcover z)
  have htop : (⨆ m, partialSups (W ∘ s) m) = ⊤ :=
    top_le_iff.1 fun z _ ↦ by
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hs (Set.mem_univ z))
      exact Opens.mem_iSup.2 ⟨m, le_partialSups (W ∘ s) m hm⟩
  rw [← htop]
  exact isWeakEquivalence_app_iSup η hF hG (partialSups (W ∘ s)).monotone
    (isWeakEquivalence_app_partialSups η hF hG hinter hW s)

end TangleGeneral.Labels
