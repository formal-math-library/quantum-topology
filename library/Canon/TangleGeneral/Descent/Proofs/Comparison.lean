import Canon.TangleGeneral.Descent.Proofs.Reading
import Canon.TangleGeneral.DimensionOne.Proofs.PairsOverPoint
import Canon.TangleGeneral.Labels.Proofs.Excision.Levelwise
import Canon.TangleGeneral.Labels.Proofs.LabelTheories
import Canon.TangleGeneral.Slices.Proofs.RegularStrict
import Mathlib.Topology.Sets.Opens

/-!
# Theories with strict base as pointed maps

For a target with Kan levels the theories on labelled tangles with values in its injective
replacement which are the constant map at an object on the empty tangles are, up to a natural weak
equivalence, the pointed maps out of the labelled tangles.  On the open sets of a space over the
planes both are presheaves, and the comparison is a map of presheaves; so the theories are
excisive when the pointed maps out of the tangles with labels over the open pieces are.

## Main definitions

* `TangleGeneral.Descent.baseMap C x`: the constant map at `x` into the replacement.
* `TangleGeneral.Descent.theoriesPresheaf π c`: the theories over the open sets.
* `TangleGeneral.Descent.theoriesToPointed`: the comparison with pointed maps.
* `TangleGeneral.Descent.presheafToLabelTheories`: the comparison of presheaves.

## Main results

* `TangleGeneral.Descent.isWeakEquivalence_theoriesToPointed`, `theoriesToPointed_naturality`.
* `TangleGeneral.Descent.isExcisive_theoriesPresheaf`: excision passes to the theories, by
  `TangleGeneral.Labels.IsExcisive.of_levelwise`.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat TopologicalSpace HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherTangle TangleGeneral.Labels TangleGeneral.Local
open TangleGeneral.DimensionOne (constFibre constFibreι constFibreMap toPointedMapSpace)
open TangleGeneral.Pointed (constPoint)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable {r e n : ℕ}

section Base

variable {N : ℕ} (C : NUpleSimplicialSpace.{0} N) (x : C.Obj)

/-- The constant map at `x` from the empty tangles to the replacement of the target: the map
whose point of the mapping space is the constant one. -/
def baseMap : HigherBord.IntN N ⟶ Canon.InjectiveReplacement.obj C :=
  (mapSpace.ofHom_surjective
    ((HigherCat.Bridge.coherentNatIso (HigherBord.IntN N) C).hom.app _
      (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt (HigherBord.IntN N) x)))).choose

/-- Its point is the constant one. -/
theorem const_ofHom_baseMap :
    SSet.const (X := Δ[0]) (mapSpace.ofHom (baseMap C x)) =
      constPoint (HigherBord.IntN N) C x :=
  congrArg SSet.const (mapSpace.ofHom_surjective _).choose_spec

end Base

section Theories

variable (C : NUpleSimplicialSpace.{0} (e + n)) (x : C.Obj)
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (π : C(X, Planes r e n)) {π' : C(Y, Planes r e n)}

/-- The theories with strict base at `x` are the maps constant at `x` on the empty tangles. -/
def theoriesIsoConstFibre :
    theories (baseMap C x) π ≅ constFibre (emptyLabelled (pathStart π)) x :=
  pullback.congrHom rfl (const_ofHom_baseMap C x)

/-- The comparison of theories with strict base with pointed maps. -/
def theoriesToPointed : theories (baseMap C x) π ⟶
    pointedMapSpace (emptyLabelled (pathStart π)) C x :=
  (theoriesIsoConstFibre C x π).hom ≫ toPointedMapSpace x (emptyLabelled (pathStart π))

/-- **Theories with strict base are the pointed maps up to weak equivalence.** -/
theorem isWeakEquivalence_theoriesToPointed (hC : ∀ d, SSet.KanComplex (C.obj d)) :
    HigherCat.IsWeakEquivalence (theoriesToPointed C x π) :=
  (HigherCat.isWeakEquivalence_of_isIso _).comp
    (DimensionOne.isWeakEquivalence_toPointedMapSpace x hC _)

variable {π} in
/-- **The comparison is natural in the space over the planes.** -/
theorem theoriesToPointed_naturality (f : C(X, Y)) (hf : ∀ z, π' (f z) = π z) :
    restrictTheories (baseMap C x) f hf ≫ theoriesToPointed C x π =
      theoriesToPointed C x π' ≫ restrictLabels (pathMap f hf) (fun _ ↦ rfl) C x := by
  have h : restrictTheories (baseMap C x) f hf ≫ (theoriesIsoConstFibre C x π).hom =
      (theoriesIsoConstFibre C x π').hom ≫
        constFibreMap (𝟙 _) (Labelled.map (pathMap f hf) fun _ ↦ rfl)
          ((emptyLabelled_map _ _).trans (Category.id_comp _).symm) x := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    have e {Y' : Type} [TopologicalSpace Y'] (π₁ : C(Y', Planes r e n)) :
        (theoriesIsoConstFibre C x π₁).hom ≫ constFibreι (emptyLabelled (pathStart π₁)) x =
          theoriesι (baseMap C x) π₁ :=
      (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    refine (Category.assoc _ _ _).trans ((congrArg (restrictTheories _ f hf ≫ ·) (e π)).trans
      ((restrictTheories_ι _ f hf).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
    exact ((congrArg (_ ≫ ·) (DimensionOne.constFibreMap_ι _ _ _ x)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (e π')))).symm
  rw [theoriesToPointed, ← Category.assoc, h, Category.assoc,
    DimensionOne.constFibreMap_toPointedMapSpace, ← Category.assoc]
  rfl

/-- Restriction along the identity keeps a theory. -/
theorem restrictTheories_id {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z) :
    restrictTheories c (ContinuousMap.id X) (fun _ ↦ rfl : ∀ z, π z = π z) =
      𝟙 (theories c π) := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (restrictTheories_ι c _ _).trans (((congrArg (theoriesι c π ≫ ·) ?_).trans
    (Category.comp_id _)).trans (Category.id_comp _).symm)
  rw [← Canon.mapSpace.precomp_id, ← Labelled.map_id]
  rfl

/-- Restrictions of theories compose. -/
theorem restrictTheories_comp {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
    {W : Type} [TopologicalSpace W] {π'' : C(W, Planes r e n)} (f : C(X, Y))
    (hf : ∀ z, π' (f z) = π z) (g : C(Y, W)) (hg : ∀ z, π'' (g z) = π' z) :
    restrictTheories c g hg ≫ restrictTheories c f hf =
      restrictTheories c (g.comp f) fun z ↦ (hg _).trans (hf z) := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc]
  refine ((congrArg (restrictTheories c g hg ≫ ·) (restrictTheories_ι c f hf)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (restrictTheories_ι c g hg)))).trans ?_
  rw [Category.assoc, ← Canon.mapSpace.precomp_comp]
  refine Eq.trans ?_ (restrictTheories_ι c _ _).symm
  exact congrArg (theoriesι c π'' ≫ mapSpace.precomp · Z)
    (Labelled.map_comp_map (pathMap f hf) (fun _ ↦ rfl) (pathMap g hg) fun _ ↦ rfl)

variable {π} in
/-- Restriction of theories along a monomorphism of tangles is a fibration. -/
theorem fibration_restrictTheories {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
    (hZ : Canon.IsInjectivelyFibrant Z) (f : C(X, Y)) (hf : ∀ z, π' (f z) = π z)
    [Mono (Labelled.map (a := pathStart π) (a' := pathStart π') (pathMap f hf) fun _ ↦ rfl)] :
    Fibration (restrictTheories c f hf) := by
  have := Canon.mapSpace.fibration_precomp
    (Labelled.map (a := pathStart π) (a' := pathStart π') (pathMap f hf) fun _ ↦ rfl) hZ
  refine HigherCat.fibration_of_isPullback (IsPullback.of_bot (v₂₁ := pullback.snd _ _)
    (v₂₂ := mapSpace.precomp (emptyLabelled (pathStart π)) Z) ?_
    (restrictTheories_ι c f hf).symm
    (IsPullback.of_hasPullback _ _))
  rw [show restrictTheories c f hf ≫ pullback.snd _ _ = pullback.snd _ _ from
      (pullback.lift_snd _ _ _).trans (Category.comp_id _), ← Canon.mapSpace.precomp_comp,
    show emptyLabelled (pathStart π) ≫ Labelled.map (a' := pathStart π') (pathMap f hf)
      (fun _ ↦ rfl) = emptyLabelled (pathStart π') from emptyLabelled_map _ _]
  exact IsPullback.of_hasPullback _ _

/-- The theories with values in an injectively fibrant diagram form a Kan complex. -/
theorem kanComplex_theories {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
    (hZ : Canon.IsInjectivelyFibrant Z) : SSet.KanComplex (theories c π) :=
  have := Canon.mapSpace.fibration_precomp (emptyLabelled (pathStart π)) hZ
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : Fibration (pullback.snd (mapSpace.precomp (emptyLabelled (pathStart π)) Z)
      (SSet.const (X := Δ[0]) (mapSpace.ofHom c))) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  isFibrant_of_fibration (pullback.snd (mapSpace.precomp (emptyLabelled (pathStart π)) Z)
    (SSet.const (X := Δ[0]) (mapSpace.ofHom c)))

/-- The theories on the open sets of a space over the planes, with restriction. -/
def theoriesPresheaf {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z) :
    (Opens X)ᵒᵖ ⥤ SSet.{0} where
  obj U := theories c (π.restrict (U.unop : Set X))
  map h := restrictTheories c ⟨Set.inclusion h.unop.le, continuous_inclusion h.unop.le⟩
    fun _ ↦ rfl
  map_id U := restrictTheories_id (π.restrict (U.unop : Set X)) c
  map_comp {U V W} h h' := (restrictTheories_comp (π.restrict (W.unop : Set X)) c
    (π' := π.restrict (V.unop : Set X)) (π'' := π.restrict (U.unop : Set X))
    ⟨Set.inclusion h'.unop.le, continuous_inclusion h'.unop.le⟩ (fun _ ↦ rfl)
    ⟨Set.inclusion h.unop.le, continuous_inclusion h.unop.le⟩ fun _ ↦ rfl).symm

/-- The labels over a smaller open set are a part of those over a larger one. -/
theorem mono_map_inclusion {U V : Set X} (h : U ⊆ V) :
    Mono (Labelled.map (a := pathStart (π.restrict U)) (a' := pathStart (π.restrict V))
      (pathMap ⟨Set.inclusion h, continuous_inclusion h⟩ fun _ ↦ rfl) fun _ ↦ rfl) :=
  have := isIso_toPathLabelSub π U
  have : Mono (Labelled.map (a := pathStart (π.restrict U)) (a' := pathStart (π.restrict V))
      (pathMap ⟨Set.inclusion h, continuous_inclusion h⟩ fun _ ↦ rfl) (fun _ ↦ rfl) ≫
        toPathLabelSub π V) := by
    rw [toPathLabelSub_inclusion π h]
    infer_instance
  mono_of_mono _ (toPathLabelSub π V)

end Theories

section LabelTheories

variable {C : NUpleSimplicialSpace.{0} (e + n)} (x : C.Obj) {X : Type} [TopologicalSpace X]
  (π : C(X, Planes 0 e n))

/-- The empty tangles labelled over an open set are those among the tangles with labels there. -/
theorem emptyLabelled_toPathLabelSub (U : Opens X) :
    emptyLabelled (pathStart (π.restrict (U : Set X))) ≫ toPathLabelSub π (U : Set X) =
      emptyIn π U :=
  (cancel_mono (openSub π U).ι).1 ((Category.assoc _ _ _).trans
    (emptyLabelled_map (pathMap (π := π.restrict (U : Set X)) (π' := π) ⟨Subtype.val,
      continuous_subtype_val⟩ fun _ ↦ rfl) fun _ ↦ rfl))

variable (C) in
/-- Pointed maps out of the tangles labelled over an open set, as maps out of those with labels
there. -/
def toOpenSub (U : Opens X) :
    pointedMapSpace (emptyLabelled (pathStart (π.restrict (U : Set X)))) C x ⟶
      pointedMapSpace (emptyIn π U) C x :=
  haveI := isIso_toPathLabelSub π (U : Set X)
  pointedPrecomp (inv (toPathLabelSub π (U : Set X)))
    ((IsIso.comp_inv_eq _).2 (emptyLabelled_toPathLabelSub π U).symm) C x

variable (C) in
/-- **The comparison of presheaves**: theories over open sets with pointed maps out of the
tangles with labels there. -/
def presheafToLabelTheories : theoriesPresheaf π (baseMap C x) ⟶ labelTheories π C x where
  app U := theoriesToPointed C x (π.restrict (U.unop : Set X)) ≫ toOpenSub C x π U.unop
  naturality U V h := by
    have := isIso_toPathLabelSub π (U.unop : Set X)
    have := isIso_toPathLabelSub π (V.unop : Set X)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (theoriesToPointed_naturality C x (π := π.restrict (V.unop : Set X))
        (π' := π.restrict (U.unop : Set X))
        ⟨Set.inclusion h.unop.le, continuous_inclusion h.unop.le⟩ fun _ ↦ rfl))).trans
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
    refine congrArg (theoriesToPointed C x (π.restrict (U.unop : Set X)) ≫ ·) ?_
    refine (pointedPrecomp_comp _ _ _ _ C x).trans
      (Eq.trans ?_ (pointedPrecomp_comp _ _ (emptyIn_homOfLE π h.unop.le) _ C x).symm)
    congr 1
    rw [IsIso.eq_comp_inv, Category.assoc, IsIso.inv_comp_eq]
    exact toPathLabelSub_inclusion π h.unop.le

/-- The comparison of presheaves is a weak equivalence on every open set. -/
theorem isWeakEquivalence_presheafToLabelTheories (hC : ∀ d, SSet.KanComplex (C.obj d))
    (U : (Opens X)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((presheafToLabelTheories C x π).app U) :=
  have := isIso_toPathLabelSub π (U.unop : Set X)
  (isWeakEquivalence_theoriesToPointed C x _ hC).comp
    (isWeakEquivalence_pointedPrecomp _ _ hC (HigherCat.Bridge.isWeakEquivalence_precomp
      (fun K ↦ isWeakEquivalence_of_isIso ((inv (toPathLabelSub π (U.unop : Set X))).app K)) hC) x)

/-- **The theories are excisive** when the pointed maps out of the tangles with labels over the
open pieces are. -/
theorem isExcisive_theoriesPresheaf (hC : ∀ d, SSet.KanComplex (C.obj d))
    (h : IsExcisive (labelTheories π C x)) :
    IsExcisive (theoriesPresheaf π (baseMap C x)) :=
  h.of_levelwise (presheafToLabelTheories C x π)
    (fun U ↦ isWeakEquivalence_presheafToLabelTheories x π hC (op U))
    (fun _ ↦ kanComplex_theories _ _ (Canon.InjectiveReplacement.isInjectivelyFibrant hC))
    fun hUV ↦
      have := mono_map_inclusion π hUV
      fibration_restrictTheories _ (Canon.InjectiveReplacement.isInjectivelyFibrant hC) _ _

end LabelTheories

end TangleGeneral.Descent
