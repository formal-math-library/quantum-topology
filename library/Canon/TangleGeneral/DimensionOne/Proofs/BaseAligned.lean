import Canon.TangleGeneral.DimensionOne.Proofs.BaseEquivalence
import Canon.TangleGeneral.DimensionOne.Proofs.UniversalFibre

/-!
# The base from the caps at chosen turns

Over one turn the configurations over an object are the maps out of the configurations constant at
the object.  So the base holds as soon as each component of turns has one, as an aligned one, at
which the configurations over each object with chosen caps on their boundary are either value.

## Main definitions

* `TangleGeneral.DimensionOne.atTurn`: configurations over an object with caps at one turn.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_components_atLabel`
* `TangleGeneral.DimensionOne.isWeakEquivalence_pairs_configurations_of_turns`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra HigherBord HigherTangle
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift)
open TangleGeneral.Local (Diagram)
open TangleGeneral.Glued
open TangleGeneral.Generation (regularCurves)

noncomputable section

namespace TangleGeneral.DimensionOne

section Label

variable {T Y B K E : SSet.{0}} {β : T ⊗ Y ⟶ B} {κ : K ⟶ B}

/-- The configurations with a cap at one label, among all of them. -/
abbrev atLabel (β : T ⊗ Y ⟶ B) (κ : K ⟶ B) (a : T _⦋0⦌) :
    capped (lift (SSet.const a) (𝟙 Y) ≫ β) κ ⟶ capped β κ :=
  pullback.map _ _ _ _ (lift (SSet.const a) (𝟙 Y)) (𝟙 K) (𝟙 B) (by simp) (by simp)

/-- Over one label of a product the configurations are the second factor. -/
theorem isWeakEquivalence_components_atLabel (P : Set (SSet.π₀ (capped β κ))) (v : Y ⟶ E)
    (a : T _⦋0⦌)
    (h : Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (atLabel β κ a) ⁻¹' P)).ι ≫ pullback.fst _ κ ≫ v)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (cappedAt (fst T Y) β κ a) ⁻¹' P)).ι ≫ pullback.fst _ κ ≫
        pullback.fst (fst T Y) (SSet.const (X := Δ[0]) a) ≫ snd T Y ≫ v) := by
  let g : Δ[0] ⟶ T := SSet.const a
  let l : Y ⟶ T ⊗ Y := lift (SSet.const a) (𝟙 Y)
  let ψ : pullback (fst T Y) g ⟶ Y := pullback.fst _ _ ≫ snd T Y
  have hψ : ψ ≫ l = pullback.fst (fst T Y) g := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [ψ, l])
    rw [Category.assoc, lift_fst, pullback.condition]
    simp [g]
  have : IsIso ψ := ⟨pullback.lift l (SSet.stdSimplex.isTerminalObj₀.from Y) (by simp [l, g]),
    pullback.hom_ext ((Category.assoc _ _ _).trans
        ((congrArg (ψ ≫ ·) (pullback.lift_fst _ _ _)).trans (hψ.trans (Category.id_comp _).symm)))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd T Y) (pullback.lift_fst _ _ _)).trans (lift_snd _ _))⟩
  let φ : pullback (pullback.fst (fst T Y) g ≫ β) κ ⟶ pullback (l ≫ β) κ :=
    pullback.map _ _ _ _ ψ (𝟙 K) (𝟙 B) (by rw [Category.comp_id, reassoc_of% hψ]) (by simp)
  have hφ : φ ≫ atLabel β κ a = cappedAt (fst T Y) β κ a := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc, hψ,
        pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)
  have e : SSet.mapπ₀ (cappedAt (fst T Y) β κ a) ⁻¹' P =
      SSet.mapπ₀ φ ⁻¹' (SSet.mapπ₀ (atLabel β κ a) ⁻¹' P) := by
    ext c
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    simp only [Set.mem_preimage, SSet.mapπ₀_mk, ← hφ, NatTrans.comp_app_apply]
  have := isIso_componentsLift φ (SSet.mapπ₀ (atLabel β κ a) ⁻¹' P)
  rw [e]
  have h' := (Canon.IsWeakEquivalence.of_isIso (componentsLift _
    ((componentsSubcomplex _ (SSet.mapπ₀ φ ⁻¹' (SSet.mapπ₀ (atLabel β κ a) ⁻¹' P))).ι ≫ φ)
      fun x ↦ by
        rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
        exact Canon.π₀_mk_mem_of_componentsSubcomplex _ x)).comp h
  convert h' using 1
  rw [Canon.componentsLift_ι_assoc, Category.assoc, pullback.lift_fst_assoc, Category.assoc]
  simp [ψ, g]

end Label

variable {k : ℕ} {C : HigherCat.NUpleSimplicialSpace.{0} (k + (0 + 1))}

/-- The configurations over an object with caps at one turn, among all configurations with caps. -/
abbrev atTurn {A L : Diagram (k + (0 + 1))} (i : A ⟶ L)
    (β : turns k ⊗ configurations k (Canon.InjectiveReplacement.obj C) ⟶
      mapSpace A (Canon.InjectiveReplacement.obj C)) (x : C.Obj) (a : (turns k) _⦋0⦌) :=
  atLabel (turns k ◁ pullback.fst _ (Pointed.constPoint _ C x) ≫ β :
      turns k ⊗ pointedConfigurations (timedEmpty (basePlanes k Bool)) x ⟶ _)
    (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) a

/-- **The base, from the caps at chosen turns.**  It is enough that for each object every component
of turns has one at which each value is a weak equivalence on the configurations over the object
with caps in the chosen components. -/
theorem isWeakEquivalence_pairs_configurations_of_turns (hS : HigherCat.IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) {A L : Diagram (k + (0 + 1))} (i : A ⟶ L) [Mono i]
    (vR : A ⋙ tensorRight (turns k) ⟶ (regularCurves k).toDiagram)
    {β : turns k ⊗ configurations k (Canon.InjectiveReplacement.obj C) ⟶
      mapSpace A (Canon.InjectiveReplacement.obj C)}
    (hv : configSection (markedSlices k) (Canon.InjectiveReplacement.obj C) ≫
        sectionSpaceι _ ≫ (ihom (turns k)).map β =
      mapSpace.precomp vR _ ≫ (Local.tensorMapIso A _ (turns k)).hom)
    (P : Set (SSet.π₀ (capped β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)))))
    (h : ∀ (x : C.Obj) (t : (turns k) _⦋0⦌), ∃ a, SSet.π₀.mk t = SSet.π₀.mk a ∧ ∀ b,
      Canon.IsWeakEquivalence ((componentsSubcomplex _
        (SSet.mapπ₀ (atTurn i β x a) ⁻¹' componentsOver i β x P)).ι ≫ pullback.fst _ _ ≫
          configToColours (timedEmpty (basePlanes k Bool)) x ≫
            colourValue (timedBoundary_timedEmpty (basePlanes k Bool)) x b)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (pairsSection i hv) ⁻¹'
        sectionClasses (pullback.fst β (mapSpace.precomp i _) ≫ fst _ _) P)).ι ≫
      pullback.fst _ _ ≫ mapSpace.precomp (regularAttachedPoint k)
        (Canon.InjectiveReplacement.obj C)) := by
  have hT := Local.isTarget_replacement hS hK
  have := Canon.mapSpace.fibration_precomp i
    (Canon.InjectiveReplacement.isInjectivelyFibrant hK)
  have hY := fun x ↦ fibration_of_rlp
    (rlp_configurations_values x hT (rlp_timedColours C x hS hK))
  refine isWeakEquivalence_pairs_configurations hS hK i vR hv P (fun x ↦ ?_) fun x ↦ ?_
  · have := hY x
    have := kanComplex_constFibre x hK (pointCellι k)
    exact rlp_universalFamily_fst_of_fibre (q := configValue x false) _ fun t ↦
      (h x t).imp fun a ha ↦ ⟨ha.1, isWeakEquivalence_components_atLabel _ _ a (ha.2 true)⟩
  · have := hY x
    have := kanComplex_constFibre x hK (pointCellι k)
    exact rlp_universalFamily_snd_of_fibre (p := configValue x true) _ fun t ↦
      (h x t).imp fun a ha ↦ ⟨ha.1, isWeakEquivalence_components_atLabel _ _ a (ha.2 false)⟩

end TangleGeneral.DimensionOne
