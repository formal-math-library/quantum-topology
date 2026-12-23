import Canon.TangleGeneral.DimensionOne.Proofs.BirthExtensions
import Canon.TangleGeneral.DimensionOne.Proofs.Curves
import Canon.TangleGeneral.DimensionOne.Proofs.UniversalSections

/-!
# Tangles of dimension one from universal configurations

Let every curve without horizontal points with a family of minima prescribe a section of capped
configurations `Q` over the turns `T` of the minima, let maxima and then births of pairs be
attached to the minima with parameters `S` over `T`, the signed turns, and let the boundary of a
birth be read from configurations over `S` with a maximum.  The universal configurations are those
of the components over `T` all of whose lifts to `S` extend.  If extensions are unique at one
point of each component over them, then evaluation at the origin is a weak equivalence as soon as
it is one on the pairs of a curve without horizontal points and minima whose configurations are
universal.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_evOrigin_of_universal`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open CartesianMonoidalCategory (lift toUnit)
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex IsInjectivelyFibrant)
open TangleGeneral.Local (Sub classesOver ExtendsOver toPairs)
open TangleGeneral.Generation (Marked regularCurves minimaCurves maximaCurves framedCurves
  regularCurves_le_minimaCurves minimaCurves_le_maximaCurves maximaCurves_le_framedCurves)
open TangleGeneral.Glued (sectionSpace sectionSpaceι sectionSpaceMap sectionSpaceMap_ι)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {S T Q : SSet.{0}}

variable {J : Type} [SmallCategory J] {Z V : J ⥤ SSet.{0}}

/-- The configurations of a family of sections, as a family of configurations. -/
abbrev sectionFamily {X : SSet.{0}} {π : Q ⟶ T} (q : X ⟶ sectionSpace π) : T ⊗ X ⟶ Q :=
  MonoidalClosed.uncurry (q ≫ sectionSpaceι π)

/-- The configurations of a family of sections lie over their labels. -/
theorem sectionFamily_comp {X : SSet.{0}} {π : Q ⟶ T} (q : X ⟶ sectionSpace π) :
    sectionFamily q ≫ π = CartesianMonoidalCategory.fst T X := by
  rw [sectionFamily, ← MonoidalClosed.uncurry_natural_right, Category.assoc, pullback.condition,
    ← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_fst]

/-- Families with every configuration in `P` are the families of sections through `P`. -/
theorem iInter_preimage_sectionFamily {X : SSet.{0}} {π : Q ⟶ T} (q : X ⟶ sectionSpace π)
    (P : Set (SSet.π₀ Q)) :
    ⋂ t : T _⦋0⦌, SSet.mapπ₀ (lift (SSet.const t) (𝟙 X) ≫ sectionFamily q) ⁻¹' P =
      SSet.mapπ₀ q ⁻¹' sectionClasses π P := by
  rw [sectionClasses, Set.preimage_iInter]
  refine Set.iInter_congr fun t ↦ ?_
  have e : lift (SSet.const t) (𝟙 X) ≫ sectionFamily q = q ≫ sectionValue π t := by
    rw [sectionFamily, ← Category.comp_id (q ≫ sectionSpaceι π),
      MonoidalClosed.uncurry_natural_left, ← Category.assoc,
      CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp, sectionValue, ← Category.assoc,
      CartesianMonoidalCategory.comp_lift, SSet.comp_const]
  ext c
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, e, SSet.mapπ₀_comp_apply]

/-- The configurations over `S` of maps out of the minima. -/
abbrev signedFamily {X : SSet.{0}} {π : Q ⟶ T} (f : S ⟶ T) (q : X ⟶ sectionSpace π)
    (γ : mapSpace V Z ⟶ X) : S ⊗ mapSpace V Z ⟶ pullback f π :=
  pullback.lift (CartesianMonoidalCategory.fst _ _) ((f ⊗ₘ γ) ≫ sectionFamily q)
    (by simp [sectionFamily_comp])

variable {k : ℕ}

/-- **Tangles of dimension one from universal configurations.** Minima are attached to the curves
without horizontal points along `i`, maxima to the minima along `iM`, births to the maxima along
`iD`, and forgetting the marks is local.  `q` gives the sections of capped configurations, `β`
the boundaries of their lifts to `S` and `φ` the boundary of a birth on these with a maximum. -/
theorem isWeakEquivalence_evOrigin_of_universal {C : NUpleSimplicialSpace.{0} (k + 1)}
    (hC : IsNUpleSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d))
    {A B A' B' R D : Local.Diagram (k + 1)} {v : A ⟶ (regularCurves k).toDiagram} {i : A ⟶ B}
    [Mono i] {cap : B ⟶ (minimaCurves k).toDiagram}
    (h : v ≫ Sub.homOfLE (regularCurves_le_minimaCurves k) = i ≫ cap)
    (hattach : Local.IsLocal (pushout.desc (Sub.homOfLE (regularCurves_le_minimaCurves k)) cap h))
    (hall : Local.IsLocal ((framedCurves k).ι ≫ Marked.forget k))
    [SSet.KanComplex S] [SSet.KanComplex Q] (f : S ⟶ T) [Fibration f] {π : Q ⟶ T}
    (q : (pullback (mapSpace.precomp v (Canon.InjectiveReplacement.obj C))
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) : SSet.{0}) ⟶ sectionSpace π)
    {b : A' ⋙ tensorRight S ⟶ (minimaCurves k).toDiagram} {iM : A' ⟶ B'} [Mono iM]
    {c : B' ⋙ tensorRight S ⟶ (maximaCurves k).toDiagram}
    (w₁ : b ≫ Sub.homOfLE (minimaCurves_le_maximaCurves k) =
      Functor.whiskerRight iM (tensorRight S) ≫ c)
    (he₁ : Local.IsLocal (pushout.desc (Sub.homOfLE (minimaCurves_le_maximaCurves k)) c w₁))
    {iD : R ⟶ D} [Mono iD] {ρ : R ⋙ tensorRight S ⟶ (maximaCurves k).toDiagram}
    {d : D ⋙ tensorRight S ⟶ (framedCurves k).toDiagram}
    (w₂ : ρ ≫ Sub.homOfLE (maximaCurves_le_framedCurves k) =
      Functor.whiskerRight iD (tensorRight S) ≫ d)
    (he₂ : Local.IsLocal (pushout.desc (Sub.homOfLE (maximaCurves_le_framedCurves k)) d w₂))
    {β : pullback f π ⟶ mapSpace A' (Canon.InjectiveReplacement.obj C)}
    (he : signedFamily f q (toPairs (Canon.InjectiveReplacement.obj C) h) ≫ β =
      mapSpace.tensorEquiv A' (Canon.InjectiveReplacement.obj C) S _
        (mapSpace.precomp b (Canon.InjectiveReplacement.obj C)))
    (φ : pullback β (mapSpace.precomp iM (Canon.InjectiveReplacement.obj C)) ⟶
      mapSpace R (Canon.InjectiveReplacement.obj C))
    (hφ : Canon.IsHomotopic ((mapSpace.tensorEquiv R (Canon.InjectiveReplacement.obj C) S _).symm
      (Values.configurationFiller w₁ _ he ≫ φ))
      (mapSpace.precomp ρ (Canon.InjectiveReplacement.obj C)))
    (haligned : ∀ c : (pullback f π : SSet.{0}) _⦋0⦌,
      SSet.mapπ₀ (pullback.snd f π) (SSet.π₀.mk c) ∈
          classesBelow (pullback.snd f π) (Set.range (SSet.mapπ₀ (pairFillers φ iD))) →
      ∃ a : (pullback f π : SSet.{0}) _⦋0⦌, SSet.π₀.mk c = SSet.π₀.mk a ∧
        HigherCat.IsWeakEquivalence
          (toUnit (pullback (pairFillers φ iD) (SSet.const (X := Δ[0]) a))))
    (hbase : Canon.IsWeakEquivalence ((componentsSubcomplex _ (SSet.mapπ₀ q ⁻¹' sectionClasses π
        (classesBelow (pullback.snd f π) (Set.range (SSet.mapπ₀ (pairFillers φ iD)))))).ι ≫
      pullback.fst _ _ ≫ mapSpace.precomp (regularAttachedPoint k)
        (Canon.InjectiveReplacement.obj C)))
    (x : C.Obj) : HigherCat.IsWeakEquivalence (evOrigin k 1 C x) := by
  have hT := Local.isTarget_replacement hC hK
  let Z := Canon.InjectiveReplacement.obj C
  let E : Set (SSet.π₀ (pullback f π : SSet.{0})) := Set.range (SSet.mapπ₀ (pairFillers φ iD))
  let χ := pullback.snd f π
  have := Canon.fibration_pullback_snd f π
  have : SSet.KanComplex (pullback f π : SSet.{0}) := isFibrant_of_fibration χ
  have hval := sectionFamily_comp q
  have he₁' : signedFamily f q (toPairs Z h) ≫ pullback.fst f π =
      CartesianMonoidalCategory.fst _ _ := pullback.lift_fst _ _ _
  have he₂' : signedFamily f q (toPairs Z h) ≫ χ = (f ⊗ₘ toPairs Z h) ≫ sectionFamily q :=
    pullback.lift_snd _ _ _
  have hU : universalMaps (signedFamily f q (toPairs Z h)) φ iD =
      SSet.mapπ₀ (toPairs Z h) ⁻¹' (SSet.mapπ₀ q ⁻¹' sectionClasses π (classesBelow χ E)) := by
    rw [← iInter_preimage_sectionFamily]
    exact sectionsThrough_eq_preimage hval he₁' he₂' E
  refine isWeakEquivalence_evOrigin_of_curves hC hK h hattach hall
    (SSet.mapπ₀ q ⁻¹' sectionClasses π (classesBelow χ E)) ?_ ?_ hbase x
  · rw [← hU, universalMaps, ← sectionsThrough_preimage_classesBelow hval he₁' he₂' E]
    exact extendsOver_birthPath (t := Sub.homOfLE (maximaCurves_le_framedCurves k)) w₁ w₂ _ he φ
      hT.fibrant (he₁ _ hT) (he₂ _ hT) hφ _ haligned
  · exact fun y ↦ hU ▸ mk_mem_classesOver_birthPath
      (t := Sub.homOfLE (maximaCurves_le_framedCurves k)) w₁ w₂ _ he φ hT.fibrant hφ y

end TangleGeneral.DimensionOne
