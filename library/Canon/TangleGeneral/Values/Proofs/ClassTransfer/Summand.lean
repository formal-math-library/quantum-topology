import Canon.TangleGeneral.Values.Proofs.Adjoin.Cells
import Canon.TangleGeneral.Values.Proofs.ClassTransfer.Bridge

/-!
# The chosen components along a summand

Along a map of planes with a left inverse universal caps are kept and detected.  The inclusion of
an injectively fibrant diagram with an object into the model of its `Γ`-object has a left inverse,
so the universal caps of a plane complete in both directions are those which go to universal caps
of the symmetric monoidal target.

## Main results

* `TangleGeneral.Values.preimage_postcomp_capClasses`: along a map with a left inverse.
* `TangleGeneral.Values.exists_retraction_adjoinedModelMap`
* `TangleGeneral.Values.capClasses_eq_preimage_adjointableCapClasses`: when every morphism of the
  plane is adjointable, its universal caps are those which go to caps on adjointable morphisms.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

section Retraction

variable {Y Y' : Local.Diagram 2} {hY : IsPlane Y} (hY' : IsPlane Y') {φ : Y ⟶ Y'} {ψ : Y' ⟶ Y}

/-- A map out of a shape is recovered from its composite with a map with a left inverse. -/
theorem postcomp_postcomp_of_retraction (h : φ ≫ ψ = 𝟙 Y) {X : Local.Diagram 2}
    (y : (mapSpace X Y) _⦋0⦌) :
    (mapSpace.postcomp X ψ).app (op ⦋0⦌) ((mapSpace.postcomp X φ).app (op ⦋0⦌) y) = y :=
  (Category.assoc y φ ψ).trans ((congrArg (y ≫ ·) h).trans (Category.comp_id y))

/-- Universal caps are detected along a map with a left inverse. -/
theorem isUniversalCap_postcomp_iff (h : φ ≫ ψ = 𝟙 Y)
    {y : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y) _⦋0⦌} :
    IsUniversalCap hY' ((mapSpace.postcomp _ φ).app (op ⦋0⦌) y) ↔ IsUniversalCap hY y :=
  ⟨fun h' => postcomp_postcomp_of_retraction h y ▸ h'.postcomp ψ hY,
    fun h' => h'.postcomp φ hY'⟩

/-- Universal caps, on components, along a map with a left inverse. -/
theorem preimage_postcomp_capClasses (h : φ ≫ ψ = 𝟙 Y) :
    SSet.mapπ₀ (mapSpace.postcomp _ φ) ⁻¹' capClasses hY' = capClasses hY := by
  refine Set.ext fun c => ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [Set.mem_preimage, SSet.mapπ₀_mk, mk_mem_capClasses_iff, mk_mem_capClasses_iff,
    isUniversalCap_postcomp_iff hY' h]

end Retraction

section Model

/-- The replacement map at one label is a monomorphism. -/
instance {N : ℕ} (Y : NUpleSimplicialSpace.{0} N) : Mono (adjoinedModelUnit Y) :=
  have : ∀ k, Mono ((adjoinedModelUnit Y).app k) := fun k =>
    have : Mono (((Functor.curry.map (Canon.InjectiveReplacement.unit
        (Functor.uncurry.obj (adjoined Y)))).app (1 : ℕ)).app k) :=
      inferInstanceAs (Mono ((Canon.InjectiveReplacement.unit
        (Functor.uncurry.obj (adjoined Y))).app (((1 : ℕ) : SegalGamma), k)))
    mono_comp (((Functor.currying.unitIso.hom.app (adjoined Y)).app (1 : ℕ)).app k)
      (((Functor.curry.map (Canon.InjectiveReplacement.unit
        (Functor.uncurry.obj (adjoined Y)))).app (1 : ℕ)).app k)
  NatTrans.mono_of_mono_app _

/-- **The inclusion into the model has a left inverse.** -/
theorem exists_retraction_adjoinedModelMap {N : ℕ} {Y : NUpleSimplicialSpace.{0} N}
    (hF : Canon.IsInjectivelyFibrant Y) (x : Y.Obj) :
    ∃ ψ : adjoinedModel Y ⟶ Y, adjoinedModelMap Y ≫ ψ = 𝟙 Y := by
  obtain ⟨v, hv⟩ := hF (adjoinedModelUnit Y) inferInstance
    (fun k => (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_adjoinedModelUnit Y k))
    (adjoinedOut x)
  exact ⟨v, by rw [adjoinedModelMap, Category.assoc, hv, adjoinedIn_adjoinedOut]⟩

variable {Y : Local.Diagram 2} (hY : IsPlane Y) (hc : IsCompleteNFoldSegal Y)
  (x : NUpleSimplicialSpace.Obj Y)

/-- The universal caps of a plane complete in both directions are those which go to the universal
caps of the model. -/
theorem capClasses_eq_preimage_adjoinedModelMap :
    capClasses hY =
      SSet.mapπ₀ (mapSpace.postcomp _ (adjoinedModelMap Y)) ⁻¹'
        capClasses (isPlane_atLabels_model (isSymmetricMonoidalComplete_adjoined hc x)) := by
  obtain ⟨ψ, hψ⟩ := exists_retraction_adjoinedModelMap hY.fibrant x
  exact (preimage_postcomp_capClasses _ hψ).symm

/-- The component of the short edge on the top only depends on the component of the map. -/
theorem π₀_mk_capShortEdge_congr {Z : Local.Diagram 2}
    {y y' : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Z) _⦋0⦌}
    (e : SSet.π₀.mk y = SSet.π₀.mk y') :
    SSet.π₀.mk (edgeOf (NUpleSimplicialSpace.cells 1 Z) (capTop y) 0 1) =
      SSet.π₀.mk (edgeOf (NUpleSimplicialSpace.cells 1 Z) (capTop y') 0 1) := by
  let g : mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Z ⟶
      ((NUpleSimplicialSpace.cells 1 Z) _⦋1⦌) _⦋0⦌ :=
    faceEval (pairMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))
        (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))) ≫
      ((NUpleSimplicialSpace.cells 1 Z).map
        (SimplexCategory.mkOfLe (0 : Fin 3) ((0 : Fin 3) ⊔ 1) le_sup_left).op).app (op ⦋0⦌)
  have key : ∀ z, edgeOf (NUpleSimplicialSpace.cells 1 Z) (capTop z) 0 1 = g.app (op ⦋0⦌) z :=
    fun z => congrArg (fun t => (((NUpleSimplicialSpace.cells 1 Z).map
      (SimplexCategory.mkOfLe (0 : Fin 3) ((0 : Fin 3) ⊔ 1) le_sup_left).op).app
        (op ⦋0⦌)).app (op ⦋0⦌) t) (faceEval_app_zero _ _ z).symm
  rw [key, key, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, e]

/-- **Universal caps of a plane with adjointable morphisms.**  They are those which go to the
images of the universal caps on adjointable morphisms of the symmetric monoidal target. -/
theorem capClasses_eq_preimage_adjointableCapClasses
    (hadj : ∀ f, IsAdjointable (NUpleSimplicialSpace.cells 1 Y) f) :
    capClasses hY = SSet.mapπ₀ (mapSpace.postcomp _ (adjoinedModelMap Y)) ⁻¹'
      (SSet.mapπ₀ (shapeRestrict CobordismLow.Local.pairCorner
          (CobordismLow.Local.model (adjoined Y))) ''
        adjointableCapClasses (isSymmetricMonoidalComplete_adjoined hc x)) := by
  refine ((capClasses_eq_preimage_adjoinedModelMap hY hc x).trans (congrArg _
    (image_shapeRestrict_capClasses (isSymmetricMonoidalComplete_adjoined hc x)).symm)).trans
    (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨d, ⟨o, rfl, ho⟩, e⟩
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
    refine ⟨SSet.π₀.mk o, ⟨o, rfl, ho, ?_⟩, ?_⟩
    · exact ((hadj (edgeOf (NUpleSimplicialSpace.cells 1 Y) (capTop y) 0 1)).map
        (cellsMap 1 (adjoinedModelMap Y))).congr
          ((congrArg SSet.π₀.mk (IsPinned.mapPoint_edgeOf (cellsMap 1 (adjoinedModelMap Y))
            (capTop y) 0 1)).trans (π₀_mk_capShortEdge_congr e).symm)
    · exact (SSet.mapπ₀_mk _ o).trans e
  · rintro ⟨d, ⟨o, rfl, ho, -⟩, e⟩
    exact ⟨_, ⟨o, rfl, ho⟩, e⟩

end Model

end TangleGeneral.Values

end
