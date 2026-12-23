import Canon.TangleGeneral.Values.Proofs.Bridge.Cells
import Canon.TangleGeneral.Values.Proofs.Bridge.Summand

/-!
# Maps out of shapes into a summand

When the structure maps keep and reflect chosen components, a map out of a shape has all its
values in them as soon as its values at the vertices do.  So a shape and a smaller one with the
same vertices give a homotopy cartesian square of restrictions along a summand.

## Main results

* `TangleGeneral.Values.mem_valuesClasses_shape_iff`: it is decided at the vertices.
* `TangleGeneral.Values.isWeakEquivalence_gap_shape`: the cartesian square.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsLift)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {K : Fin N → SimplexCategory} {W : Local.Diagram N}
  {S : ∀ J, Set (SSet.π₀ (W.obj J))} {s t : Faces K}

/-- The structure maps keep and reflect the chosen components. -/
def ReflectsComponents (S : ∀ J, Set (SSet.π₀ (W.obj J))) : Prop :=
  ∀ ⦃J J' : (Fin N → SimplexCategory)ᵒᵖ⦄ (g : J ⟶ J') (c : SSet.π₀ (W.obj J)),
    SSet.mapπ₀ (W.map g) c ∈ S J' ↔ c ∈ S J

/-- Reflected components are stable. -/
theorem ReflectsComponents.isStable (hS : ReflectsComponents S) : IsStableComponents S :=
  fun _ _ g c hc => (hS g c).2 hc

/-- A map out of a shape has all its values in reflected components exactly when its values at
the vertices are in them. -/
theorem mem_valuesClasses_shape_iff (hW : Canon.IsInjectivelyFibrant W)
    (hS : ReflectsComponents S) (y : (mapSpace (shape s).toDiagram W) _⦋0⦌) :
    SSet.π₀.mk y ∈ valuesClasses S (shape s).toDiagram ↔
      ∀ (v : op K ⟶ op (zeroIndex N)) (h : labelledFace v ∈ s),
        SSet.π₀.mk (faceValue y v h) ∈ S (op (zeroIndex N)) := by
  rw [mk_mem_valuesClasses_iff hW]
  refine ⟨fun h v hv => h _ (⟨v, hv⟩, mapSpace.idSimplex (op ⦋0⦌)), fun h J z => ?_⟩
  obtain ⟨⟨f, hf⟩, p⟩ := z
  obtain rfl : p = mapSpace.idSimplex (op ⦋0⦌) :=
    SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  let a : J ⟶ op (zeroIndex N) :=
    Quiver.Hom.op (X := zeroIndex N) (Y := J.unop) fun i => SimplexCategory.const ⦋0⦌ (J.unop i) 0
  refine (hS a _).1 ?_
  rw [SSet.mapπ₀_mk]
  exact (map_faceValue y f a (h := hf)).symm ▸ h (f ≫ a) (s.lower (labelledFace_comp_le f a) hf)

/-- Shapes with the same vertices decide alike whether values lie in reflected components. -/
theorem valuesClasses_shape_iff (hW : Canon.IsInjectivelyFibrant W) (hS : ReflectsComponents S)
    (hst : s ≤ t) (hvert : ∀ v : op K ⟶ op (zeroIndex N), labelledFace v ∈ t → labelledFace v ∈ s)
    (c : SSet.π₀ (mapSpace (shape t).toDiagram W)) :
    c ∈ valuesClasses S (shape t).toDiagram ↔
      SSet.mapπ₀ (mapSpace.precomp (shapeMap hst) W) c ∈ valuesClasses S (shape s).toDiagram := by
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk, mem_valuesClasses_shape_iff hW hS, mem_valuesClasses_shape_iff hW hS]
  refine ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · rw [faceValue_precomp hst y v hv]
    exact h v (hst hv)
  · have := h v (hvert v hv)
    rwa [faceValue_precomp hst y v (hvert v hv)] at this

/-- **Shapes with the same vertices.**  The square of restrictions of a summand between two
shapes with the same vertices is homotopy cartesian. -/
theorem isWeakEquivalence_gap_shape {Y : Local.Diagram N} (hS : ReflectsComponents S)
    (hW : Canon.IsInjectivelyFibrant W) (hY : Canon.IsInjectivelyFibrant Y) (η : Y ⟶ W)
    (hη : ∀ J (y : (Y.obj J) _⦋0⦌), SSet.π₀.mk ((η.app J).app (op ⦋0⦌) y) ∈ S J)
    (hwe : ∀ J, Canon.IsWeakEquivalence (componentsLift (S J) (η.app J) (hη J)))
    (hst : s ≤ t)
    (hvert : ∀ v : op K ⟶ op (zeroIndex N), labelledFace v ∈ t → labelledFace v ∈ s) :
    Canon.IsWeakEquivalence (pullback.lift (mapSpace.postcomp (shape t).toDiagram η)
      (mapSpace.precomp (shapeMap hst) Y) (mapSpace_precomp_postcomp (shapeMap hst) η).symm) :=
  isWeakEquivalence_gap_summand hS.isStable hW hY η hη hwe (shapeMap hst)
    (valuesClasses_shape_iff hW hS hst hvert)

end TangleGeneral.Values
