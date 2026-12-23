import Canon.TangleGeneral.Values.Proofs.Cap.Squares
import Canon.TangleGeneral.Values.Proofs.Cap.Transport
import Canon.TangleGeneral.Values.Proofs.Caps.Lift

/-!
# Existence of universal caps in a complete plane

In a plane complete in both directions every map out of the left sides of the corner whose bottom
is an identity, up to a path, and whose short edge is adjointable extends to a universal cap: it
does in the symmetric monoidal object around the plane, and a corner there with left sides in
the summand lies in the summand.

## Main results

* `TangleGeneral.Values.exists_isUniversalCap_over`: **existence.**
* `TangleGeneral.Values.mem_image_capClasses`: the same on components.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo
open CobordismLow.Local (pairIndex pairCorner cornerLeft)
open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace pairFace_mem_corner
  pairFace_mem_cornerBoundary pairFace_mem_cornerLeft_of_boundary IsUnitSquare IsAdjointable
  diagramCells)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Values

variable {Y : Local.Diagram 2}

/-- The bottom of the left sides. -/
def leftSidesBottom (o : (mapSpace (shape cornerLeft).toDiagram Y) _⦋0⦌) :
    levelPoint (NUpleSimplicialSpace.cells 1 Y) 1 :=
  pairValue o (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    (pairFace_mem_cornerLeft_of_boundary (pairFace_mem_cornerBoundary (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (Or.inr (by decide)))) (Or.inr (by decide))
      (Or.inr (by decide)))

/-- The short edge of the left sides. -/
def leftSidesEdge (o : (mapSpace (shape cornerLeft).toDiagram Y) _⦋0⦌) :
    levelPoint (NUpleSimplicialSpace.cells 1 Y) 1 :=
  pairValue o (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
    (pairFace_mem_cornerLeft_of_boundary (pairFace_mem_cornerBoundary (by decide) (by decide)
      (Or.inr (by decide)) (Or.inl (Or.inr (by decide)))) (Or.inl (Or.inr (by decide)))
      (Or.inl (Or.inr (by decide))))

/-- Maps in one component have values in one component. -/
theorem π₀_mk_pairValue_eq {s : Faces pairIndex} {y y' : (mapSpace (shape s).toDiagram Y) _⦋0⦌}
    (e : SSet.π₀.mk y = SSet.π₀.mk y') {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (h) :
    SSet.π₀.mk (pairValue y α β h) = SSet.π₀.mk (pairValue y' α β h) := by
  have key : ∀ z, SSet.π₀.mk (pairValue z α β h) =
      SSet.mapπ₀ (faceEval (Y := Y) (pairMap α β) h) (SSet.π₀.mk z) := fun z =>
    (congrArg SSet.π₀.mk (faceEval_app_zero (pairMap α β) h z)).symm.trans
      (SSet.mapπ₀_mk _ _).symm
  rw [key, key, e]

/-- **Existence of universal caps.**  In a complete plane left sides with an idle bottom and an
adjointable short edge lie under a universal cap. -/
theorem exists_isUniversalCap_over (hY : IsPlane Y) (hc : IsCompleteNFoldSegal Y)
    (o : (mapSpace (shape cornerLeft).toDiagram Y) _⦋0⦌)
    {x : levelPoint (NUpleSimplicialSpace.cells 1 Y) 0}
    (hbottom : SSet.π₀.mk (leftSidesBottom o) =
      SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x))
    (hadj : IsAdjointable (NUpleSimplicialSpace.cells 1 Y) (leftSidesEdge o)) :
    ∃ y, (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y).app (op ⦋0⦌) y = o ∧
      IsUniversalCap hY y := by
  let v : op pairIndex ⟶ op (zeroIndex 2) :=
    Quiver.Hom.op (X := zeroIndex 2) (Y := pairIndex) fun i =>
      SimplexCategory.const ⦋0⦌ (pairIndex i) (if i = 0 then 1 else 0)
  have hv : labelledFace v ∈ cornerLeft := by
    refine mem_cornerLeft_of_card_le_one ?_ fun _ => Finset.card_image_le
    exact pairFace_mem_corner (α := SimplexCategory.const ⦋0⦌ ⦋3⦌ 1)
      (β := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (by decide) (by decide) (Or.inl (by decide))
  let x₀ : NUpleSimplicialSpace.Obj Y := faceValue o v hv
  have hC := isSymmetricMonoidalComplete_adjoined hc x₀
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  let Z := CobordismLow.Local.model (adjoined Y)
  have hF := CobordismLow.Local.isInjectivelyFibrant_model hT
  have hW := isPlane_atLabels_model hC
  let η := adjoinedModelMap Y
  let oW := (mapSpace.postcomp (shape cornerLeft).toDiagram η).app (op ⦋0⦌) o
  obtain ⟨c, hco⟩ := (isWeakEquivalence_shapeRestrict hF (isWeakEquivalence_toUnit_model_zero hT)
    cornerLeft).bijective_mapπ₀.2 (SSet.π₀.mk oW)
  obtain ⟨o', rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hco
  have hb : SSet.π₀.mk (DualPart.leftBottom o') = SSet.π₀.mk (Bridge.levelMap
      (SimplexCategory.σ (0 : Fin 1)) (mapPoint (cellsMap 1 η) x)) := by
    refine (congrArg SSet.π₀.mk (pairValue_shapeRestrict o' _ _ _).symm).trans
      ((π₀_mk_pairValue_eq hco _ _ _).trans ?_)
    refine Eq.trans ?_ ((π₀_mk_app_eq (((cellsMap 1 η).app (op ⦋1⦌)).app (op ⦋0⦌)) hbottom).trans
      (congrArg SSet.π₀.mk (levelMap_mapPoint _ _ x).symm))
    rfl
  have ha : IsAdjointable (diagramCells Z) (DualPart.leftEdge o') := by
    refine (hadj.map (cellsMap 1 η)).congr ?_
    exact (π₀_mk_pairValue_eq hco _ _ _).symm.trans
      (congrArg SSet.π₀.mk (pairValue_shapeRestrict o' _ _ _))
  obtain ⟨c', hc', hle⟩ := mk_mem_image_adjointableCapClasses hC o' hb ha
  let S' := SSet.mapπ₀ (shapeRestrict pairCorner Z) '' adjointableCapClasses hC
  have : SSet.KanComplex (mapSpace (shape cornerLeft).toDiagram (adjoinedModel Y)) :=
    Canon.mapSpace.kanComplex hW.fibrant
  have : SSet.KanComplex (mapSpace (shape cornerLeft).toDiagram Y) :=
    Canon.mapSpace.kanComplex hY.fibrant
  have : Fibration (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) (adjoinedModel Y)) :=
    Canon.mapSpace.fibration_precomp _ hW.fibrant
  have : Fibration (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y) :=
    Canon.mapSpace.fibration_precomp _ hY.fibrant
  have himage : SSet.π₀.mk oW ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) (adjoinedModel Y)) ''
        S' := by
    refine ⟨_, ⟨c', hc', rfl⟩, ?_⟩
    obtain ⟨y', rfl⟩ := SSet.π₀.mk_surjective c'
    refine Eq.trans ?_ hco
    rw [SSet.mapπ₀_mk] at hle
    refine Eq.trans ?_
      ((congrArg (SSet.mapπ₀ (shapeRestrict cornerLeft Z)) hle).trans (SSet.mapπ₀_mk _ _))
    rfl
  obtain ⟨y, hy, hmem⟩ := exists_vertex_of_mem_image
    (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y)
    (U := SSet.mapπ₀ (mapSpace.postcomp _ η) ⁻¹' S')
    (mem_image_preimage_of_cartesian (mapSpace_precomp_postcomp _ η).symm
      (isWeakEquivalence_gap_adjoinedModel hY hc x₀) S'
      ((SSet.mapπ₀_mk _ o).symm ▸ himage))
  obtain ⟨_, ⟨y', rfl, hy', -⟩, e⟩ := hmem
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  obtain ⟨ψ, hψ⟩ := exists_retraction_adjoinedModelMap hY.fibrant x₀
  exact ⟨y, hy, (isUniversalCap_postcomp_iff hW hψ).1
    (((isUniversalCap_shapeRestrict_iff hW _ y').2 hy').of_π₀_eq e)⟩

/-- **Existence on components.** -/
theorem mem_image_capClasses (hY : IsPlane Y) (hc : IsCompleteNFoldSegal Y)
    (o : (mapSpace (shape cornerLeft).toDiagram Y) _⦋0⦌)
    {x : levelPoint (NUpleSimplicialSpace.cells 1 Y) 0}
    (hbottom : SSet.π₀.mk (leftSidesBottom o) =
      SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x))
    (hadj : IsAdjointable (NUpleSimplicialSpace.cells 1 Y) (leftSidesEdge o)) :
    SSet.π₀.mk o ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y) '' capClasses hY := by
  obtain ⟨y, hy, h⟩ := exists_isUniversalCap_over hY hc o hbottom hadj
  exact ⟨_, ⟨y, rfl, h⟩, (SSet.mapπ₀_mk _ y).trans (congrArg SSet.π₀.mk hy)⟩

end TangleGeneral.Values
