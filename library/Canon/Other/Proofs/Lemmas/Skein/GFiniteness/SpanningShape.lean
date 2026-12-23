import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RegionClass
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningStates
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutMaps

/-!
# The shape of the states of a frame

All states through colours of a frame are, in the thickening, colourings of one shape, the state
with a colour of its own on each edge.

## Main definitions

* `Canon.Skein.GraphModel.SpanningFrame.stateShape`: the shape of the states.

## Main statements

* `Canon.Skein.GraphModel.SpanningFrame.exists_isColouring_colourState`: the states are colourings
  of their shape.
-/

noncomputable section

open Set Function TensorProduct
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein.GraphModel.SpanningFrame

open RibbonSkeinModule (classIn classOver classOver_eq_classIn)

universe u v w

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {Γ : GraphModel o}
  (F : Γ.SpanningFrame)

/-- The labels of the shape of the states: a colour of its own on each edge. -/
def shapeLabels : F.StateLabels (Fintype.equivFin Γ.Edge) (fun _ _ => PUnit.{1}) :=
  ⟨fun _ => ⟨⟩, fun _ => ⟨⟩, fun _ => ⟨⟩⟩

/-- The shape of the states, in the thickening. -/
def stateShape :
    ClosedEmbeddedRibbonGraph (Fin (Fintype.card Γ.Edge)) (fun _ _ => PUnit.{1}) (𝓡 3)
      Γ.regionOpens :=
  ((F.stateGraph F.shapeLabels).exists_map_val Γ.regionOpens
    (F.image_stateGraph_subset F.shapeLabels)).choose

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] {R : Type w} [CommRing R] [Linear R V]
  {K : Type*} [Field K] [Algebra R K] (C : SkeinColours V R)

/-- A state through colours has, in the thickening, the class of a colouring of the shape of the
states. -/
theorem exists_isColouring_colourState {N : ℕ} (a : Γ.Edge → C.Colour)
    (ha : ∀ e, C.lvl (C.obj (a e)) ≤ N)
    (g : ∀ h : Γ.Edge × Bool,
      endObject id (C.lineEnd (a h.1, h.2)) ⟶ endObject id (C.lineEnd (a h.1, h.2)))
    (f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V) :
    ∃ z, F.stateShape.IsColouring C.lvl N z ∧
      classOver (o.restrict Γ.regionOpens) R K z = classIn o R K Γ.regionOpens
        (F.colourState C a g f) (F.image_stateGraph_subset _) := by
  set φ : Fin (Fintype.card Γ.Edge) → V := fun i => C.obj (a ((Fintype.equivFin Γ.Edge).symm i))
    with hφ
  have hS : ∀ i, (F.stateLayout (F.colourLabels C a g f)).strand i =
      ((F.stateLayout F.shapeLabels).strand i).mapColour φ := fun i => by
    simp only [stateLayout, StepLayout.ofPlaces]
    rcases (Finite.equivFin F.StateStrand).symm i with h | x <;>
      simp [stateStrand, StepStrand.mapColour, rampStrand, hφ]
  have hQ : ∀ c, ((F.stateLayout (F.colourLabels C a g f)).square c).map =
        ((F.stateLayout F.shapeLabels).square c).map ∧
      ((F.stateLayout (F.colourLabels C a g f)).square c).label.bottom =
        ((F.stateLayout F.shapeLabels).square c).label.bottom.map (Prod.map φ id) ∧
      ((F.stateLayout (F.colourLabels C a g f)).square c).label.top =
        ((F.stateLayout F.shapeLabels).square c).label.top.map (Prod.map φ id) := fun c => by
    simp only [stateLayout, StepLayout.ofPlaces]
    rcases (Finite.equivFin F.StateSquare).symm c with e | x | v <;> refine ⟨rfl, ?_, ?_⟩ <;>
      first | rfl | simp [stateSquare, centredSquare, line, tip, hφ, Function.comp_def]
  obtain ⟨g', hg'⟩ := StepLayout.exists_hasPieces_recolour (Coupon' := CouponColour V) φ
    (F.isLaidOut_stateLayout F.shapeLabels) (F.isLaidOut_stateLayout (F.colourLabels C a g f))
    (Equiv.refl _) (Equiv.refl _) (fun i => ⟨rfl, hS i⟩) (fun c => ⟨rfl, hQ c⟩)
  obtain ⟨T', hT', hTp⟩ := ClosedEmbeddedRibbonGraph.IsColouring.exists_hasPieces
    (T := (F.stateGraph F.shapeLabels).recolour φ g') ⟨φ, g', fun i => ha _, rfl⟩
    ((F.stateGraph F.shapeLabels).exists_map_val Γ.regionOpens
      (F.image_stateGraph_subset F.shapeLabels)).choose_spec
  obtain ⟨z, hz, rfl⟩ := hT'.exists_of_map _ _ _
  exact ⟨z, hz, classOver_eq_classIn z _ (hg'.symm.trans hTp)⟩

end Canon.Skein.GraphModel.SpanningFrame

end
