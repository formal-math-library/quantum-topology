import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningMaster
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.States

/-!
# States through colours

A state through colours carries on each edge the turn of its colour, on each end an endomorphism
of its coloured end, and at each vertex a morphism out of its line of colours into the unit.

## Main definitions

* `Canon.Skein.GraphModel.SpanningFrame.colourLine`: the colours of the ends at a vertex.
* `Canon.Skein.GraphModel.SpanningFrame.colourLabels`: the labels of a state through colours.
* `Canon.Skein.GraphModel.SpanningFrame.colourState`: its graph.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein.GraphModel.SpanningFrame

open RibbonTangle (Space)

universe u v w

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {Γ : GraphModel o}
  (F : Γ.SpanningFrame)

/-- The graph of a state lies in the thickening. -/
theorem image_stateGraph_subset {κ : Type u}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {col : Γ.Edge → κ} (L : F.StateLabels col Coupon) :
    (F.stateGraph L).1.image ⊆ Γ.regionOpens := by
  rw [stateGraph, StepLayout.image_graph]
  intro x hx
  simp only [mem_union, mem_iUnion, mem_image] at hx
  rcases hx with ⟨i, y, -, rfl⟩ | ⟨c, p, -, rfl⟩
  · simp only [stateLayout, StepLayout.ofPlaces, strandChart]
    rcases (Finite.equivFin F.StateStrand).symm i with h | x
    exacts [F.mid_mem_region _ _, F.star_mem_region _ _]
  · simp only [stateLayout, StepLayout.ofPlaces, squareChart]
    rcases (Finite.equivFin F.StateSquare).symm c with e | x | v
    exacts [F.mid_mem_region _ _, F.star_mem_region _ _, F.star_mem_region _ _]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] {R : Type w} [CommRing R] [Linear R V]
  (C : SkeinColours V R) (a : Γ.Edge → C.Colour)

/-- The colours of the ends at a vertex. -/
abbrev colourLine (v : Γ.Vertex) : List (C.Colour × Bool) :=
  (F.ends v).map fun h => (a h.1, h.2)

/-- The line of the strands at a vertex is that of the objects of the colours. -/
lemma line_eq_map (v : Γ.Vertex) :
    F.line (fun e => C.obj (a e)) v = (F.colourLine C a v).map C.lineEnd := by
  simp [line, colourLine, List.map_map, Function.comp_def]

/-- What a state through colours carries: the turns of the colours, given endomorphisms of the
coloured ends and given morphisms at the vertices. -/
def colourLabels (g : ∀ h : Γ.Edge × Bool,
      endObject id (C.lineEnd (a h.1, h.2)) ⟶ endObject id (C.lineEnd (a h.1, h.2)))
    (f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V) :
    F.StateLabels (fun e => C.obj (a e)) (CouponColour V) where
  turn e := C.bendUp (a e)
  onEnd h := endColour (C.lineEnd (a h.1, h.2)) (g h)
  atVertex v := eqToHom (congrArg (endsObject id) (F.line_eq_map C a v)) ≫ f v

/-- The graph of a state through colours. -/
abbrev colourState (g : ∀ h : Γ.Edge × Bool,
      endObject id (C.lineEnd (a h.1, h.2)) ⟶ endObject id (C.lineEnd (a h.1, h.2)))
    (f : ∀ v, C.lineObject (F.colourLine C a v) ⟶ 𝟙_ V) :
    ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M :=
  F.stateGraph (F.colourLabels C a g f)

end Canon.Skein.GraphModel.SpanningFrame
