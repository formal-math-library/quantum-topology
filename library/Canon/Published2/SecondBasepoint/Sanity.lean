import Canon.FloerAnalysis.Moves.Sanity
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.Links2.AttachingCircles.Criteria
import Canon.Published2.SecondBasepoint

/-!
# Tests of the diagram with the second family of basepoints
-/

namespace Published2.SecondBasepoint

open FloerAnalysis Published2.AttachingCircles Set
open scoped Manifold ContDiff

section Diagrams

variable {D : PointedDiagram} {z : Fin D.k → D.Surface} {hα : IsPointedSet z D.lower}
  {hβ : IsPointedSet z D.upper}

/-- Property. With its own basepoints a diagram is unchanged. -/
theorem diagram_w (hα : IsPointedSet D.w D.lower) (hβ : IsPointedSet D.w D.upper) :
    diagram D D.w hα hβ = D := rfl

/-- Property. Going back to the first family gives the first diagram back. -/
theorem diagram_diagram (hα' : IsPointedSet D.w D.lower) (hβ' : IsPointedSet D.w D.upper) :
    diagram (diagram D z hα hβ) D.w hα' hβ' = D := rfl

/-- Property. The basepoints of a diagram are basepoints for both of its families of circles. -/
theorem isPointedSet_w : IsPointedSet D.w D.lower ∧ IsPointedSet D.w D.upper :=
  isPointedSet_diagram D

end Diagrams

section Knots

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram} {z : Fin D.k → D.Surface}
  {K : Knot.Link (𝓡 3) M 1}

/-- Property. The second basepoints of a diagram of a knot are basepoints for the lower and for the
upper circles. -/
theorem isPointedSet_of_isKnotDiagramOf (h : D.IsKnotDiagramOf o z K) :
    IsPointedSet z D.lower ∧ IsPointedSet z D.upper := by
  obtain ⟨-, -, -, hz⟩ := h.isDiagramOf_and_basepoints
  obtain ⟨H₁, H₂, ι, hc, hk⟩ := h
  have hc' := { hc with isPointed := hk.isPointed.2 }
  have hd : 0 < D.genus + D.k - 1 := D.genus_add_k_sub_one ▸ D.d_pos
  let P := PointedDiagram.ofComplex hc' hd
    (a := fun i => D.lower (Fin.cast D.genus_add_k_sub_one i))
    (b := fun i => D.upper (Fin.cast D.genus_add_k_sub_one i)) (w' := z)
    (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl
  have key (γ : Fin D.d → Circle → D.Surface) :
      ⋃ i, range (γ (Fin.cast D.genus_add_k_sub_one i)) = ⋃ i, range (γ i) :=
    (finCongr D.genus_add_k_sub_one).surjective.iUnion_comp fun i => range (γ i)
  refine ⟨isPointedSet_of_diagram D (.inl rfl) (fun m h => hz m (.inl h)) ?_,
    isPointedSet_of_diagram D (.inr rfl) (fun m h => hz m (.inr h)) ?_⟩
  · have := P.lower_component
    rwa [key] at this
  · have := P.upper_component
    rwa [key] at this

/-- Property. With the second basepoints in place of the first, and the first in place of the
second, a diagram of a knot is a diagram of the reversed knot. -/
theorem isKnotDiagramOf_diagram (h : D.IsKnotDiagramOf o z K) (hα : IsPointedSet z D.lower)
    (hβ : IsPointedSet z D.upper) : (diagram D z hα hβ).IsKnotDiagramOf o D.w K.reverse :=
  h.reverse _ _ _ _

/-- Property. With the second basepoints a diagram of a knot in a manifold is a diagram of that
manifold. -/
theorem isDiagramOf_diagram (h : D.IsKnotDiagramOf o z K) (hα : IsPointedSet z D.lower)
    (hβ : IsPointedSet z D.upper) : (diagram D z hα hβ).IsDiagramOf o :=
  (isKnotDiagramOf_diagram h hα hβ).isDiagramOf_and_basepoints.1

end Knots

/-- Example. The meridian and the longitude on the Clifford torus with the second basepoint of the
diagram of the round unknot are a diagram of the three-sphere. -/
theorem isDiagramOf_cliffordDiagram : ∃ hα hβ,
    (diagram CliffordDiagram.diagram (fun _ => CliffordDiagram.zPoint) hα hβ).IsDiagramOf
      (Manifold.sphereOrientation 3) :=
  have h := isPointedSet_of_isKnotDiagramOf isKnotDiagramOf_cliffordDiagram
  ⟨h.1, h.2, isDiagramOf_diagram isKnotDiagramOf_cliffordDiagram h.1 h.2⟩

/-- Example. With its two basepoints exchanged it is a diagram of the round unknot, run through
backwards. -/
theorem isKnotDiagramOf_cliffordDiagram_second : ∃ hα hβ,
    (diagram CliffordDiagram.diagram (fun _ => CliffordDiagram.zPoint) hα hβ).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) CliffordDiagram.diagram.w Knot.cliffordUnknot.reverse :=
  have h := isPointedSet_of_isKnotDiagramOf isKnotDiagramOf_cliffordDiagram
  ⟨h.1, h.2, isKnotDiagramOf_diagram isKnotDiagramOf_cliffordDiagram h.1 h.2⟩

/-- Non-example. A point on a circle of the diagram is no basepoint. -/
theorem not_isPointedSet_of_mem {D : PointedDiagram} {z : Fin D.k → D.Surface} {m : Fin D.k}
    {i : Fin D.d} {u : Circle} (h : z m = D.lower i u) : ¬ IsPointedSet z D.lower := fun hz =>
  disjoint_left.1 (hz.isCircleSystem.2.2 i) ⟨u, h.symm⟩ ⟨m, rfl⟩

end Published2.SecondBasepoint
