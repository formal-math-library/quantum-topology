/-
Tests of the triple of a closed 3-manifold without a ribbon graph.
-/
import Canon.Lemmas.CGP.RoundCompatible
import Canon.Lemmas.Links3.CGP.TorusClass
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Published3.CGP.ClosedTriple

/-!
# The triple `(M, ∅, w)`, tested

* It is compatible, has no edge with a projective colour, and its class takes on loops the values of
  `w`; every triple with the empty graph is such a triple.
* On the three-torus every value on the loop around the first factor is taken.
-/

noncomputable section

namespace Published3.ClosedTripleSanity

open CategoryTheory AlgebraicTopology BordismB RibbonGraphB CGP
open QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff

/-! ### Manifolds without a graph -/

section Closed

variable (r : ℕ) [NeZero r] (M : ClosedOrientedManifold 3)
  (w : singularCohomologyB ℤ M.carrier (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)

/-- The manifold of `(M, ∅, w)` is `M`, and its graph has no point. -/
theorem ofClosed_graph_support :
    (ColouredTriple.ofClosed r M w).manifold = M ∧
      (ColouredTriple.ofClosed r M w).graph.support = ∅ :=
  ⟨rfl, InManifold.void_support M.orientation⟩

/-- The triple `(M, ∅, w)` is compatible, whatever the class `w`. -/
theorem isCompatible_ofClosed :
    IsCompatible r (ColouredTriple.ofClosed r M w).graph
      (ColouredTriple.ofClosed r M w).cohomologyClass :=
  fun e _ _ μ hμ => absurd hμ (InManifold.not_isMeridian_of_strands_eq_empty rfl e μ)

/-- The triple `(M, ∅, w)` has no edge with a projective colour. -/
theorem not_hasProjectiveEdge_ofClosed :
    ¬ HasProjectiveEdge (ColouredTriple.ofClosed r M w).graph :=
  fun ⟨e, X, he, _⟩ => InManifold.not_isEdge_of_strands_eq_empty rfl e X he

/-- On a loop of `M` the class of the triple `(M, ∅, w)` takes the value of `w`. -/
theorem evalLoop_ofClosed {x : M.carrier} (γ : Path x x) :
    singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (γ.map (InManifold.voidComplMk (WeightModuleB r) M.orientation).continuous)
        (ColouredTriple.ofClosed r M w).cohomologyClass =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w :=
  InManifold.evalLoop_voidComplMk M.orientation w γ

/-- Every triple whose graph has no edge and no coupon, so that it is the empty graph, is the triple
`(M, ∅, w)` of a class `w` of `H¹(M; ℂ/2ℤ)`. -/
theorem exists_eq_ofClosed (X : ColouredTriple r)
    (h : X.graph = InManifold.void X.manifold.orientation) :
    ∃ w, X = ColouredTriple.ofClosed r X.manifold w := by
  obtain ⟨M, T, c⟩ := X
  obtain rfl : T = InManifold.void M.orientation := h
  refine ⟨singularCohomologyB.map ℤ _ 1
    (InManifold.voidComplMk (WeightModuleB r) M.orientation) c, ?_⟩
  have h1 : singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (InManifold.voidComplVal (WeightModuleB r) M.orientation)
      (singularCohomologyB.map ℤ _ 1
        (InManifold.voidComplMk (WeightModuleB r) M.orientation) c) = c := by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    exact LinearMap.congr_fun (singularCohomologyB.map_id _ _ 1) c
  rw [ColouredTriple.ofClosed, h1]

end Closed

/-! ### The three-torus -/

section Torus

/-- For every `c` of `ℂ/2ℤ` there is a class on the torus whose triple with the empty graph takes
the value `c` on the loop around the first factor. -/
theorem exists_evalLoop_ofClosed_torus (r : ℕ) [NeZero r]
    (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ w, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (torusLoop.map
          (InManifold.voidComplMk (WeightModuleB r) orientedThreeTorus.orientation).continuous)
        (ColouredTriple.ofClosed r orientedThreeTorus w).cohomologyClass = c := by
  obtain ⟨w, hw⟩ := exists_evalLoop_torusLoop c
  exact ⟨w, (evalLoop_ofClosed r orientedThreeTorus w torusLoop).trans hw⟩

end Torus

end Published3.ClosedTripleSanity

end
