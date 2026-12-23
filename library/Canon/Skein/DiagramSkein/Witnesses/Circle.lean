/-
A round circle in the closed half-plane as a trivial loop of the skein module.
-/
import Canon.Skein.DiagramSkein
import Canon.Skein.SurfaceDiagram.Witnesses.Circle

/-!
# A round circle is a trivial loop

The round circle of radius `1` about the point `(2, a)` of the closed half-plane is a
contractible loop.  So it can be removed from a diagram as a trivial loop, its diagram is not a
multicurve, and in the skein module it equals `-(A² + A⁻²)` times the empty diagram.

## Main results

* `Skein.SurfaceDiagram.Circle.isLoopRemoval_twoCircles`, `isLoopRemoval_circleDiagram`: a
  circle is removed as a trivial loop.
* `Skein.SurfaceDiagram.Circle.not_isMulticurve_circleDiagram`: one circle is not a multicurve.
* `Skein.SurfaceDiagram.Circle.isMulticurve_emptyDiagram`: the empty diagram is a multicurve.
* `Skein.SurfaceDiagram.Circle.mk_circleDiagram`: in the skein module a circle is `-(A² + A⁻²)`
  times the empty diagram.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SurfaceDiagram.Circle

variable (B : Set (EuclideanHalfSpace 2))

/-- Removing the first of the two circles, a trivial loop, leaves the second. -/
theorem isLoopRemoval_twoCircles : (twoCircles B).IsLoopRemoval (circleDiagram B 3) := by
  have hp := loop_one_mem_circle 0
  refine ⟨loop 0 1, Or.inl hp, ?_, ?_, ?_, rfl⟩
  · rw [twoCircles_carrier, connectedComponentIn_twoCircles hp]
    exact isContractibleCurve_circle 0
  · rw [crossings_twoCircles]
    exact disjoint_empty _
  · rw [twoCircles_carrier, connectedComponentIn_twoCircles hp, circleDiagram_carrier,
      union_sdiff_cancel_left disjoint_circle_zero_three.le_bot]

/-- Removing the circle, a trivial loop, from the diagram of one circle leaves the empty
diagram. -/
theorem isLoopRemoval_circleDiagram (a : ℝ) :
    (circleDiagram B a).IsLoopRemoval (emptyDiagram B) := by
  have hp := loop_one_mem_circle a
  refine ⟨loop a 1, hp, ?_, ?_, ?_, rfl⟩
  · rw [circleDiagram_carrier, connectedComponentIn_circle hp]
    exact isContractibleCurve_circle a
  · rw [crossings_circleDiagram]
    exact disjoint_empty _
  · rw [circleDiagram_carrier, connectedComponentIn_circle hp, emptyDiagram_carrier, sdiff_self]

/-- The diagram of one circle is not a multicurve: the circle is a contractible loop. -/
theorem not_isMulticurve_circleDiagram (a : ℝ) : ¬ (circleDiagram B a).IsMulticurve := by
  intro h
  have hp := loop_one_mem_circle a
  refine h.2 (loop a 1) hp ?_
  rw [circleDiagram_carrier, connectedComponentIn_circle hp]
  exact isContractibleCurve_circle a

/-- The empty diagram is a multicurve. -/
theorem isMulticurve_emptyDiagram : (emptyDiagram B).IsMulticurve :=
  ⟨crossings_ofArcs _ _ _ _, fun _ hp => absurd hp (notMem_empty _)⟩

/-- In the skein module of the half-plane a round circle equals `-(A² + A⁻²)` times the empty
diagram. -/
theorem mk_circleDiagram (R : Type*) [CommRing R] (A : Rˣ) (a : ℝ) :
    DiagramSkeinModule.mk R A (circleDiagram B a) =
      -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        DiagramSkeinModule.mk R A (emptyDiagram B) := by
  let x : DiagramClass B →₀ R := Finsupp.single (Quot.mk IsotopicB (circleDiagram B a)) 1
  let y : DiagramClass B →₀ R := Finsupp.single (Quot.mk IsotopicB (emptyDiagram B)) 1
  have hmem : x + ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • y ∈
      Submodule.span R (relators R A B) :=
    Submodule.subset_span (Or.inr ⟨_, _, isLoopRemoval_circleDiagram B a, rfl⟩)
  have h0 : (Submodule.span R (relators R A B)).mkQ
      (x + ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [map_add, map_smul] at h0
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h0

end Skein.SurfaceDiagram.Circle
