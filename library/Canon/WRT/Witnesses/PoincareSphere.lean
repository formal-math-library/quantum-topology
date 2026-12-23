/-
Surgery diagrams of the Poincaré homology sphere and of its mirror image.
-/
import Canon.Lemmas.WRT.PoincareSphere
import Canon.WRT.Witnesses.TrefoilSurgery

/-!
# Surgery diagrams of the Poincaré homology sphere and of its mirror image

The surgery on the left-handed trefoil of the 3-sphere with framing `-1` is an integral homology
sphere, the Poincaré homology sphere, and the standard diagram of the left-handed trefoil with
the framing `-1` is a surgery diagram of it.  The surgery on the right-handed trefoil with
framing `1` is its mirror image, with the standard diagram of the right-handed trefoil, framed
by `1`, as a surgery diagram.  So the values of the invariant of Witten, Reshetikhin and Turaev
that are computed on these two diagrams are values of homology spheres that exist.

## Main results

* `WRT.PoincareSphere.exists_isSurgeryDiagram_trefoilLeft`: an oriented integral homology sphere
  with the standard diagram of the left-handed trefoil, framed by `-1`, as a surgery diagram.
* `WRT.PoincareSphere.isSurgeryDiagram_trefoilRight`: the standard diagram of the right-handed
  trefoil, framed by `1`, is a surgery diagram of every result of surgery on the right-handed
  trefoil with framing `1`.
* `WRT.PoincareSphere.exists_isSurgeryDiagram_trefoilRight`: an oriented integral homology
  sphere with the standard diagram of the right-handed trefoil, framed by `1`, as a surgery
  diagram.
-/

open scoped Manifold ContDiff
open Diagram

namespace WRT.PoincareSphere

/-- **A surgery diagram of the Poincaré homology sphere.**  There is an oriented integral
homology sphere, Hausdorff and modelled on the Euclidean 3-space, of which the standard diagram
of the left-handed trefoil with the framing `-1` is a surgery diagram. -/
theorem exists_isSurgeryDiagram_trefoilLeft :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      T2Space M ∧
        IsSurgeryDiagram Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => -1) M o ∧
        Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨M, i₁, i₂, i₃, o, hT2, hs, hM⟩ := exists_isSurgery_leftTrefoil
  exact ⟨M, i₁, i₂, i₃, o, hT2, TrefoilSurgeryWitness.isSurgeryDiagram_trefoilLeft hs, hM⟩

/-- The standard diagram of the right-handed trefoil with the framing `1` is a surgery diagram
of every result of surgery on the right-handed trefoil of the 3-sphere with framing `1`. -/
theorem isSurgeryDiagram_trefoilRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    (h : Kirby.IsSurgery ⟨Knot.rightTrefoil.toSphere, fun _ => 1⟩ M o) :
    IsSurgeryDiagram Example.trefoilRight Example.trefoilRightOrientation (fun _ => 1) M o :=
  ⟨1, _, PD.PresentsSanity.isDiagramOf_rightTrefoil.1.toSphere.isFramedDiagramOfSphere_knot 1,
    h⟩

/-- **A surgery diagram of the mirror image of the Poincaré homology sphere.**  There is an
oriented integral homology sphere, Hausdorff and modelled on the Euclidean 3-space, of which
the standard diagram of the right-handed trefoil with the framing `1` is a surgery diagram. -/
theorem exists_isSurgeryDiagram_trefoilRight :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      T2Space M ∧
        IsSurgeryDiagram Example.trefoilRight Example.trefoilRightOrientation (fun _ => 1) M o ∧
        Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨M, i₁, i₂, i₃, o, hT2, hs, hM⟩ := exists_isSurgery_rightTrefoil
  exact ⟨M, i₁, i₂, i₃, o, hT2, isSurgeryDiagram_trefoilRight hs, hM⟩

end WRT.PoincareSphere
