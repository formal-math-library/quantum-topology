/-
Smooth ideal triangulations of oriented surfaces.
-/
import Canon.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealRealization.Triangle
import Canon.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Smooth ideal triangulations of an oriented surface

An ideal triangulation in the sense of `Surface.IdealTriangulation` is topological, and it lists
the sides of each face in a cyclic order.  When the surface is smooth and oriented, the faces
should be smoothly embedded triangles and the cyclic order of their sides should be the
counterclockwise one.  This file states that compatibility.

## Main definitions

* `Surface.IdealTriangulation.IsSmooth I o T`: every face of `T`, read through the affine
  parametrisation `Surface.planeToTriangle` of the triangle by the plane,
  `(s, t) ↦ (1 - s - t, s, t)`, is smooth up to its sides, immersed, and positively oriented
  for `o`.
-/

open scoped Manifold ContDiff
open Module

namespace Surface

namespace IdealTriangulation

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E' H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- An ideal triangulation `T` of a smooth surface `S` with an orientation `o` is *smooth* (and
compatible with `o`) when the model vector space has dimension two and every face map, read in
the plane through `Surface.planeToTriangle`, is the restriction of a map `g` from the plane to
`S` that is smooth on the plane triangle minus its vertices, sides included, and whose
differential there (within that set) sends the standard basis `e₀, e₁` of the plane to a basis of
the tangent space of `S` which defines the orientation `o`.

So the faces are smoothly embedded near each of their points, the edges are smooth arcs, and the
sides `0, 1, 2` of every face follow each other counterclockwise for `o`: the plane carries the
orientation in which `(1, 0), (0, 1)` is a positive basis, and the vertices `0, 1, 2` of a face
are placed at `(0, 0), (1, 0), (0, 1)`.

Convention: the sources take their surfaces smooth and oriented and leave the regularity of an ideal triangulation implicit; here every face is asked to be a smoothly immersed triangle, positively oriented, so that the vertices `0, 1, 2` of a face are in counterclockwise order for the orientation.

See more: bonahon-wong-quantum-traces p.4 ; le-triangular p.16 -/
def IsSmooth (o : Manifold.Orientation I S) (T : IdealTriangulation S F E) : Prop :=
  ∃ h : finrank ℝ E' = 2, ∀ f : F, ∃ g : EuclideanSpace ℝ (Fin 2) → S,
    (∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      g p = T.faceMap f ⟨planeToTriangle p, hp⟩) ∧
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g (planeToTriangle ⁻¹' idealTriangle) ∧
    ∀ p ∈ planeToTriangle ⁻¹' idealTriangle,
      ∃ b : Basis (Fin 2) ℝ (TangentSpace I (g p)),
        (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
          (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) ∧
        (b.reindex (finCongr h.symm)).orientation = o.toFun (g p)

end IdealTriangulation

end Surface
