/-
Holomorphic triangles that are cut out transversally.
-/
import Canon.Lemmas.Links2.WhitneyPolygon.SmallPolygons
import Canon.Published2.HolomorphicPolygon.Regular

/-!
# Transverse families of triangles

## Main definitions

* `Published5.HasRegularTriangles K Tα Tβ Tγ`: the moduli spaces of the holomorphic triangles with
  sides in `Tα`, `Tβ`, `Tγ` are cut out transversally for the family `K`.
-/

open scoped Manifold ContDiff

open FloerAnalysis Published2.HolomorphicPolygon Published2.WhitneyPolygon

noncomputable section

namespace Published5

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The moduli spaces of the holomorphic triangles with sides in `Tα`, `Tβ`, `Tγ` are *cut out
transversally* for the family `K` of almost complex structures over the triangle: transversality of
polygons with three sides. For the triangles of a multi-diagram and a family of almost complex
structures that equals `J_s` near the corners, this is the surjectivity of the linearised
Cauchy–Riemann operator along every triangle: `Links5.hasRegularTriangles_iff`.

See more: ozsvath-szabo-holomorphic-disks p.65 ; ozsvath-szabo-holomorphic-disks p.66 ; ozsvath-szabo-holomorphic-disks p.22
Convention: any family `K`: that it consists of almost complex structures and equals `J_s` near the corners is asked where it is used (`triangleFamilies`); any manifold and subsets, the source's being the tori of a triple-diagram in the symmetric product; every class, whatever its index, and constant triangles. -/
abbrev HasRegularTriangles (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (Tα Tβ Tγ : Set X) : Prop :=
  IsTransverse K triangleVertices ![Tα, Tβ, Tγ]

end Published5

end
