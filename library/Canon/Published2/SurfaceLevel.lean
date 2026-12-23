import Canon.RibbonGraph.Surface.Diagram

/-!
# Level surfaces of ribbon graphs over a surface

A coloured ribbon graph in `M × ℝ`, for a surface `M`, is cut by the copies of the surface at fixed
heights, its level surfaces.  A level surface in general position meets the graph in finitely many
points of ribbons.  With the colours, framings and directions of these ribbons the points are a
boundary of ribbon graphs over `M`, and the graph is cut there in two.

The graph is given by its figure (`RibbonGraphB.SurfaceFigure`), as in
`RibbonGraphB.SurfaceDiagram.figure`.

## Main definitions

* `Published2.SurfaceLevel.IsRegularLevel T h`: the level surface of height `h` is in general
  position.
* `Published2.SurfaceLevel.IsLevelBoundary T h X`: it meets the graph in the boundary `X`.
-/

open CategoryTheory RibbonGraphB Set TopologicalSpace
open scoped Manifold

universe v u

namespace Published2.SurfaceLevel

variable {C : Type u} [Category.{v} C] {M : Type*}

/-- The height `h` is a **regular level** of the ribbon graph in `M × ℝ` with figure `T`: the
ribbons cross the surface `M × {h}` transversally, and no coupon meets it.

See more: kmrs-domain-walls-between p.12
Convention: `M × {h}` takes the place of a boundary surface of the bordism. -/
def IsRegularLevel (T : SurfaceFigure M C) (h : ℝ) : Prop :=
  (∀ z ∈ T.1, z.1.2 = h → z.2.1.2.2 ≠ 0) ∧ ∀ κ ∈ T.2, ∀ q, (κ.1 q).2 ≠ h

/-- The surface `M × {h}` meets the ribbon graph with figure `T` **in the boundary `X`**: the
ribbons cross it transversally in the points of `X`, and no coupon meets it.  A point of `X` has the
colour of the ribbon, the sign `+` where the ribbon runs upwards, and a tangent vector `ξ` of the
surface that shows the framing of the ribbon.

If the ribbon has the tangent vector `τ` and the framing vector `n` there, `ξ` is the projection of
`n` to the surface along `τ`, up to a positive factor: the horizontal vector `b • n + c • τ` with
`b > 0`.  So every crossing gives a point of `X`, whether or not the ribbon or its framing leans.

See more: kmrs-domain-walls-between p.12
Convention: `M × {h}` is the upper boundary of the part below it, so a strand directed upwards is directed into it; the framing vector of a point counts up to positive multiples. -/
def IsLevelBoundary [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}
    (T : SurfaceFigure M C) (h : ℝ) (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) : Prop :=
  IsRegularLevel T h ∧ ∀ (p : M) (ξ : ℝ × ℝ) (Y : C) (ε : Bool),
    (∃ τ n, ((p, h), τ, n, Y) ∈ T.1 ∧ 0 < outward ε * τ.2.2 ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, (ξ.1, ξ.2, 0) = b • n + c • τ) ↔
      ∃ c > (0 : ℝ), (⟨p, c • ξ⟩, Y, ε) ∈ X.pts

end Published2.SurfaceLevel
