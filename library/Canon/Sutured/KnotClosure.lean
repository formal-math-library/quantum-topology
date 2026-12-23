/-
Closures of knot exteriors with a capped Seifert surface.
-/
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Sutured.KnotExterior

/-!
# Closures of the exterior of a knot

The knot homologies of Kronheimer and Mrowka are computed from a closure of the exterior of a knot
with two meridional sutures, in which a Seifert surface is capped off to a closed surface.  The
choices are collected here.

## Main definitions

* `Sutured.KnotClosure K oZ`: the exterior, a closure and a capped Seifert surface, if there is one.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Sutured

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z]

/-- A closure of the exterior of the knot `K` in the closed oriented 3-manifold `(Z, oZ)`, with a
Seifert surface of `K` closed up in it: the manifold from which the homology of the knot is computed
and the surface that splits the homology into summands.  The exterior has two meridional sutures,
the surface of its closure has positive genus, and the auxiliary surface has a non-separating curve.
The closed-up Seifert surface is given by a dual function.  If the knot bounds no surface, then the
empty set takes the place of the Seifert surface, and the homology is not split.

The strip that closes up the Seifert surface may wind round the auxiliary surface, which changes the
class of the closed surface.  For a knot of the 3-sphere and an annulus as auxiliary surface any two
choices differ by a diffeomorphism of the closed manifold that is the identity on the exterior.

One such closure is the exterior with `F × S¹` attached, for a torus `F` with one hole; by
`GaugeAnalysis.IsPreferredClosure` it is told from the others.  The line bundle belongs to the instanton
data and is chosen in `InstantonFloer.Admissible.KnotData`, and theories that need genus at least
two ask for it where the closure is used.  If `Z` is disconnected, outside the source's domain, then
the exterior has closed components, so it is not balanced.

See more: kronheimer-mrowka-knots-sutures-excision p.45 ; kronheimer-mrowka-knots-sutures-excision p.19 ; kronheimer-mrowka-knots-sutures-excision p.27 ; kronheimer-mrowka-knots-sutures-excision p.48
Convention: with the closed-up Seifert surface Σ̄ of pp. 27 and 48, which grades the homology, given by its dual `cappedDual`; if K bounds none, ∅ and the constant -1 are a default; any closure as on p. 19 of genus ≥ 1 generalises Y₁, the one by an annulus; t₀ is in `KnotData`; without `oZ`, Z is S³, the boundary of the unit ball; all closures give the homology; genus one suffices for instantons; t₀, the marked point, belongs to the line bundle. In full: any closure of the exterior as on p. 19, of genus one or more, generalises Y₁, the one by an annulus; the marked point t₀ belongs to the line bundle, which `KnotData` adds; the Seifert surface is closed up by its dual `cappedDual`; without `oZ`, Z is the 3-sphere, boundary of the unit ball; the class of Σ̄ in Y₁ is fixed up to diffeomorphisms over the exterior, as the product structure of the attached piece F × S¹ is. -/
structure KnotClosure (K : Knot.Link (𝓡 3) Z 1)
    (oZ : Manifold.Orientation (𝓡 3) Z := by exact Manifold.sphereOrientation 3) where
  /-- The exterior. -/
  M : Type
  /-- Its topology. -/
  [topM : TopologicalSpace M]
  /-- Its charts. -/
  [chartedM : ChartedSpace (EuclideanHalfSpace 3) M]
  /-- It is smooth. -/
  [manifoldM : IsManifold (𝓡∂ 3) ∞ M]
  /-- It is compact. -/
  [compactM : CompactSpace M]
  /-- It is Hausdorff. -/
  [t2M : T2Space M]
  /-- Its orientation. -/
  orientationM : Manifold.Orientation (𝓡∂ 3) M
  /-- Its sutures. -/
  sutures : SuturedManifold orientationM
  /-- The inclusion in the manifold of the knot. -/
  inclusion : M → Z
  /-- The closed manifold. -/
  Y : Type
  /-- Its topology. -/
  [topY : TopologicalSpace Y]
  /-- Its charts. -/
  [chartedY : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  /-- It is smooth. -/
  [manifoldY : IsManifold (𝓡 3) ∞ Y]
  /-- It is Hausdorff. -/
  [t2Y : T2Space Y]
  /-- It is compact. -/
  [compactY : CompactSpace Y]
  /-- Its orientation. -/
  orientation : Manifold.Orientation (𝓡 3) Y
  /-- The closure. -/
  closure : sutures.Closure orientation
  /-- The Seifert surface, if the knot bounds a surface. -/
  seifertSurface : Set Z
  /-- The function dual to the capped surface. -/
  cappedDual : Y → ℂ
  /-- It is the exterior of the knot with two meridional sutures. -/
  isKnotExterior : sutures.IsKnotExterior K inclusion oZ
  /-- The surface of the closure has positive genus. -/
  genus_pos : 0 < closure.genus
  /-- The auxiliary surface has a non-separating curve. -/
  hasNonseparatingCurve : closure.HasNonseparatingCurve
  /-- If the knot bounds a surface, then the function is dual to the Seifert surface capped off. -/
  isSeifertCapping [Fact (∃ F, Knot.IsSeifertSurface K F)] :
    closure.IsSeifertCapping K inclusion seifertSurface cappedDual oZ
  /-- If it bounds none, then the surface is empty, and so is the fibre of the function over `1`. -/
  eq_empty : (∀ F, ¬ Knot.IsSeifertSurface K F) → seifertSurface = ∅ ∧ ∀ y, cappedDual y = -1 := by
    exact fun h => absurd (Knot.exists_isSeifertSurface_sphere _) (not_exists.2 h)

namespace KnotClosure

variable {K : Knot.Link (𝓡 3) Z 1} {oZ : Manifold.Orientation (𝓡 3) Z} (C : KnotClosure K oZ)

/-- The topology of the exterior. -/
instance instTopM : TopologicalSpace C.M :=
  C.topM

/-- The charts of the exterior. -/
instance instChartedM : ChartedSpace (EuclideanHalfSpace 3) C.M :=
  C.chartedM

/-- The smooth structure of the exterior. -/
instance instManifoldM : IsManifold (𝓡∂ 3) ∞ C.M :=
  C.manifoldM

/-- The compactness of the exterior. -/
instance instCompactM : CompactSpace C.M :=
  C.compactM

/-- The separation of the exterior. -/
instance instT2M : T2Space C.M :=
  C.t2M

/-- The topology of the closed manifold. -/
instance instTopY : TopologicalSpace C.Y :=
  C.topY

/-- The charts of the closed manifold. -/
instance instChartedY : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.Y :=
  C.chartedY

/-- The smooth structure of the closed manifold. -/
instance instManifoldY : IsManifold (𝓡 3) ∞ C.Y :=
  C.manifoldY

/-- The separation of the closed manifold. -/
instance instT2Y : T2Space C.Y :=
  C.t2Y

/-- The compactness of the closed manifold. -/
instance instCompactY : CompactSpace C.Y :=
  C.compactY

end KnotClosure

end Sutured

/-- Every knot of the 3-sphere bounds a surface. -/
instance Supplements.fact_exists_isSeifertSurface
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Fact (∃ F, Knot.IsSeifertSurface K F) :=
  ⟨Knot.exists_isSeifertSurface_sphere K⟩
