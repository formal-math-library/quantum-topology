import Canon.Skein.MultiCurve.DehnThurston
import Canon.Topology.ManifoldGraph.Basic

open Set Topology
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
  [ChartedSpace H S] (B : Finset S)

/-- A parametrised pants decomposition of the oriented surface `(S, o)`: a
`ParametrizedPantsDecomposition` whose annulus charts are orientation preserving.

This follows the parametrised pants decompositions of Przytycki–Sikora, Skein algebras of
surfaces, §2, p. 9.
Regime: the source has an oriented topological surface and homeomorphisms; here `S` carries the
smooth orientation `o`, and a chart is orientation preserving when, at every point of the open
annulus `S¹ × (-1, 1)`, its derivative carries `(∂θ, ∂h)` to a positive basis for `o`; this
asks the model space to have dimension `2` wherever an annulus exists.
Not claimed: that each pants chart is orientation preserving (the source gives no orientation
for the pants charts, and they are topological embeddings only, with no derivative to compare).

See more: Przytycki–Sikora, Skein algebras of surfaces, §2, p. 9.
Catalogue: qt-def-dehn-thurston-coordinates-2. -/
structure OrientedParametrizedPantsDecomposition (o : ManifoldOrientation I S) extends
    ParametrizedPantsDecomposition I S B where
  /-- Each annulus chart `(θ, h) ↦ annulus i (e^{iθ}, h)` is orientation preserving on the open
  annulus: its derivative carries `(∂θ, ∂h)` to a basis positively oriented for `o`. -/
  annulus_preserving : ∀ i, ∀ θ : ℝ, ∀ h ∈ Ioo (-1 : ℝ) 1, ∃ hE : Module.finrank ℝ E = 2,
    ∀ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      b.orientation = o.toFun (annulus i (Circle.exp θ, h)) →
      0 < b.det fun k ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I
        (fun p : ℝ × ℝ ↦ annulus i (Circle.exp p.1, p.2)) (θ, h)
          (![(1, 0), (0, 1)] (Fin.cast hE k))
