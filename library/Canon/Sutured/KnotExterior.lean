/-
The exterior of a knot as a sutured manifold and the capping of Seifert surfaces in its closures.
-/
import Canon.Knot.Seifert
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.Sutured.Closure

/-!
# The exterior of a knot as a sutured manifold

Removing an open tube about a knot from a closed oriented 3-manifold and putting two annuli about
meridians on the torus that is left gives the sutured manifold from which knot homologies are
made.  In a closure of it a Seifert surface of the knot extends to a closed surface: the part of it
outside the tube is completed by a strip `[-1, 1] × a`, for an arc `a` of the auxiliary surface
that joins its two boundary circles.  As the class of such a surface enters only through its dual,
it is recorded by a circle-valued function of which it is a regular fibre, as the surface of the
closure is.

## Main definitions

* `Sutured.SuturedManifold.IsKnotExterior γ K j oZ`: by the map `j`, `(M, γ)` is the exterior of the
  knot `K` of the oriented manifold `(Z, oZ)` with two meridional sutures.
* `Sutured.SuturedManifold.Closure.IsSeifertCapping C K j F θ oZ`: the function `θ` is dual to the
  Seifert surface `F` capped off inside the closure `C`.

The orientation `oZ` may be left out for the 3-sphere, which then has its standard one.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]

/-- By the map `j` the sutured manifold `(M, γ)` is the exterior of the knot `K` of the oriented
3-manifold `(Z, oZ)` with two meridional sutures: `j` is a smooth embedding that preserves
orientation and whose image is the exterior of a tube about `K`, there are two annuli and no tori,
and `j` carries each suture onto a meridian circle of the tube.

See more: kronheimer-mrowka-knots-sutures-excision p.45
Convention: `Z` is closed, being covered by `M` and a closed tube; the tube is some smooth tubular neighbourhood, of either handedness; without `oZ` the 3-sphere is meant, oriented as the boundary of the unit ball. 
Convention: the two sutures bound the annulus `R₊`, so as its boundary they are opposite meridians. -/
def IsKnotExterior [IsManifold (𝓡 3) ∞ Z] (γ : SuturedManifold o) (K : Knot.Link (𝓡 3) Z 1)
    (j : M → Z)
    (oZ : Manifold.Orientation (𝓡 3) Z := by exact Manifold.sphereOrientation 3) : Prop :=
  ∃ T : Knot.Tube K, IsEmbedding j ∧ ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j ∧
    o.Preserves oZ j ∧ range j = T.exterior ∧
      γ.numAnnuli = 2 ∧ γ.tori = ∅ ∧
        ∀ i, ∃ t₀ : ℝ, j '' range (γ.suture i) = T 0 '' ({t₀} ×ˢ Metric.sphere (0 : ℂ) 1)

/-- The set `F` meets the closed solid torus of the tube `T` in one radius at each point of the
core, as a surface with boundary the knot meets a thin tube. -/
def MeetsTubeInRadii {K : Knot.Link (𝓡 3) Z 1} (T : Knot.Tube K) (F : Set Z) : Prop :=
  ∃ σ : ℝ → Circle, Continuous σ ∧ Function.Periodic σ (2 * Real.pi) ∧
    ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (T 0 (t, w) ∈ F ↔ w = (‖w‖ : ℂ) * (σ t : ℂ))

/-- The circle-valued function `g` on `M`, which `j` maps to the exterior of the tube `T`, turns
once, positively, around every meridian circle that links the oriented knot positively, `T` being
positive. -/
def TurnsPositively {K : Knot.Link (𝓡 3) Z 1} (T : Knot.Tube K) (j : M → Z) (g : M → ℂ) : Prop :=
  ∀ (t₀ : ℝ) (c : ℝ → M) (φ : ℝ → ℝ), Continuous φ →
    (∀ s, j (c s) = T 0 (t₀, Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I))) →
    (∀ s, g (c s) = Complex.exp ((2 * Real.pi * φ s : ℝ) * Complex.I)) →
      ∀ s, φ (s + 1) = φ s + 1

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  [CompactSpace Y] [BoundarylessManifold I Y]

/-- The function `θ` is dual to the Seifert surface `F` of the knot `K` capped off inside the
closure `C` of its exterior `j : M → Z` with two meridional sutures: there are a positive tube with
this exterior, which `F` meets in radii, and an arc `a` of the auxiliary surface from one boundary
circle to the other, such that `θ` has as regular fibre over `1` the union of the part of `F` in `M`
and of `[-1, 1] × a`, and turns once, positively, around every meridian circle that links the
oriented knot positively.

See more: kronheimer-mrowka-knots-sutures-excision p.27 ; kronheimer-mrowka-knots-sutures-excision p.48
Convention: `C` is any closure, as `Y₁(Z, K)` and `Ỹ` are; there `F × {q'}` is the strip over `a` with a collar of `∂Σ`, as the gluing joins the ends and the union is a regular fibre; the surface is given by its dual function; the arc is a topological embedding; default of `oZ` as for `IsKnotExterior`. -/
def Closure.IsSeifertCapping [IsManifold (𝓡 3) ∞ Z] {γ : SuturedManifold o}
    {oY : Manifold.Orientation I Y} (C : γ.Closure oY) (K : Knot.Link (𝓡 3) Z 1) (j : M → Z)
    (F : Set Z) (θ : Y → ℂ)
    (oZ : Manifold.Orientation (𝓡 3) Z := by exact Manifold.sphereOrientation 3) : Prop :=
  ∃ (T : Knot.Tube K) (a : C(unitInterval, C.T)),
    (range j = T.exterior ∧ T.PreservesOrientation oZ) ∧
      ((γ.IsKnotExterior K j oZ ∧ Knot.IsSeifertSurface K F) ∧ MeetsTubeInRadii T F) ∧
      (IsEmbedding a ∧ (∀ s, a s ∈ TopManifold.boundary 2 C.T ↔ s = 0 ∨ s = 1) ∧
        ∃ i k, i ≠ k ∧ a 0 ∈ range (C.edge i) ∧ a 1 ∈ range (C.edge k)) ∧
      (ContMDiff I 𝓘(ℝ, ℂ) ∞ θ ∧ (∀ y, ‖θ y‖ = 1) ∧
        (∀ y, θ y = 1 ↔ y ∈ C.inclM '' (j ⁻¹' F) ∪ C.inclT '' {p | p.2 ∈ range a}) ∧
        ∀ y, θ y = 1 → Manifold.angularForm I θ y ≠ 0) ∧
      TurnsPositively T j fun x => θ (C.inclM x)

end Sutured.SuturedManifold
