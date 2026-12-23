/-
Plumbing of pointed curves along glueing data of marked surfaces.
-/
import Canon.Bordism.MarkedGlueing
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.TopologicalTheories.ConformalBlocks.Periods

/-!
# Plumbing of pointed curves

When a marked surface `S'` is the glueing of `S` at `(p, q)`, a pointed curve on `S` whose
coordinates `ξ` at `p` and `η` at `q` turn the glueing map into complex conjugation of directions
gives, for each small `t > 0`, curves on `S'`: the two discs are replaced by the annulus
`ξ η = t`.  The glueing data say how the annulus lies in `S'` up to isotopy, and so leave no Dehn
twist along the seam free.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.IsAdapted`: curves adapted to a glueing map.
* `FarTopology.ConformalBlocks.PointedCurve.IsPlumbed`: the plumbed curves.
-/

noncomputable section

open BordismB Metric Set
open scoped Manifold Topology ComplexConjugate

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The pointed curve is **adapted to the glueing map** `g` from `p` to `q`: at the two points
`g` takes each direction to the complex conjugate one in the coordinates, so that the product of
the two coordinates along directions which `g` matches is positive. -/
def IsAdapted (c : PointedCurve S m)
    (g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))) : Prop :=
  ∀ (v : TangentSpace (𝓡 2) (p : S.surface.carrier)) (hv : v ≠ 0)
    (v' : TangentSpace (𝓡 2) (q : S.surface.carrier)) (hv' : v' ≠ 0),
    g (rayOfNeZero ℝ v hv) = rayOfNeZero ℝ v' hv' →
      ∃ r : ℝ, 0 < r ∧ coordinateDifferential (c.coord (Sum.inl p)) p v *
        coordinateDifferential (c.coord (Sum.inl q)) q v' = r

/-- The points at which the coordinate at the point `i` takes values in `U`. -/
def coordPreimage (c : PointedCurve S m) (i : PointIndex S m) (U : Set ℂ) : Set S.surface.carrier :=
  c.coordDomain i ∩ c.coord i ⁻¹' U

/-- The closed discs of radius `δ` in the coordinates at `p` and at `q` lie in the coordinates,
are disjoint and hold no other point. -/
def IsPlumbingRadius (c : PointedCurve S m) (p q : S.points) (δ : ℝ) : Prop :=
  0 < δ ∧
    closedBall 0 δ ⊆ (c.insertion.coord (Sum.inl p)).target ∧
    closedBall 0 δ ⊆ (c.insertion.coord (Sum.inl q)).target ∧
    Disjoint (c.coordPreimage (Sum.inl p) (closedBall 0 δ))
      (c.coordPreimage (Sum.inl q) (closedBall 0 δ)) ∧
    ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q →
      c.point i ∉ c.coordPreimage (Sum.inl p) (closedBall 0 δ) ∪
        c.coordPreimage (Sum.inl q) (closedBall 0 δ)

/-- The pointed curve `c'` on the glued surface is **plumbed** from the curve `c` with the
parameter `t > 0`: it is the conformal sewing of `c` at `p` and `q` by `ξ η = t`, for the
coordinates `ξ` at `p` and `η` at `q`.  For radii `0 < ρ < δ`, the collapse is
holomorphic outside the discs of radius `ρ` and carries the points and coordinates of `c'` to
those of `c`, and on the band over the discs of radius `δ` a coordinate `w` onto the annulus
`t / δ < |w| < δ` is `ξ` where `ρ < |ξ|` and `t / η` where `ρ < |η|`, so that `√t ≤ ρ`.  The
argument of `w` stays less than a half turn away from that of `ξ`, from that of `1 / η` and, on
the seam, from that of the direction at `p`, which pins the marking up to isotopy.

The sources construct the sewn curve: they remove the discs `|ξ| < √t` and `|η| < √t` and join the
two circles by `ξ η = t`.  Every `c'` plumbed from `c` is this curve
(`PointedCurve.IsPlumbed.exists_homeomorph_sewn`).  For an adapted `c` it is unique up to isotopy
(`PointedCurve.IsPlumbed.exists_isImage_isotopic`).  For `t` below the square of a radius of
disjoint discs it exists if and only if the component of `p` or that of `q` has another point
(`PointedCurve.exists_isPlumbed_iff`), as every component of `c'` needs a point.

See more: andersen-ueno-rt-from-cft p.22 ; entries p.4372
See more: Andersen, Ueno (2007), Geometric construction of modular functors from conformal field theory, Sections 6 and 7
See more: Andersen, Ueno, Geometric construction of modular functors from conformal field theory,
arXiv:math/0306235, Section 12 (after Tsuchiya, Ueno, Yamada, 1989); Daskalopoulos, Wentworth,
Harmonic Maps and Teichmüller Theory, arXiv:math/0604403
Convention: conformal sewing of one curve at two of its points: the discs `|ξ| < √t` and `|η| < √t` are removed and their circles joined by `ξ η = t`, that is `z z' = 1` for `z = √t / ξ`, `z' = √t / η`; two surfaces are sewn as one disjoint union; given as a relation between the curve and each curve so obtained, that is any curve with this structure on the glued surface, marked up to isotopy; it refines a glueing of marked surfaces and is not that glueing; `t` is real and positive, as the glueing fixes the seam; meant for curves adapted to `g`. -/
def IsPlumbed (G : S.Glueing p q g S') (c : PointedCurve S m) (t : ℝ) (c' : PointedCurve S' m) :
    Prop :=
  0 < t ∧ ∃ (δ ρ : ℝ) (w : S'.surface.carrier → ℂ), ρ ∈ Ioo 0 δ ∧
    c.IsPlumbingRadius p q δ ∧
    (∀ y, G.collapse y ∉ c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
        c.coordPreimage (Sum.inl q) (closedBall 0 ρ) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
        (M' := c.complexStructure.Curve) G.collapse y) ∧
    (let band := G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ))
    BijOn w band {z | t / δ < ‖z‖ ∧ ‖z‖ < δ} ∧ c'.complexStructure.IsHolomorphicOn w band) ∧
    (∀ y, G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ \ closedBall 0 ρ) →
      w y = c.coord (Sum.inl p) (G.collapse y)) ∧
    (∀ y, G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ \ closedBall 0 ρ) →
      w y = t / c.coord (Sum.inl q) (G.collapse y)) ∧
    (∀ y ∉ range G.seam,
      (G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ) →
        w y * conj (c.coord (Sum.inl p) (G.collapse y)) ∈ Complex.slitPlane) ∧
      (G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ) →
        w y * c.coord (Sum.inl q) (G.collapse y) ∈ Complex.slitPlane)) ∧
    (∀ (v : TangentSpace (𝓡 2) (p : S.surface.carrier)) (hv : v ≠ 0),
      w (G.seam (rayOfNeZero ℝ v hv)) * conj (coordinateDifferential (c.coord (Sum.inl p)) p v) ∈
        Complex.slitPlane) ∧
    (∀ (y : S'.points) (x : S.points), G.collapse y = x →
      c'.coord (Sum.inl y) =ᶠ[𝓝 (y : S'.surface.carrier)]
        c.coord (Sum.inl x) ∘ G.collapse) ∧
    ∀ k, c'.point (Sum.inr k) ∉ range G.seam ∧
      G.collapse (c'.point (Sum.inr k)) = c.point (Sum.inr k) ∧
      c'.coord (Sum.inr k) =ᶠ[𝓝 (c'.point (Sum.inr k))] c.coord (Sum.inr k) ∘ G.collapse

end FarTopology.ConformalBlocks.PointedCurve

end
