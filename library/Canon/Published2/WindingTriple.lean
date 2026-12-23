/-
Winding the longitude of a knot around its meridian, and the triple diagrams of surgeries.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.Moves
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Published2.DehnTwist.Band
import Canon.Published2.HamiltonianTranslate
import Canon.Published2.SmallTranslate

/-!
# Winding regions and the triple diagrams of surgeries

A knot in a three-manifold has Heegaard diagrams `(Σ, α, β)` in which one of the circles of `β` is a
meridian `μ` of the knot.  A longitude `λ` is then a closed curve on `Σ` that crosses `μ` once and
misses the other circles of `β`.  A surgery on the knot replaces `μ` by a curve `n μ + λ`, which
runs along `λ` and winds `n` times around `μ` in an annulus about it, the winding region.  The other
circles of `β` are moved a little, and this gives a family `γ` with `(Σ, α, γ)` a diagram of the
surgered manifold.  Holomorphic triangles of the triple diagram `(Σ, α, γ, β)` with a corner at the
top generator `Θ` of `γ` and `β` compare the surgered manifold with the first one.

The sign of `n` needs an orientation.  The surface `Σ` is the boundary of the handlebody of `α`, the
boundary of a neighbourhood of the knot has the opposite orientation along `μ` and `λ`, and there
`μ · λ = 1`.  So the curves are oriented by `λ · μ = 1` on `Σ`.

## Main definitions

* `Published2.WindingTriple.WindingRegion a b`: a winding region with a longitude.
* `Published2.WindingTriple.WindingRegion.IsWindingCurve`: the curves `n μ + λ`.
* `Published2.WindingTriple.WindingRegion.IsWindingFamily`: the families `γ`.
* `Published2.WindingTriple.WindingRegion.IsPositive`: the regions with `λ · μ = 1`.
* `Published2.WindingTriple.SurgeryTriple n`: the triple diagrams `(Σ, α, γ, β)`.
* `Published2.WindingTriple.HasTopDegree D θ`: the generator `θ` has the highest degree.
-/

open scoped Manifold ContDiff Real

namespace Published2.WindingTriple

open Set DehnTwist FloerAnalysis

section

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ}

/-- A *winding region* of a Heegaard diagram of a knot with the circles `a` and `b`: one of the
circles `b` is the meridian of the knot, the region is an annulus around it, and a longitude of the
knot is given.  The region meets no other circle of `b`.  The longitude is a smoothly embedded
circle that misses the other circles of `b`.  It crosses the region once and straight, along a
segment, and so do the arcs in which the circles `a` cross the region.

See more: ozsvath-szabo-knot-invariants p.23 ; ozsvath-szabo-knot-invariants p.8 ; ozsvath-szabo-knot-floer-rational-surgeries p.24
Convention: the circles `a` cross the region in segments, as in the source's pictures: a narrow annulus can be parametrised so; the region is the image of `S¹ × [0, 1]`, the meridian that of `S¹ × {1/2}`, and it need not preserve an orientation. -/
structure WindingRegion (a b : Fin d → Circle → S) where
  /-- The index of the meridian among the circles `b`. -/
  meridian : Fin d
  /-- The annulus around the meridian. -/
  band : AnnularBand 𝓘(ℝ, ℂ) S
  /-- The longitude. -/
  longitude : Circle → S
  /-- The place in the annulus where the longitude crosses it. -/
  angle : Circle
  /-- The meridian is the core of the annulus. -/
  range_core : range band.core = range (b meridian)
  /-- The annulus misses the other circles `b`. -/
  disjoint_band : ∀ j ≠ meridian, Disjoint (range band) (range (b j))
  /-- The circles `a` cross the annulus in finitely many segments. -/
  exists_inter_band : ∀ i, ∃ Z : Set Circle, Z.Finite ∧
    range (a i) ∩ range band = band '' (Z ×ˢ univ)
  /-- The longitude is a smoothly embedded circle. -/
  isSmoothEmbedding_longitude : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ longitude
  /-- The longitude misses the other circles `b`. -/
  disjoint_longitude : ∀ j ≠ meridian, Disjoint (range longitude) (range (b j))
  /-- The longitude crosses the annulus in one segment. -/
  longitude_inter_band : range longitude ∩ range band = band '' ({angle} ×ˢ univ)

/-- The closed curve `c` *winds `n` times around the meridian* and runs along the longitude, so that
it is a curve `n μ + λ`: it is a smoothly embedded circle that agrees with the longitude off the
winding region; and in the region, where the longitude goes straight up at one angle, the curve
turns by the angle `2π n f(t)` on its way up to the height `t`, where `f` increases from `0` to `1`.

See more: ozsvath-szabo-knot-invariants p.23 ; ozsvath-szabo-knot-floer-integer-surgeries p.20
Convention: the sign of `n` refers to the parametrisation of the region; the function `f` is continuous and need not be strictly increasing. -/
def WindingRegion.IsWindingCurve {a b : Fin d → Circle → S} (R : WindingRegion a b) (n : ℤ)
    (c : Circle → S) : Prop :=
  Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
    range c \ range R.band = range R.longitude \ range R.band ∧
    ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧ f 0 = 0 ∧ f 1 = 1 ∧
      range c ∩ range R.band =
        range fun t : Icc (0 : ℝ) 1 => R.band (R.angle * Circle.exp (2 * π * n * f t), t)

/-- The circles `c` are a *winding family* with `n` turns, away from the set `avoid`: the meridian
is replaced by a curve that runs along the longitude and winds `n` times around the meridian, and
every other circle of `b` by a small Hamiltonian translate that crosses it twice, off the remaining
circles `b` and `c`.

For `n = 0` the meridian is replaced by the longitude.

See more: ozsvath-szabo-knot-invariants p.23 ; ozsvath-szabo-knot-floer-integer-surgeries p.20 -/
def WindingRegion.IsWindingFamily {a b : Fin d → Circle → S} (R : WindingRegion a b) (avoid : Set S)
    (n : ℤ) (c : Fin d → Circle → S) : Prop :=
  R.IsWindingCurve n (c R.meridian) ∧ ∀ j ≠ R.meridian,
    let A := avoid ∪ ⋃ i ≠ j, (range (b i) ∪ range (c i))
    IsSmallTranslate A (b j) (c j) ∧ IsHamiltonianTranslate A (b j) (c j)

/-- The winding region is *positive*: the direction in which it goes up and the one in which its
angles increase are, in this order, a positive frame of the surface.  So the longitude `λ` on its
way up crosses the meridian `μ`, run by increasing angles, with the sign `λ · μ = 1`. -/
def WindingRegion.IsPositive {a b : Fin d → Circle → S} (R : WindingRegion a b) : Prop :=
  IsOrientationPreservingOn
    (fun z : ℂ => R.band (Circle.exp z.im, projIcc 0 1 zero_le_one z.re)) {z | z.re ∈ Ioo 0 1}

end

attribute [local instance] HeegaardFloer.SmoothEmbedding.isManifold_real

/-- The *triple diagram of the surgery* along the slope `n μ + λ` on a knot `K` in a three-manifold
`Y`: a pointed triple diagram `(Σ, α, γ, β, w)` with a positive winding region of the diagram
`(Σ, α, β)` of `Y`, whose family `γ` is a winding family with `n` turns.  So `(Σ, α, γ)` is a
diagram of the surgered manifold `Y_{n μ + λ}(K)`.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.24 ; ozsvath-szabo-knot-floer-integer-surgeries p.20 ; ozsvath-szabo-knot-invariants p.23
Convention: the families are in the order of the corners of the triangles, from the surgered manifold `(Σ, α, γ)` to the first one `(Σ, α, β)`; any number of basepoints; the last page orients the meridian the other way: its triple with `p μ + λ`, for `Y_{-p}(K)`, is the one here with `n = -p`. -/
structure SurgeryTriple (n : ℤ) extends MultiDiagram 3 where
  /-- The winding region. -/
  region : WindingRegion (curve 0) (curve 2)
  /-- The longitude crosses the meridian with the sign `λ · μ = 1`. -/
  isPositive : region.IsPositive
  /-- The second family is a winding family. -/
  isWindingFamily : region.IsWindingFamily (range w) n (curve 1)

/-- The generator `θ` of the pointed diagram `D` is the *top generator*: its degree is higher than
that of every other generator.  For the families `γ` and `β` of the triple diagram of a surgery this
is the generator `Θ` that represents the class of highest degree.

See more: ozsvath-szabo-holomorphic-disks p.80 ; ozsvath-szabo-knot-invariants p.10
Convention: the degree is the relative Maslov grading `FloerAnalysis.PointedDiagram.HasDegreeDifference`; meant for diagrams of connected sums of copies of `S¹ × S²`, as `γ` and `β` give, where every generator has exactly one degree relative to `θ`. -/
def HasTopDegree (D : PointedDiagram) (θ : D.Generator) : Prop :=
  ∀ y, y ≠ θ → ∃ m, 0 < m ∧ D.HasDegreeDifference θ y m

end Published2.WindingTriple
