/-
Dehn-Thurston coordinates on a closed surface cut into pairs of pants: the stable coordinates
and the region cut out by a sum of intersection numbers.
-/
import Canon.Skein.Algebra.DegreeMap
import Canon.Skein.Surface.DehnThurstonParameter
import Canon.Surface.Intersection
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Coordinates of simple diagrams on a closed surface

A coordinate datum is a surface glued from pairs of pants and annuli, one annulus for every
pants curve.  The elementary multicurves `GluedPantsDecomposition.dehnMulticurve v` are the
standard simple diagrams, and a simple diagram has the coordinates `v` when it is isotopic to
the one of `v`.

The dual graph of the datum runs at the angle `π` across every annulus, opposite to the window
which the elementary multicurves use, and inside every pair of pants it is the tripod missed by
the triangular model arcs.  So the boundary of a regular neighbourhood of the dual graph is the
elementary multicurve with all lengths `2` and all twists `0`.

The surface is oriented so that on every annulus the angle followed by the height is positive.
A positive twist coordinate is then a right-handed twist.

## Main definitions

* `GluedPantsDecomposition.IsStableCoordinate`: the stable Dehn-Thurston coordinate.
* `GluedPantsDecomposition.IsTotalIntersectionFunction`: the piecewise rational linear function
  which adds up the intersection numbers with a determining family of curves.
* `DehnThurston.intersectionRegion`: the points of the infinite sector where it is at most `1`.
-/

noncomputable section

open Set Filter Topology Real

namespace DehnThurston

/-- The value at `x` of the linear form with the rational coefficients `c`. -/
def rationalForm {ι : Type*} (c : (ι → ℚ) × (ι → ℚ)) (x : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  (∑ᶠ i, (c.1 i : ℝ) * x.1 i) + ∑ᶠ i, (c.2 i : ℝ) * x.2 i

/-- A real function of finitely many pairs of real variables is piecewise rational linear: it
is continuous, and away from finitely many rational hyperplanes it agrees, on every connected
component, with a linear form with rational coefficients. -/
def IsPiecewiseRationalLinear {ι : Type*} (f : (ι → ℝ) × (ι → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ (N : ℕ) (c : Fin N → (ι → ℚ) × (ι → ℚ)), (∀ i, c i ≠ 0) ∧
    ∀ x ∈ {y | ∀ i, rationalForm (c i) y ≠ 0}, ∃ a : (ι → ℚ) × (ι → ℚ),
      ∀ y ∈ connectedComponentIn {y | ∀ i, rationalForm (c i) y ≠ 0} x, f y = rationalForm a y

/-- The element `μ` is a sum over `O` of coordinates weighted by the numbers `I o`: each `I o` is
a natural number `m o`, each `o` of nonzero weight has a coordinate `w o`, and `μ = ∑ m o • w o`.
A summand of weight `0` contributes nothing and needs no coordinate. -/
def IsWeightedSum {β G : Type*} [AddCommGroup G] (O : Set β) (I : β → ℕ∞)
    (coord : β → G → Prop) (μ : G) : Prop :=
  ∃ (m : β → ℕ) (w : β → G), (∀ o ∈ O, I o = m o ∧ (m o ≠ 0 → coord o (w o))) ∧
    μ = ∑ᶠ o ∈ O, m o • w o

/-- For every sufficiently large `k` the element `k • μ + η` is a coordinate of the `k`-th term
of a sequence. -/
def IsAffineTail {G : Type*} [AddCommGroup G] (coord : ℕ → G → Prop) (μ η : G) : Prop :=
  ∀ᶠ k in atTop, coord k (k • μ + η)

/-- The homeomorphism `h` is a composite of right-handed twists about the members of `O`: there
are disjoint annuli with these members as cores, on each of which `h` is the full twist, and `h`
is the identity outside them.  Handedness is read in charts `point j θ s`, in which `θ` followed
by `s` is positive: near one point of each core the core runs with `s` and the transversal
segment of the annulus runs against `θ`. -/
def IsTwistFamily {X J : Type*} [TopologicalSpace X] (O : Set (Set X)) (point : J → ℝ → ℝ → X)
    (h : X ≃ₜ X) : Prop :=
  ∃ e : O → Circle × unitInterval → X, (∀ o, IsEmbedding (e o)) ∧
    (Pairwise fun o o' ↦ Disjoint (range (e o)) (range (e o'))) ∧
    (∀ o, e o '' {p | (p.2 : ℝ) = 1 / 2} = o.1) ∧
    (∀ o, ∃ (j : J) (c : Circle) (φ ε : ℝ), 0 < ε ∧
      ∀ u ∈ Ioo (-ε) ε, ∀ τ ∈ Ioo (-ε) ε,
        e o (c * Circle.exp u, Set.projIcc 0 1 zero_le_one (1 / 2 + τ)) =
          point j (φ - τ) (1 / 2 + u)) ∧
    (∀ o z t, h (e o (z, t)) = e o (z * Circle.exp (2 * π * (t : ℝ)), t)) ∧
    ∀ x, (∀ o, x ∉ range (e o)) → h x = x

/-- The points of the infinite sector at which `h` is at most `1`. -/
def sectorSublevel {ι : Type*} (h : (ι → ℝ) × (ι → ℝ) → ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {x | x ∈ infiniteSector ι ∧ h x ≤ 1}

end DehnThurston

namespace GluedPantsDecomposition

variable {X : Type*} [TopologicalSpace X] (D : GluedPantsDecomposition X)

/-- The datum describes a closed connected surface of genus at least two with a dual graph
without loops: both sides of every annulus are glued to pairs of pants, the dual graph is
connected, and the three boundary circles of a pair of pants go to three different annuli. -/
def IsCoordinateDatum : Prop :=
  (∀ j, D.gluing.IsInternalEdge j) ∧
    (∀ p q, Relation.ReflTransGen
      (fun a b ↦ ∃ k l, (D.gluing.glue (a, k)).1 = (D.gluing.glue (b, l)).1) p q) ∧
    ∀ p, Function.Injective fun k ↦ (D.gluing.glue (p, k)).1

/-- The point of angle `θ` and height `s` on the annulus `j` of the datum; the height is clamped
to the segment from `0` to `1`. -/
def annulusPoint (j : D.gluing.Annuli) (θ s : ℝ) : X :=
  D.homeomorph.symm
    (Quot.mk _ (.inr ⟨j, Circle.exp θ, Set.projIcc 0 1 zero_le_one s⟩))

/-- The pants curve of the annulus `j`: the elementary multicurve of length `0` everywhere and
twist `1` at `j`, which is the core of that annulus. -/
def coreCurve (j : D.gluing.Annuli) : Set X :=
  open Classical in D.dehnMulticurve (0, Pi.single j 1)

/-- The integral coordinates of a pair of lengths and twists. -/
def toIntCoordinate (v : (D.gluing.Annuli → ℕ) × (D.gluing.Annuli → ℤ)) :
    (D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ) :=
  (fun j ↦ (v.1 j : ℤ), v.2)

/-- The set `α` is a simple diagram with the Dehn-Thurston coordinates `x`: these are an
admissible pair of lengths and twists, and `α` is isotopic to its elementary multicurve. -/
def HasCoordinates (α : Set X) (x : (D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ)) : Prop :=
  ∃ v ∈ D.gluing.dehnParameters,
    D.toIntCoordinate v = x ∧ Surface.IsotopicWithCompactSupport α (D.dehnMulticurve v)

/-- The boundary `Ω` of a regular neighbourhood of the dual graph: the elementary multicurve of
length `2` and twist `0` at every pants curve. -/
def omegaCurves : Set X :=
  D.dehnMulticurve (fun _ ↦ 2, 0)

/-- The components of `Ω`. -/
def omegaComponents : Set (Set X) :=
  connectedComponentIn D.omegaCurves '' D.omegaCurves

/-- The homeomorphism `h` is the composite of the right-handed Dehn twists about the components
of `Ω`, in the orientation in which angle followed by height is positive on every annulus. -/
def IsOmegaTwist (h : X ≃ₜ X) : Prop :=
  DehnThurston.IsTwistFamily D.omegaComponents D.annulusPoint h

/-- The pair `(μ, η)` is the stable Dehn-Thurston coordinate of the simple diagram `α` for the
coordinate datum `D`: `μ` is the sum over the components `o` of `Ω`, the boundary of the
neighbourhood of the dual graph, of `I(α, o)` times the coordinates of `o`; and for the composite
`h` of the right-handed Dehn twists about these components and every sufficiently large `k`, the
image of `α` under the `k`-th iterate of `h` has the coordinates `k • μ + η`.

The composite `h` is a homeomorphism that depends on the annuli around the components in which
the twists are made. The condition asks that there is such a composite, and that the coordinates
are `k • μ + η` for each of them.

See more: fkl-dimension-trace p.20
See more: fkl-dimension-trace p.15
See more: fkl-dimension-trace p.19
See more: fkl-dimension-trace p.20
Convention: datum: surface of model pants and annuli, indexed by annuli; dual graph at angle π in each, so Ω: the elementary multicurve of lengths 2, twists 0; twist right-handed for (angle, height) oriented +; coordinates: isotopy to an elementary multicurve, a relation, so η's existence, uniqueness unassumed.
-/
def IsStableCoordinate (α : Set X)
    (μη : ((D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ)) ×
      ((D.gluing.Annuli → ℤ) × (D.gluing.Annuli → ℤ))) : Prop :=
  D.IsCoordinateDatum ∧ (∃ x, D.HasCoordinates α x) ∧
    DehnThurston.IsWeightedSum D.omegaComponents (Surface.geometricIntersection α)
      D.HasCoordinates μη.1 ∧
    (∃ h, D.IsOmegaTwist h) ∧ ∀ h, D.IsOmegaTwist h →
      DehnThurston.IsAffineTail (fun k ↦ D.HasCoordinates ((⇑h)^[k] '' α)) μη.1 μη.2

/-- A determining family for the datum: three simple closed curves for every annulus, the first
of them the pants curve, such that a simple diagram is determined by its intersection numbers
with all of them. -/
def IsDeterminingFamily (P : D.gluing.Annuli × Fin 3 → Set X) : Prop :=
  D.IsCoordinateDatum ∧ (∀ j, P (j, 0) = D.coreCurve j) ∧
    (∀ i, ∃ γ : C(Circle, X), IsEmbedding γ ∧ range γ = P i) ∧
    InjOn (fun v i ↦ Surface.geometricIntersection (D.dehnMulticurve v) (P i))
      D.gluing.dehnParameters

/-- The function `h` is a total intersection-number function for the determining family `P`: it
is piecewise rational linear, and at the coordinates of every simple diagram its value is the
sum of the intersection numbers of that diagram with the curves of `P`. -/
def IsTotalIntersectionFunction (P : D.gluing.Annuli × Fin 3 → Set X)
    (h : (D.gluing.Annuli → ℝ) × (D.gluing.Annuli → ℝ) → ℝ) : Prop :=
  D.IsDeterminingFamily P ∧ DehnThurston.IsPiecewiseRationalLinear h ∧
    ∀ v ∈ D.gluing.dehnParameters, ∃ m : ℕ,
      h (fun j ↦ (v.1 j : ℝ), fun j ↦ (v.2 j : ℝ)) = m ∧
        ∑ᶠ i, Surface.geometricIntersection (D.dehnMulticurve v) (P i) = m

end GluedPantsDecomposition

/-- The total intersection-number function `h` of a determining family `P` and its region `Q`.
The function is piecewise rational linear and is the sum of the intersection numbers with the
curves of `P` at the coordinates of every simple diagram
(`GluedPantsDecomposition.IsTotalIntersectionFunction`); the region consists of the points of
the infinite sector of Dehn-Thurston coordinates at which it is at most `1`.

See more: fkl-dimension-trace p.29
See more: fkl-dimension-trace p.29
Convention: coordinates are indexed by the annuli of the datum, lengths first, and the family by three curves for each annulus, the pants curve first; the hyperplanes of a piecewise rational linear function have nonzero equations.
-/
def DehnThurston.intersectionRegion {X : Type*} [TopologicalSpace X]
    {D : GluedPantsDecomposition X} {P : D.gluing.Annuli × Fin 3 → Set X}
    {h : (D.gluing.Annuli → ℝ) × (D.gluing.Annuli → ℝ) → ℝ}
    (_hh : D.IsTotalIntersectionFunction P h) :
    Set ((D.gluing.Annuli → ℝ) × (D.gluing.Annuli → ℝ)) :=
  DehnThurston.sectorSublevel h
