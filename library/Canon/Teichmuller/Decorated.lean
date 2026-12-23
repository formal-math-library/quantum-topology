/-
Decorated Teichmüller space and Penner's signed lengths of arcs between horocycles.
-/
import Canon.Teichmuller.FiniteArea
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Decorated Teichmüller space

A punctured surface `S` is given with its inclusion `ι` in the closed surface; the punctures are
the points that `ι` misses.  A decoration of a finite-area hyperbolic metric chooses one
horocycle about each cusp, and is recorded by the lengths of the horocycles.  An arc between
punctures has a signed length: the length, along its geodesic, between the two horocycles.

## Main definitions

* `Teichmuller.IsCuspCoordinate ι p q g`: `g` moves the cusp at the puncture `q` to `∞`, of width
  one.
* `Teichmuller.liftedHorocycle g h`: a lift of the horocycle of length `h` in this coordinate.
* `Teichmuller.DecoratedSpace ι`: the decorated Teichmüller space.
* `Teichmuller.DecoratedSpace.HasSignedLength x A δ`, `signedLength x A`: the signed length of an
  arc.
* `Teichmuller.DecoratedSpace.IsRealAnalytic f`: real-analytic functions on it.
* `Teichmuller.DecoratedSpace.map h`: the action of a homeomorphism.
-/

open UpperHalfPlane Topology Filter
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] (ι : S → Sbar)

/-- The punctures of `S` in the closed surface: the points that `ι` misses. -/
abbrev Puncture : Type _ :=
  {q : Sbar // q ∉ Set.range ι}

/-- The matrix `g` is a coordinate at a cusp of the metric of `p` lying at the puncture `q`: the
points `p (g • z)` tend to `q` as `z` rises to infinity, the translation `z ↦ z + 1` is, in this
coordinate, a symmetry of `p`, and no shorter translation is one. -/
def IsCuspCoordinate (p : ℍ → S) (q : Puncture ι) (g : SL(2, ℝ)) : Prop :=
  Tendsto (fun z => ι (p (g • z))) atImInfty (𝓝 q.1) ∧
    (∀ z : ℍ, p (g • ((1 : ℝ) +ᵥ z)) = p (g • z)) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ z : ℍ, p (g • (t +ᵥ z)) ≠ p (g • z)

/-- A lift of the horocycle of hyperbolic length `h` centred at the cusp with coordinate `g`: the
image of the horizontal line of height `1 / h`, one period of which has length `h`. -/
def liftedHorocycle (g : SL(2, ℝ)) (h : ℝ) : Set ℍ :=
  (fun z : ℍ => g • z) '' {z | z.im = 1 / h}

/-- **The decorated Teichmüller space** of the punctured surface: a point is a point of the
Teichmüller space together with a choice, at each puncture, of a horocycle centred at that cusp,
recorded by its hyperbolic length.

See more: penner-cell-decomposition-compactification p.8
See more: kashaev-quantization-teichmuller p.4
Convention: a horocycle is recorded by its length, any positive number, so horocycles need not be embedded nor disjoint; the punctures are the points missed by the inclusion of the surface in the closed one. -/
@[ext]
structure DecoratedSpace where
  /-- The point of the Teichmüller space, with the horocycles forgotten. -/
  forget : FiniteAreaSpace S
  /-- The lengths of the horocycles at the punctures. -/
  horocycleLength : Puncture ι → {h : ℝ // 0 < h}

/-- The topology of the product of the Teichmüller space and the positive numbers at the
punctures. -/
instance DecoratedSpace.instTopologicalSpace : TopologicalSpace (DecoratedSpace ι) :=
  .induced (fun x => (x.forget, x.horocycleLength)) inferInstance

namespace DecoratedSpace

variable {ι}

/-- The number `δ` is a signed length of the arc `A` at the point `x` of decorated space: for a
metric and horocycles representing `x`, a lift of `A` runs from one cusp to another, and along the
geodesic `γ` with the same ends, parametrised by arc length, the horocycle at the first end is
crossed at time `0` and the one at the second end at time `δ`.  So `δ` is negative when the two
horoballs overlap.

See more: kashaev-quantization-teichmuller p.4
Convention: for simple arcs, as in formula (3), which is stated for the arcs of an ideal triangulation, not for every homotopy class of Definition 1; such an arc is given as a subset read in either direction, has one signed length, and a set that is no such arc has none. -/
def HasSignedLength (x : DecoratedSpace ι) (A : Set S) (δ : ℝ) : Prop :=
  ∃ (p : ℍ → S) (hp : IsFiniteAreaUniformization p) (a : C(ℝ, S)) (l : C(ℝ, ℍ)) (γ : ℝ → ℍ)
    (g₀ g₁ : SL(2, ℝ)) (q₀ q₁ : Puncture ι),
    FiniteAreaSpace.mk p hp = x.forget ∧ IsEmbedding a ∧ Set.range a = A ∧
    (∀ t, p (l t) = a t) ∧ IsCuspCoordinate ι p q₀ g₀ ∧ IsCuspCoordinate ι p q₁ g₁ ∧
    Isometry γ ∧
    Tendsto (fun t => g₀⁻¹ • l t) atBot atImInfty ∧ Tendsto (fun t => g₁⁻¹ • l t) atTop atImInfty ∧
    Tendsto (fun t => g₀⁻¹ • γ t) atBot atImInfty ∧ Tendsto (fun t => g₁⁻¹ • γ t) atTop atImInfty ∧
    γ 0 ∈ liftedHorocycle g₀ (x.horocycleLength q₀ : ℝ) ∧
    γ δ ∈ liftedHorocycle g₁ (x.horocycleLength q₁ : ℝ)

/-- The signed length `δ` of an arc `A` at a point of the decorated Teichmüller space: the signed
hyperbolic length of the part of the geodesic isotopic to `A` between the horocycles at its ends,
negative when they overlap.  Penner's lambda length of `A` is `exp (δ / 2)`, up to the factor
`√2` of some authors.

See more: penner-cell-decomposition-compactification p.8
See more: kashaev-quantization-teichmuller p.4
Convention: the supremum of the values of `HasSignedLength`, one number for an ideal arc; for a set that is no arc between two cusps the supremum of the empty set gives `0`. -/
def signedLength (x : DecoratedSpace ι) (A : Set S) : ℝ :=
  sSup {δ | HasSignedLength x A δ}

/-- A function on the decorated Teichmüller space is real-analytic for its standard structure:
near each point it is an analytic function of the lengths of finitely many closed curves and of
the lengths of finitely many of the horocycles.  On a punctured surface these are the functions that
are real-analytic in Penner's coordinates, the lambda lengths of an ideal triangulation:
`ComparisonTheorems.PennerAnalytic.isRealAnalytic_iff_isRealAnalyticIn`.  On a closed surface they are the
functions that are real-analytic in the matrices of deck transformations, the coordinates of the
Teichmüller space as a space of representations: `FurtherNotions.Fricke.isRealAnalytic_iff_of_compactSpace`.

See more: penner-cell-decomposition-compactification p.8
Convention: the real-analytic structure of Teichmüller space is the one in which its length functions are analytic and locally give coordinates; the decorated space has the product structure. -/
def IsRealAnalytic (f : DecoratedSpace ι → ℝ) : Prop :=
  ∀ x, ∃ (k m : ℕ) (c : Fin k → C(Circle, S)) (q : Fin m → Puncture ι)
    (G : (Fin k → ℝ) × (Fin m → ℝ) → ℝ),
    AnalyticAt ℝ G
        (fun i => FiniteAreaSpace.lengthFunction (c i) x.forget,
          fun j => (x.horocycleLength (q j) : ℝ)) ∧
      ∀ᶠ y in 𝓝 x, f y = G (fun i => FiniteAreaSpace.lengthFunction (c i) y.forget,
        fun j => (y.horocycleLength (q j) : ℝ))

variable (ι)

open Classical in
/-- The puncture to which a homeomorphism of `S` sends the puncture `q`: the limit of `h` at `q`,
and `q` itself when there is none, which does not happen on a punctured surface. -/
def punctureMap (h : S ≃ₜ S) (q : Puncture ι) : Puncture ι :=
  if hq : ∃ q' : Puncture ι, Tendsto (fun s => ι (h s)) (comap ι (𝓝 q.1)) (𝓝 q'.1) then hq.choose
  else q

variable {ι}

/-- The action of a homeomorphism `h` of the surface on the decorated Teichmüller space: metric
and horocycles are pushed forward by `h`.

See more: kashaev-quantization-teichmuller p.4
Convention: defined for every homeomorphism; the horocycle that goes to the puncture `q` is the one at the puncture to which the inverse of `h` sends `q`, taken to be `q` itself when the inverse tends to no puncture at `q`, which does not happen on a punctured surface. -/
def map (h : S ≃ₜ S) (x : DecoratedSpace ι) : DecoratedSpace ι :=
  ⟨FiniteAreaSpace.map h x.forget, fun q => x.horocycleLength (punctureMap ι h.symm q)⟩

end DecoratedSpace

end Teichmuller
