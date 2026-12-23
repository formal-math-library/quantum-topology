import Canon.Topology.Knot.Polynomial.Homfly
import Canon.Topology.Knot.StringLink.Monoid.Core
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.QuotSMulTop
import Canon.Topology.Knot.ColoredJones.QuantumTrace
import Canon.Topology.Knot.Invariant.Basic
import Canon.Skein.Hecke.Basic
import Canon.Algebra.Lie.Metrized.Casimir
import Canon.RepresentationTheory.QuantumGroup.YangBaxter
import Mathlib.Algebra.Lie.UniversalEnveloping
import Canon.Skein.MultiCurve.DehnThurston
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Skein.CharacterVariety.Trace
import Canon.Skein.Curves
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Canon.Skein.CharacterVariety.GoldmanBracket.SlTwo
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.RingQuot
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.RepresentationTheory.Basic

/-!
# Chord diagrams on a surface and their algebra

A chord diagram drawn in a space `X` is a map to `X` from `m` circles with finitely many chords,
every chord contracted to a point: its two ends have the same image.  `SurfaceChordAlgebra X` is
the commutative algebra over `ℂ` that these diagrams generate, up to homotopy and to the four-term
relation, with the disjoint union as product.

## Main definitions

* `SurfaceChordAlgebra.Diagram S X`: a map from `S` to `X` with chords between points of `S` that
  have the same image.
* `SurfaceChordAlgebra X`: the algebra of chord diagrams on `X`.
-/

noncomputable section

open Set unitInterval
open scoped Classical

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

variable (S X) in
/-- A map from `S` to `X` together with finitely many chords: pairs of distinct points of `S` with
equal images, no two chords with a common end.  It is a map to `X` of the space obtained from
`S` by attaching the chords, with each chord sent to a point.

See more: standard textbooks
Convention: one diagram with its map, not yet a class: a chord is contracted, so its two ends have one image, which changes nothing up to homotopy; `S` is any space, a chord diagram having disjoint circles as `S`. Classes and relations belong to `SurfaceChordAlgebra`. -/
structure SurfaceChordAlgebra.Diagram where
  /-- the map -/
  toFun : C(S, X)
  /-- the chords, each given by its two ends -/
  chords : Finset (Sym2 S)
  not_isDiag : ∀ c ∈ chords, ¬ c.IsDiag
  eq_of_mem : ∀ c ∈ chords, ∀ c' ∈ chords, ∀ p ∈ c, p ∈ c' → c = c'
  map_chord : ∀ c ∈ chords, ∀ p ∈ c, ∀ q ∈ c, toFun p = toFun q

namespace SurfaceChordAlgebra.Diagram

/-- `D` and `D'` are joined by a homotopy through diagrams with the property `P`, along which the
ends of the chords move continuously and the number of chords is constant. -/
def Homotopic (P : Diagram S X → Prop) (D D' : Diagram S X) : Prop :=
  ∃ (F : I → Diagram S X) (k : ℕ) (e : I → Fin k → S × S), F 0 = D ∧ F 1 = D' ∧
    (∀ s, P (F s)) ∧ Continuous (fun q : I × S => (F q.1).toFun q.2) ∧
    (∀ l, Continuous fun s => e s l) ∧
    ∀ s, (F s).chords = Finset.univ.image (fun l => s((e s l).1, (e s l).2)) ∧
      (F s).chords.card = k

/-- The four diagrams of a four-term relation at three short arcs `γ 0`, `γ 1`, `γ 2` of `S` that
all go to one point `x` of `X`: they have the same map and the same chords away from the arcs,
and the two further chords that the terms of `D 0 + D 1 = D 2 + D 3` have there. -/
def IsFourTerm (arcs : (Fin 3 → C(I, S)) → Prop) (D : Fin 4 → Diagram S X) : Prop :=
  ∃ (γ : Fin 3 → C(I, S)) (C : Finset (Sym2 S)) (x : X), arcs γ ∧
    Function.Injective (fun p : Fin 3 × I => γ p.1 p.2) ∧ (∀ r, (D r).toFun = (D 0).toFun) ∧
    (∀ a t, (D 0).toFun (γ a t) = x) ∧ (∀ c ∈ C, ∀ p ∈ c, ∀ a t, p ≠ γ a t) ∧
    (D 0).chords = insert s(γ 0 1, γ 1 1) (insert s(γ 0 0, γ 2 0) C) ∧
    (D 1).chords = insert s(γ 0 1, γ 1 1) (insert s(γ 1 0, γ 2 0) C) ∧
    (D 2).chords = insert s(γ 0 1, γ 2 1) (insert s(γ 0 0, γ 1 0) C) ∧
    (D 3).chords = insert s(γ 1 1, γ 2 1) (insert s(γ 0 0, γ 1 0) C)

end SurfaceChordAlgebra.Diagram

/-- The relations that define the algebra of chord diagrams on `X`, as equations in the free
algebra on the diagrams on any number of circles: the diagram without circles is the unit, the
product of two diagrams is their disjoint union, a diagram may have its circles renumbered, a
homotopy through diagrams does not change it, and the four-term relation holds at any three
short arcs of the circles, run in the positive direction.

See more: ohtsuki-problems-invariants p.71
Convention: a chord is contracted, so its two ends have one image, which changes nothing up to homotopy. -/
inductive SurfaceChordAlgebra.Rel (X : Type*) [TopologicalSpace X] :
    FreeAlgebra ℂ (Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) X) →
      FreeAlgebra ℂ (Σ m, SurfaceChordAlgebra.Diagram (Fin m × Circle) X) → Prop
  | unit (D : SurfaceChordAlgebra.Diagram (Fin 0 × Circle) X) : Rel X (.ι ℂ ⟨0, D⟩) 1
  | union (m m' : ℕ) (w x y) :
      (∀ i p, w.toFun (Fin.castAdd m' i, p) = x.toFun (i, p)) →
      (∀ i p, w.toFun (Fin.natAdd m i, p) = y.toFun (i, p)) →
      (∃ h, w.chords = Finset.disjUnion (x.chords.image (Sym2.map (Prod.map (Fin.castAdd m') id)))
        (y.chords.image (Sym2.map (Prod.map (Fin.natAdd m) id))) h) →
      Rel X (.ι ℂ ⟨m + m', w⟩) (.ι ℂ ⟨m, x⟩ * .ι ℂ ⟨m', y⟩)
  | relabel (m : ℕ) (g : Equiv.Perm (Fin m)) (w x) :
      (∀ i p, w.toFun (g i, p) = x.toFun (i, p)) →
      w.chords = x.chords.image (Sym2.map (Prod.map g id)) →
      Rel X (.ι ℂ ⟨m, w⟩) (.ι ℂ ⟨m, x⟩)
  | homotopy (m : ℕ) (D D') : SurfaceChordAlgebra.Diagram.Homotopic (fun _ => True) D D' →
      Rel X (.ι ℂ ⟨m, D⟩) (.ι ℂ ⟨m, D'⟩)
  | fourTerm (m : ℕ) (D : Fin 4 → SurfaceChordAlgebra.Diagram (Fin m × Circle) X) :
      SurfaceChordAlgebra.Diagram.IsFourTerm (fun γ => ∀ k, ∃ (a : Fin m) (θ ε : ℝ), 0 < ε ∧
        ε < 2 * Real.pi ∧ ∀ t : I, γ k t = (a, Circle.exp (θ + t * ε))) D →
      Rel X (.ι ℂ ⟨m, D 0⟩ + .ι ℂ ⟨m, D 1⟩)
        (.ι ℂ ⟨m, D 2⟩ + .ι ℂ ⟨m, D 3⟩)

/-- The algebra of chord diagrams on `X`: the complex algebra generated by the chord diagrams with
a map to `X`, divided by homotopy and the four-term relation, with the disjoint union as product
and the empty diagram as unit.

See more: ohtsuki-problems-invariants p.71
Convention: a chord is contracted to a point of `X`; `X` may be any topological space, the closed oriented surfaces being the source's case. -/
abbrev SurfaceChordAlgebra (X : Type*) [TopologicalSpace X] : Type _ :=
  RingQuot (SurfaceChordAlgebra.Rel X)
