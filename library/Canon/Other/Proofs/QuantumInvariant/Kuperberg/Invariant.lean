import Canon.Other.Proofs.Floer.Heegaard.OrientedDiagram
import Canon.Other.Proofs.HopfAlgebra.Involutory
import Canon.Other.Proofs.Lemmas.Algebra.RegularTrace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Analysis.Complex.Circle

/-!
# The involutory Kuperberg invariant of a closed 3-manifold

A Heegaard diagram with a direction on each circle gives, for each circle, the list of its
crossings in the order in which they are met, and a sign at each crossing. For an involutory Hopf
algebra of invertible dimension one tensor for each circle, contracted along the crossings, gives
a number. The Kuperberg invariants of an oriented 3-manifold are the numbers of its diagrams with
one base point.

The lists are passed as arguments `upper lower : Fin g → List (Fin n)` and the signs as
`isPositive : Fin n → Bool`.
-/

open Set Module
open scoped Manifold ContDiff

namespace Canon

open Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

universe u v

noncomputable section

instance DualHopf.neZero_finrank {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    [Module.Finite k A] [NeZero (finrank k A : k)] :
    NeZero (finrank k (DualHopf k A) : k) where
  out := by
    rw [LinearEquiv.finrank_eq DualHopf.toDual, Subspace.dual_finrank_eq]
    exact NeZero.ne _

variable (k : Type u) [Field k]

variable (H : Type v) [Ring H] [HopfAlgebra k H]

/-- The element that the upper circle reads at a crossing: the given one at a positive crossing
and its antipode at a negative one. -/
def signedElement (positive : Bool) : H →ₗ[k] H :=
  bif positive then LinearMap.id else HopfAlgebra.antipode k

/-- The contraction of the tensors of all circles, taken in a basis `b` and its dual basis. An
upper circle carries the trace of left multiplication by the product along it in `H`, a lower
circle the same in the dual algebra; at a negative crossing the antipode is inserted. -/
def kuperbergContraction {ι : Type*} [Fintype ι] (b : Basis ι k H) {g n : ℕ}
    (upper lower : Fin g → List (Fin n)) (isPositive : Fin n → Bool) : k :=
  ∑ f : Fin n → ι,
    (∏ i, regularTrace k H
        (((upper i).map fun p => signedElement k H (isPositive p) (b (f p))).prod)) *
      ∏ j, regularTrace k (DualHopf k H)
        (((lower j).map fun p => DualHopf.toDual.symm (b.coord (f p))).prod)

/-- Kuperberg's number of the crossing lists and signs of a Heegaard diagram: the contraction,
divided by the dimension of `H` to the power of the number of circles of each kind. -/
def kuperbergValue [Module.Finite k H] {g n : ℕ} (upper lower : Fin g → List (Fin n))
    (isPositive : Fin n → Bool) : k :=
  ((finrank k H : k) ^ g)⁻¹ *
    kuperbergContraction k H (Module.finBasis k H) upper lower isPositive

end

/-- The lists and signs are read off the Heegaard diagram `Hd` with the given numbering of its
crossings, directed parametrisations of the circles and angles of the crossings: the alpha circles
are the lower and the beta circles the upper ones, the list of a circle holds the crossings on it
in the order in which they are met, and a crossing is positive when the direction of the lower
circle followed by that of the upper circle is a positive frame: in a positive chart with the
alpha curve horizontal and the beta curve vertical, both or neither of the two directions agree
with their axes. -/
def IsKuperbergReadOff (Hd : PointedHeegaardDiagram) {n : ℕ}
    (upper lower : Fin (Hd.genus + Hd.numBasepoints - 1) → List (Fin n))
    (isPositive : Fin n → Bool) (point : Fin n ≃ Hd.curves.crossings)
    (upperCircle lowerCircle : Fin (Hd.genus + Hd.numBasepoints - 1) → Circle → Hd.surface)
    (upperAngle lowerAngle : Fin n → ℝ) : Prop :=
  (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (upperCircle i) ∧
    range (upperCircle i) = Hd.curves.beta i) ∧
  (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (lowerCircle j) ∧
    range (lowerCircle j) = Hd.curves.alpha j) ∧
  (∀ p, upperAngle p ∈ Ico 0 (2 * Real.pi) ∧ lowerAngle p ∈ Ico 0 (2 * Real.pi)) ∧
  (∀ i p, p ∈ upper i ↔ (point p : Hd.surface) ∈ Hd.curves.beta i) ∧
  (∀ j p, p ∈ lower j ↔ (point p : Hd.surface) ∈ Hd.curves.alpha j) ∧
  (∀ i, (upper i).Pairwise fun p q => upperAngle p < upperAngle q) ∧
  (∀ j, (lower j).Pairwise fun p q => lowerAngle p < lowerAngle q) ∧
  (∀ i, ∀ p ∈ upper i, upperCircle i (Circle.exp (upperAngle p)) = point p) ∧
  (∀ j, ∀ p ∈ lower j, lowerCircle j (Circle.exp (lowerAngle p)) = point p) ∧
  ∀ i j p, p ∈ upper i → p ∈ lower j →
    ∀ c : Hd.curves.CrossingChart Hd.orientation (point p),
      (isPositive p ↔
        0 < deriv (fun t => c.chart (lowerCircle j (Circle.exp t)) 0) (lowerAngle p) *
          deriv (fun t => c.chart (upperCircle i (Circle.exp t)) 1) (upperAngle p))

/-- For some numbering of the crossings and some directions and starting points of the circles,
the lists and signs are those read off the diagram. -/
def IsKuperbergCode (Hd : PointedHeegaardDiagram) {n : ℕ}
    (upper lower : Fin (Hd.genus + Hd.numBasepoints - 1) → List (Fin n))
    (isPositive : Fin n → Bool) : Prop :=
  ∃ (point : Fin n ≃ Hd.curves.crossings)
    (upperCircle lowerCircle : Fin (Hd.genus + Hd.numBasepoints - 1) → Circle → Hd.surface)
    (upperAngle lowerAngle : Fin n → ℝ),
    IsKuperbergReadOff Hd upper lower isPositive point upperCircle lowerCircle upperAngle
      lowerAngle

/-- `x` is a Kuperberg invariant of the oriented 3-manifold `M` for the involutory Hopf algebra
`H`: on some Heegaard diagram of the oriented `M` with a single base point, Kuperberg's tensor
network has the value `x`.


-/
def IsKuperbergInvariant (k : Type u) [Field k] (H : Type v) [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] [IsInvolutoryHopf k H] [NeZero (Module.finrank k H : k)]
    (M : ClosedOrientedManifold 3) (x : k) : Prop :=
  ∃ Hd : PointedHeegaardDiagram, Hd.IsOrientedDiagramFor M ∧ Hd.numBasepoints = 1 ∧
    ∃ (n : ℕ) (upper lower : Fin (Hd.genus + Hd.numBasepoints - 1) → List (Fin n))
      (isPositive : Fin n → Bool),
      IsKuperbergCode Hd upper lower isPositive ∧ kuperbergValue k H upper lower isPositive = x

end Canon
