import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup
import Canon.Other.Proofs.Skein.Curves
import Mathlib.GroupTheory.OrderOfElement

/-!
# Pseudo-Anosov mapping classes

Among the mapping classes of a compact surface with finitely many marked points, the
pseudo-Anosov ones are those of infinite order that have no periodic essential curve.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SimpleClosedCurve

/-- The curve is essential relative to the marked points `P`: it lies in the interior and avoids
them, every embedded closed disc that it bounds contains at least two of them, and every embedded
annulus between it and the boundary of the surface contains at least one of them.


-/
def IsEssentialRel (c : SimpleClosedCurve I M) (P : Set M) : Prop :=
  Disjoint c.range (P ∪ I.boundary M) ∧
    (∀ f : Metric.closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding f →
      f '' {z | ‖(z : ℂ)‖ = 1} = c.range → ¬ (Set.range f ∩ P).Subsingleton) ∧
    ∀ f : Circle × unitInterval → M, Topology.IsEmbedding f →
      f '' {x | x.2 = 0} = c.range → f '' {x | x.2 = 1} ⊆ I.boundary M →
        ¬ Disjoint (Set.range f) P

/-- Two curves are isotopic in the complement of `P`, as unoriented curves: a smooth family of
simple closed curves, none of which meets `P`, starts at the first and ends at a curve with the
points of the second.


-/
def IsIsotopicRel (c d : SimpleClosedCurve I M) (P : Set M) : Prop :=
  ∃ Φ : ℝ → SimpleClosedCurve I M,
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) ∧
      (∀ s, Disjoint (Φ s).range P) ∧ (Φ 0).toFun = c.toFun ∧ (Φ 1).range = d.range

end SimpleClosedCurve

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] {o : ManifoldOrientation I M} {P : Set M}

/-- One of the positive powers of the class has a representative carrying some essential simple
closed curve to a curve isotopic to it in the complement of the marked points. This is weaker
than reducibility, which asks for an invariant system of disjoint curves: it holds also of every
periodic class once there is an essential curve. -/
def HasPeriodicCurve (φ : MappingClassGroup o P) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ f : markedDiffeomorphismGroup o P, MappingClassGroup.mk o P f = φ ^ m ∧
    ∃ c d : SimpleClosedCurve I M, c.IsEssentialRel P ∧
      d.range = (f : M ≃ₜ M) '' c.range ∧ c.IsIsotopicRel d P

/-- A mapping class of a compact connected surface with finitely many marked points in its
interior is pseudo-Anosov when it has infinite order and none of its powers fixes an essential
simple closed curve up to isotopy.


-/
def IsPseudoAnosov (φ : MappingClassGroup o P) : Prop :=
  (CompactSpace M ∧ T2Space M ∧ ConnectedSpace M ∧ Module.finrank ℝ E = 2 ∧ P.Finite ∧
      Disjoint P (I.boundary M)) ∧
    ¬ IsOfFinOrder φ ∧ ¬ HasPeriodicCurve φ

end Canon

end
