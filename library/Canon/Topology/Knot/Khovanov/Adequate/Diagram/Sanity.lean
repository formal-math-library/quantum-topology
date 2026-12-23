import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Orientation
import Mathlib.CategoryTheory.Quotient
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Canon.Topology.Knot.Khovanov.Adequate.Diagram
import Canon.Topology.Knot.Khovanov.Adequate.CrossingNumber.Sanity
import Canon.Lemmas.Knot.TwoKinks

open Set

namespace Khovanov

/-- The diagram with no component has no edge. -/
theorem isEmpty_edge_emptyDiagram : IsEmpty adequateEmptyDiagram.Edge := ⟨fun E => by
  obtain ⟨⟨x, hx, -⟩, -⟩ := ConnectedComponents.surjective_coe E
  rw [PlaneDiagram.image, mem_iUnion] at hx
  obtain ⟨i, -⟩ := hx
  exact i.elim0⟩

/-- A real diagram: the kinked diagram of the unknot, a figure eight with one crossing, has
exactly two edges, its upper loop and its lower loop. -/
theorem card_edge_kink (c : ℝ) (hc : c ≠ 0) : Nat.card (PlaneDiagram.kink c hc).Edge = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨_, _, PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge c hc, Set.eq_univ_of_forall fun E => ?_⟩
  rcases PlaneDiagram.eq_kinkUpperEdge_or_eq_kinkLowerEdge E with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- A real diagram with two components: two kinked circles side by side have two crossings and
exactly four edges, two loops on each component. -/
theorem card_edge_twoKinks (c : Fin 2 → ℝ) (hc : ∀ i, c i ≠ 0) :
    Nat.card (PlaneDiagram.twoKinks c hc).Edge = 4 := by
  have e : Fin 2 × Bool ≃ (PlaneDiagram.twoKinks c hc).Edge :=
    Equiv.ofBijective (fun x => PlaneDiagram.twoKinksEdge c hc x.1 x.2)
      ⟨fun x y h => Prod.ext (PlaneDiagram.twoKinksEdge_injective h).1
          (PlaneDiagram.twoKinksEdge_injective h).2,
        fun E => by
          obtain ⟨i, β, h⟩ := PlaneDiagram.exists_eq_twoKinksEdge E
          exact ⟨(i, β), h.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

/-- The two loops of the kinked diagram are different edges: the crossing cuts the picture. -/
theorem kinkUpperEdge_ne_kinkLowerEdge (c : ℝ) (hc : c ≠ 0) :
    (PlaneDiagram.kinkUpperEdge c hc : (PlaneDiagram.kink c hc).Edge) ≠
      PlaneDiagram.kinkLowerEdge c hc :=
  PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge c hc

/-- A leg lies on one edge only. -/
theorem legOn_unique {D : PlaneDiagram} {i : Fin D.n} {p : ℝ} {e : SignType} {E E' : D.Edge}
    (h : D.LegOn i p e E) (h' : D.LegOn i p e E') : E = E' :=
  h.unique h'

/-- Every branch of a plane diagram has a leg along the orientation and a leg against it. -/
theorem exists_legOn (D : PlaneDiagram) (i : Fin D.n) (p : ℝ) :
    (∃ E, D.LegOn i p 1 E) ∧ ∃ E, D.LegOn i p (-1) E :=
  ⟨D.exists_legOn_one i p, D.exists_legOn_neg_one i p⟩

/-- An edge that comes in at a crossing goes out at the crossing before it on the same
component, with no crossing between the two. -/
theorem exists_legOn_one_of_legOn_neg_one {D : PlaneDiagram} {j : Fin D.n} {q : ℝ} {E : D.Edge}
    (h : D.LegOn j q (-1) E) (hq : (D.toFun j q).1 ∈ D.crossings) :
    ∃ a, a < q ∧ (D.toFun j a).1 ∈ D.crossings ∧
      (∀ t ∈ Ioo a q, (D.toFun j t).1 ∉ D.crossings) ∧ D.LegOn j a 1 E :=
  h.exists_legOn_one hq

/-- The legs of the branch of the kinked diagram at the parameter `0`, which lies over the
crossing: the leg along the orientation lies on the upper loop and the leg against the
orientation on the lower loop, and not the other way round. -/
theorem legOn_kink_zero (c : ℝ) (hc : c ≠ 0) :
    (PlaneDiagram.kink c hc).LegOn (0 : Fin 1) 0 1 (PlaneDiagram.kinkUpperEdge c hc) ∧
      (PlaneDiagram.kink c hc).LegOn (0 : Fin 1) 0 (-1) (PlaneDiagram.kinkLowerEdge c hc) ∧
      ¬ (PlaneDiagram.kink c hc).LegOn (0 : Fin 1) 0 1 (PlaneDiagram.kinkLowerEdge c hc) ∧
      ¬ (PlaneDiagram.kink c hc).LegOn (0 : Fin 1) 0 (-1) (PlaneDiagram.kinkUpperEdge c hc) := by
  have h0 : Real.sin (2 * Real.pi * 0) = 0 := by simp
  have h1 : (PlaneDiagram.kink c hc).LegOn (0 : Fin 1) 0 1 (PlaneDiagram.kinkUpperEdge c hc) :=
    PlaneDiagram.kink_legOn_kinkUpperEdge h0 (by simp)
  have h2 : (PlaneDiagram.kink c hc).LegOn (0 : Fin 1) 0 (-1) (PlaneDiagram.kinkLowerEdge c hc) :=
    PlaneDiagram.kink_legOn_kinkLowerEdge h0 (by simp)
  exact ⟨h1, h2, fun h => PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge c hc (h1.unique h),
    fun h => PlaneDiagram.kinkUpperEdge_ne_kinkLowerEdge c hc (h.unique h2)⟩

/-- The four legs at the crossing of the kinked diagram with positive height factor, where the
branch at `0` passes over the branch at `1 / 2`: the under-strand comes in along the upper loop
and goes out along the lower loop, and the over-strand comes in along the lower loop and goes out
along the upper loop.  Each loop thus carries one leg coming in and one leg going out. -/
theorem legOn_kink_of_pos {c : ℝ} {hc : c ≠ 0} (hc' : 0 < c)
    (E : (PlaneDiagram.kink c hc).Edge) :
    ((PlaneDiagram.kink c hc).LegOn (0 : Fin 1) (1 / 2) (-1) E ↔
        E = PlaneDiagram.kinkUpperEdge c hc) ∧
      ((PlaneDiagram.kink c hc).LegOn (0 : Fin 1) (1 / 2) 1 E ↔
        E = PlaneDiagram.kinkLowerEdge c hc) ∧
      ((PlaneDiagram.kink c hc).LegOn (0 : Fin 1) 0 (-1) E ↔
        E = PlaneDiagram.kinkLowerEdge c hc) ∧
      ((PlaneDiagram.kink c hc).LegOn (0 : Fin 1) 0 1 E ↔ E = PlaneDiagram.kinkUpperEdge c hc) :=
  PlaneDiagram.kink_legOn_iff_of_pos hc' (PlaneDiagram.kink_isCrossing_of_pos hc') E

end Khovanov
