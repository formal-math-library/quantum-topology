import Canon.Topology.Knot.Khovanov.Diagram
import Canon.Topology.Knot.ConnectedSum
import Canon.Topology.Knot.Diagram.Basic


open Real

namespace Khovanov

def spacePoint (p : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p.1.1, p.1.2, p.2]


@[simp] theorem spacePoint_apply_zero (p : (ℝ × ℝ) × ℝ) : spacePoint p 0 = p.1.1 := rfl

@[simp] theorem spacePoint_apply_one (p : (ℝ × ℝ) × ℝ) : spacePoint p 1 = p.1.2 := rfl

@[simp] theorem spacePoint_apply_two (p : (ℝ × ℝ) × ℝ) : spacePoint p 2 = p.2 := rfl

namespace PlaneDiagram

variable (D : PlaneDiagram)

def Traces (L : ParametrizedLink D.n) : Prop :=
  ∀ i t, L.toFun (i, Circle.exp (2 * π * t)) = spacePoint (D.toFun i t)

def Presents (L : ParametrizedLink D.n) : Prop :=
  ∃ L₀, D.Traces L₀ ∧ L₀.Isotopic L

def PresentsKnot (K : KnotType) : Prop :=
  ∃ (h : D.n = 1) (f : ParametrizedKnot), KnotType.mk f = K ∧
    ∀ t, f (Circle.exp (2 * π * t)) = spacePoint (D.toFun ⟨0, h ▸ Nat.one_pos⟩ t)

def IsKnotDiagram (P : PlaneDiagram) (D : KnotDiagram) : Prop :=
  ∃ h : P.n = 1, ∀ t, D.toFun (Circle.exp (2 * π * t)) = (P.toFun ⟨0, h ▸ Nat.one_pos⟩ t).1 ∧
    (Circle.exp (2 * π * t) ∈ D.over ↔
      ∃ s, (P.toFun ⟨0, h ▸ Nat.one_pos⟩ s).1 = (P.toFun ⟨0, h ▸ Nat.one_pos⟩ t).1 ∧
        (P.toFun ⟨0, h ▸ Nat.one_pos⟩ s).2 < (P.toFun ⟨0, h ▸ Nat.one_pos⟩ t).2)

end PlaneDiagram

end Khovanov
