import Canon.Topology.Knot.Khovanov.Diagram


namespace Khovanov.PlaneDiagram

def IsReidemeisterSequence (D D' : PlaneDiagram) (k : ℕ) (A B : Fin (k + 1) → PlaneDiagram) :
    Prop :=
  A 0 = D ∧ B (Fin.last k) = D' ∧ (∀ i, (A i).Isotopic (B i)) ∧
    ∀ i : Fin k, (B i.castSucc).ReidemeisterMove (A i.succ)

def RelatedByAtMost (N : ℕ) (D D' : PlaneDiagram) : Prop :=
  ∃ k ≤ N, ∃ A B : Fin (k + 1) → PlaneDiagram, IsReidemeisterSequence D D' k A B

end Khovanov.PlaneDiagram
