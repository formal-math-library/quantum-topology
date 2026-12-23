import Canon.Topology.Knot.Khovanov.Diagram

/-!
# Blackboard cables of plane diagrams

## Main definitions

* `Khovanov.PlaneDiagram.IsBlackboardCable`: a plane diagram consists of `m` parallel copies of
  each curve of another one.
-/


namespace Khovanov.PlaneDiagram

/-- The diagram `D'` is a blackboard `m`-cable of `D`: for some `ε > 0` its curves are, each once,
the translates of every curve of `D` by `0, ε, …, (m - 1) ε` times its velocity in the plane turned
a quarter turn to the left, at the height of the original and with its parameter, and for every
smaller positive `δ` in place of `ε` these translates form a diagram as well.

See more: futer-kalfagianni-purcell-slopes p.4
See more: futer-kalfagianni-purcell-slopes p.5
See more: kalfagianni-tran-knot-cabling p.9
Convention: a relation between drawings, one for each choice of `ε` and of the numbering; `m = 0` is allowed and gives the diagram without curves. -/
def IsBlackboardCable (D : PlaneDiagram) (m : ℕ) (D' : PlaneDiagram) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ e : Fin D'.n ≃ Fin D.n × Fin m,
    (∀ k t, D'.toFun k t =
      ((D.toFun (e k).1 t).1 +
          (ε * ((e k).2 : ℕ)) • (-(D.velocity (e k).1 t).2, (D.velocity (e k).1 t).1),
        (D.toFun (e k).1 t).2)) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∃ (P : PlaneDiagram) (h : P.n = D'.n), ∀ k t,
      P.toFun (Fin.cast h.symm k) t =
        ((D.toFun (e k).1 t).1 +
            (δ * ((e k).2 : ℕ)) • (-(D.velocity (e k).1 t).2, (D.velocity (e k).1 t).1),
          (D.toFun (e k).1 t).2)



end Khovanov.PlaneDiagram
