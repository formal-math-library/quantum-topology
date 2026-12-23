/-
Paths of closed curves that cross the discriminant.
-/
import Canon.Knot.FiniteType

/-!
# Crossing the discriminant

In the space of systems of closed curves in a 3-manifold, the systems that are not links form the
discriminant.  A generic path meets it in systems with one transverse double point, and there it
passes from one side to the other: a strand moves through another one, and the link undergoes a
crossing change.

## Main definitions

* `Published2.FiniteType.IsDiscriminantCrossing I F`: the path `F` of systems of closed curves
  crosses the discriminant once, at the time `0`.
-/

namespace Published2.FiniteType

open scoped Manifold ContDiff
open Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The smooth path `F u`, `u ∈ ℝ`, of systems of `n` closed curves in the manifold `M` **crosses
the discriminant** once, at the time `0`.  That is, all systems of the path are links except for
`F 0`, which is a singular link with one double point, and there one branch moves through the
other: the velocities of the two branches and the velocity with which they move apart are linearly
independent.

See more: cdm-vassiliev-book p.71
See more: cdm-vassiliev-book p.449
Convention: any number of closed curves in any manifold M, where the sources have one knot in 3-space, a long one on the second page; the point where a path meets a generic point of the discriminant is placed at the time 0. -/
structure IsDiscriminantCrossing (I : ModelWithCorners ℝ E H) (F : ℝ → Fin n → ℝ → M) :
    Prop where
  /-- The curves depend smoothly on the time. -/
  contMDiff : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun x : ℝ × ℝ => F x.1 i x.2
  /-- At every other time they form a link. -/
  exists_link : ∀ u ≠ 0, ∃ L : Link I M n, L.toFun = F u
  /-- At the time `0` they form a singular link with one double point. -/
  exists_singularLink : ∃ K : SingularLink I M n 1, K.toFun = F 0
  /-- At the double point the two branches move through each other. -/
  linearIndependent : ∀ p q : Fin n × ℝ, ¬ SameParam p q → F 0 p.1 p.2 = F 0 q.1 q.2 →
    LinearIndependent ℝ ![velocity I (F 0 p.1) p.2, velocity I (F 0 q.1) q.2,
      velocity I (fun u => F u p.1 p.2) 0 - velocity I (fun u => F u q.1 q.2) 0]

end Published2.FiniteType
