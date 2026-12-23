/-
Kinky handles.
-/
import Canon.Published3.FourManifold.PlumbingSwap

/-!
# Kinky handles

A kinky handle is a 4-dimensional 2-handle `D² × D²` that is plumbed to itself, once or several
times.  It is a neighbourhood of an immersed disc, whose double points are the kinks.

## Main definitions

* `Published3.IsPlumbedPair s a b r p q`: the points `p` and `q` of the handle are glued by the
  plumbing of sign `s` of the boxes over the discs of radius `r` about `a` and `b`.
* `Published3.IsKinkyHandle s F`: the map `F` of the handle is a kinky handle whose kinks have the
  signs `s i`.
-/

open Metric

namespace Published3

/-- The points `p` and `q` of the handle are glued by the plumbing of sign `s` of the boxes
`D(a, r) × D²` and `D(b, r) × D²`: for a point `z` of `D² × D²`, the point `p` has the coordinates
`z` in the first box and `q` has in the second one the coordinates `z` with base and fibre
exchanged. -/
def IsPlumbedPair (s : Bool) (a b : ℂ) (r : ℝ) (p q : ℂ × ℂ) : Prop :=
  ∃ z ∈ closedBall (0 : ℂ × ℂ) 1, p = (a + r * z.1, z.2) ∧
    q = (b + r * (plumbingSwap s z).1, (plumbingSwap s z).2)

/-- The map `F` is a **kinky handle** in the space `X`, with `k ≥ 1` kinks of the signs `s i`: a
continuous map of the handle `D² × D²` whose only coincidences are those of `k` self-plumbings.  For
each kink, the boxes over two round discs in the open base disc are glued to each other with base
and fibre exchanged.  The `2k` discs are disjoint, and otherwise `F` is injective.  So the core
`D² × 0` is an immersed disc with one double point of sign `s i` for each `i`.

Original citation: Casson, Three lectures on new infinite constructions in 4-dimensional manifolds.
See more: standard notion (Cha and Powell, Casson towers and slice links, arXiv:1411.1621, Definition 2.1
(after Casson, 1986))
Convention: `F` is defined on `ℂ × ℂ` and only its values on the product `D² × D²` of the closed unit discs, the closed unit ball of `ℂ × ℂ`, matter; the topological notion, without smooth structure. -/
structure IsKinkyHandle {X : Type*} [TopologicalSpace X] {k : ℕ} (s : Fin k → Bool)
    (F : ℂ × ℂ → X) : Prop where
  /-- There is a kink. -/
  pos : 0 < k
  /-- The map is continuous on the handle. -/
  continuousOn : ContinuousOn F (closedBall 0 1)
  /-- The coincidences are those of one self-plumbing for each kink. -/
  exists_plumbing : ∃ (c : Fin k × Bool → ℂ) (r : Fin k → ℝ), (∀ i, 0 < r i) ∧
    (∀ x, closedBall (c x) (r x.1) ⊆ ball 0 1) ∧
    (Pairwise fun x y => Disjoint (closedBall (c x) (r x.1)) (closedBall (c y) (r y.1))) ∧
    ∀ p ∈ closedBall (0 : ℂ × ℂ) 1, ∀ q ∈ closedBall (0 : ℂ × ℂ) 1, F p = F q ↔ p = q ∨
      ∃ i b, IsPlumbedPair (s i) (c (i, b)) (c (i, !b)) (r i) p q

end Published3
