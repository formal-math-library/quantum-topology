import Canon.Surface.Basic

/-!
# The cycles of the handles of a surface with one hole

A surface of genus `g` with one hole is drawn with its `g` handles in a row and the hole at the
end of the row.  Lickorish's generators of its mapping class group are the twists about the curves
that run round the handles and between them.

## Main definitions

* `FurtherTheory.IsHandleCycles U a b d e`: these curves on a closed surface without the open disc
  `U`.
-/

open Metric Topology

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- The subsets `a k`, `b k`, `d k`, `e k` of the closed surface `S` of genus `g` are the **cycles
of the handles** of the surface with one hole that is left of `S` without the open disc `U`.

Some homeomorphism `F` of `S` with the standard surface, two copies of a disc with `g` round holes
in a row, carries `U` to a disc beyond the last hole, `b k` to the rim of the hole `k`, and `d k`
and `e k` to the two closed curves that cross the hole `k` on either side, through the two copies.
The curve `a k` goes to the closed curve between the holes `k - 1` and `k`.  The three curves
`a`, `d` and `e` of the first handle are one.

See more: lyubashenko-invariants-mcg p.45
Convention: a figure gives curves up to a homeomorphism of the surface; handles count from `0`; the hole is a disc removed from a closed surface; the label `X` that the source puts on its boundary is left out, as the curves are the same for every `X`; curves are unoriented sets. -/
def IsHandleCycles (U : Set S) (a b d e : Fin g → Set S) : Prop :=
  ∃ (F : S ≃ₜ Surface.standard g) (D : EuclideanSpace ℝ (Fin 2) → S),
    let x (i : Fin 3) (p : S) : ℝ := (F p : EuclideanSpace ℝ (Fin 3)) i
    let c (k : Fin g) : ℝ := -1 + (2 * k + 1) / g
    let r : ℝ := 1 / (3 * g)
    IsOpenEmbedding D ∧ U = D '' ball 0 1 ∧ (∀ p ∈ D '' closedBall 0 1, ∀ k, c k + r < x 0 p) ∧
    ∀ k : Fin g,
      b k = {p | x 2 p = 0 ∧ (x 0 p - c k) ^ 2 + x 1 p ^ 2 = r ^ 2} ∧
      d k = {p | x 0 p = c k ∧ 0 < x 1 p} ∧
      ((k : ℕ) = 0 → a k = d k ∧ e k = d k) ∧
      ((k : ℕ) ≠ 0 → e k = {p | x 0 p = c k ∧ x 1 p < 0} ∧
        a k = {p | x 1 p = 0 ∧ c k - 2 / g < x 0 p ∧ x 0 p < c k})

end FurtherTheory
