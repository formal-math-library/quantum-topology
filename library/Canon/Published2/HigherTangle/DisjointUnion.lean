/-
Disjoint unions of framed tangles.
-/
import Canon.Tangle.Higher.TangSimplex

/-!
# Disjoint unions of framed tangles

Framed tangles are submanifolds of a Euclidean space, so two of them have a disjoint union as
tangles only when they do not meet.  Here the condition is stated for any index set, and for
families of tangles over a simplex; they have to have the same intervals.

## Main definition

* `Published2.HigherTangle.IsDisjointUnion f ρ`: the tangle `ρ` is the disjoint union of the
  tangles `f i`.
-/

namespace Published2.HigherTangle

open _root_.HigherTangle

variable {ι : Type*} {r e n l : ℕ} {k : Fin (e + n) → ℕ}

/-- The framed tangle `ρ` is the **disjoint union** of the framed tangles `f i`: the `f i` have the
intervals of `ρ` and pairwise disjoint manifolds, the manifold of `ρ` is the union of theirs, and
the framing of `ρ` is on each of these manifolds the framing it came with.

See more: lurie-classification-tft-cobordism-hypothesis p.106 -/
def IsDisjointUnion (f : ι → TangSimplex r e n k l) (ρ : TangSimplex r e n k l) : Prop :=
  (∀ i, (f i).I = ρ.I) ∧ (Pairwise fun i j => Disjoint (f i).M (f j).M) ∧ ρ.M = ⋃ i, (f i).M ∧
    ∀ i s v (hv : v ∈ fibre (f i).M s) (hv' : v ∈ fibre ρ.M s) t,
      (ρ.framing s).toFun ⟨v, hv'⟩ t = ((f i).framing s).toFun ⟨v, hv⟩ t

end Published2.HigherTangle
