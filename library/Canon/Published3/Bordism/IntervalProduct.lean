/-
The product of embedded bordisms with an interval.
-/
import Canon.Bordism.Higher.Gamma

/-!
# The product of a bordism with an interval

The product of an `n`-dimensional bordism with an open interval is a bordism of dimension `n + 1`.
For bordisms embedded in `ℝ^∞ × ℝ^d` and cut along `d` directions the interval lies in a new last
direction, along which nothing is cut.  So the `n`-dimensional bordisms map to those of dimension
`n + 1`, and a field theory on the latter restricts to the former.

## Main definition

* `Published3.IsIntervalProduct p q`: the bordisms `q` are the products of the bordisms `p` with the
  open unit interval.
-/

open HigherBord

namespace Published3

variable {n d m l : ℕ} {k : Fin (d + 1) → ℕ}

/-- The tuple `q` of bordisms of dimension `n + 1` is the **product with the open unit interval** of
the tuple `p` of `n`-dimensional bordisms: each `M ⊆ ℝ^∞ × ℝ^d` of `p` gives the bordism
`M × (0, 1) ⊆ ℝ^∞ × ℝ^(d + 1)` of `q`. The intervals of `q` are those of `p` in the first `d`
directions and `(0, 1)`, repeated, in the last.

See more: calaque-scheimbauer-infinity-n-cobordisms p.73
Convention: one dimension at a time, where the source adds several; for tuples of disjoint bordisms, in families over the extended simplex. -/
def IsIntervalProduct (p : StablePBordTuple n d m (fun i => k i.castSucc) l)
    (q : StablePBordTuple (n + 1) (d + 1) m k l) : Prop :=
  (∀ i : Fin d, q.1.1 i.castSucc = p.1.1 i) ∧
    (∀ j s, (q.1.1 (Fin.last d)).a j s = 0 ∧ (q.1.1 (Fin.last d)).b j s = 1) ∧
    ∀ β, q.1.2 β = {x | (x.1, fun i => x.2.1 i.castSucc, x.2.2) ∈ p.1.2 β ∧
      x.2.1 (Fin.last d) ∈ Set.Ioo (0 : ℝ) 1}

end Published3
