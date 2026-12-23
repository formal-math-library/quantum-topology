/-
Non-separating curves and the curve systems of Humphries.
-/
import Canon.Surface.CrossOnce
import Canon.Surface.Curve
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Connected.Basic

/-!
# The curves of Humphries' generators

Humphries generates the mapping class group of the closed surface of genus `g ≥ 2` by the Dehn
twists about `2 g + 1` curves: a chain `c 1, …, c (2 g)`, in which each curve crosses the next
one once, and one more curve `c 0` which crosses `c 4` once; two curves of which nothing is said
are disjoint.  In genus one the two curves `c 1`, `c 2` of the chain remain.

## Main definitions

* `Surface.IsNonseparatingCurve C`: a simple closed curve with connected complement.
* `Surface.IsHumphriesSystem g c`: the curves `c i`, for `i` in `Surface.humphriesIndices g`,
  are non-separating and cross in the pattern `Surface.humphriesMeets`.
-/

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A subset `C` of a surface `X` is a *non-separating curve* if it is a simple closed curve
whose complement is connected.

See more: standard textbooks -/
def IsNonseparatingCurve (C : Set X) : Prop :=
  IsSimpleClosedCurve C ∧ IsConnected Cᶜ

/-- The labels of Humphries' curves in genus `g`: `0, …, 2 g` when `g ≥ 2` and `1, …, 2 g`
otherwise.

See more: bdsv-extended-3d-bordism-modular-objects p.29
Convention: the source's figure is of a general genus; in genus one, where there is no curve `0`, the labels are `1, 2`, and in genus zero there are none. -/
def humphriesIndices (g : ℕ) : Finset ℕ :=
  if 2 ≤ g then Finset.range (2 * g + 1) else Finset.Icc 1 (2 * g)

/-- The pairs of labels of Humphries' curves that cross: consecutive positive labels, and `0`
with `4`. -/
def humphriesMeets (i j : ℕ) : Prop :=
  (1 ≤ i ∧ j = i + 1) ∨ (1 ≤ j ∧ i = j + 1) ∨ (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0)

/-- The subsets `c i` of a surface `X`, for the labels `i` of genus `g`, form a *Humphries
system*: each is a non-separating curve, `c i` and `c (i + 1)` cross once for `1 ≤ i < 2 g`, so
that `c 1, …, c (2 g)` is a chain, for `g ≥ 2` the curve `c 0` crosses `c 4` once, and all other
pairs of these curves are disjoint.

See more: bdsv-extended-3d-bordism-modular-objects p.29
Convention: curves are unoriented subsets that cross topologically transversally; the system is fixed by its crossing pattern, not by a picture in ℝ³, and may lie in any space, where the source takes the closed surface of genus `g`; for `g ≤ 1` there is no `c 0`; values at other labels are not used. -/
structure IsHumphriesSystem (g : ℕ) (c : ℕ → Set X) : Prop where
  /-- Every curve is non-separating. -/
  isNonseparatingCurve : ∀ i ∈ humphriesIndices g, IsNonseparatingCurve (c i)
  /-- The pairs of the pattern cross once. -/
  crossOnce : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, humphriesMeets i j →
    CrossOnce (c i) (c j)
  /-- The other pairs are disjoint. -/
  disjoint : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, i ≠ j → ¬ humphriesMeets i j →
    Disjoint (c i) (c j)

end Surface
