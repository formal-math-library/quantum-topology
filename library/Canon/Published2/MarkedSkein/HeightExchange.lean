/-
The height exchange relation for the tangles of a marked surface.
-/
import Canon.Published2.MarkedSkein.Lift
import Canon.Skein.MulticurveLinkRelations

/-!
# The height exchange relation

In the skein algebra of a marked surface the order of two ends at a marked point matters only up
to a power of the parameter: if two ends are next to each other in height, the tangle in which the
clockwise end is the higher one is `q` times the tangle in which it is the lower one.  This file
states the relation for any function of tangles, in terms of the links which describe them.

## Main definitions

* `Published2.MarkedSkein.exchangeStrands`: the link with the heights of two strands exchanged.
* `Published2.MarkedSkein.HasHeightExchange o hM q f`: the function `f` satisfies the relation.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.MarkedSkein

open Skein Skein.HomotopicMulticurves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

open Classical in
/-- Exchanging two strands through one point does not change the point through which a strand
passes. -/
private theorem swap_mem_iff {X : Multiset (MarkedCurve I S M)} {p : S} {a b : X × ℝ}
    (ha : a ∈ multicurveStrands X p) (hb : b ∈ multicurveStrands X p) (p' : S) (x : X × ℝ) :
    Equiv.swap a b x ∈ multicurveStrands X p' ↔ x ∈ multicurveStrands X p' := by
  have key : ∀ c ∈ multicurveStrands X p, (c ∈ multicurveStrands X p' ↔ p = p') := fun c hc =>
    ⟨fun h => hc.2.symm.trans h.2, fun h => h ▸ hc⟩
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, key _ ha, key _ hb]
  · rw [h2, key _ ha, key _ hb]
  · exact Iff.rfl

open Classical in
/-- The link `L` with the heights of the strands `a` and `b` through the point `p` **exchanged**:
the curves are the same, and in the order of the strands at `p` the strand `a` takes the place of
`b` and `b` that of `a`.  At all other points the order is not changed. -/
def exchangeStrands (L : MulticurveLink I M) {p : S} {a b : L.curves × ℝ}
    (ha : a ∈ multicurveStrands L.curves p) (hb : b ∈ multicurveStrands L.curves p) :
    MulticurveLink I M where
  curves := L.curves
  transverse := L.transverse
  Over x y := L.Over (Equiv.swap a b x) (Equiv.swap a b y)
  mem_of_over x y h := by
    simpa only [swap_mem_iff ha hb] using L.mem_of_over _ _ h
  over_total p' x hx y hy :=
    L.over_total p' _ ((swap_mem_iff ha hb p' x).2 hx) _ ((swap_mem_iff ha hb p' y).2 hy)
  over_trans x y z := L.over_trans _ _ _
  over_antisymm p' hp' x hx y hy h h' := (Equiv.swap a b).injective
    (L.over_antisymm p' hp' _ ((swap_mem_iff ha hb p' x).2 hx) _ ((swap_mem_iff ha hb p' y).2 hy)
      h h')

open Classical in
/-- The function `f` on the tangles of the marked surface `(S, M)` satisfies the **height exchange
relation** with the parameter `q`.  That is, let a link `L` have two ends `a` and `b` at the marked
point `p` which are next to each other in height, `a` above `b`, every other end at `p` being above
both or below both; and let `a` be clockwise from `b`.  Then the value of `f` at a tangle described
by `L` is `q` times its value at a tangle described by `L` with the heights of `a` and `b`
exchanged.  The tangles are lifts of the links at any admissible heights, see
`Published2.MarkedSkein.liftedTangle`.

In the skein algebra of a marked surface the class of a tangle satisfies this relation.

See more: muller-skein-cluster-marked-surfaces p.10
See more: karuo-korinman-semi-weight p.33
Convention: stated for links without simultaneous ends, which are those that have lifts: both equal a power of the square root of q times the link with the two ends simultaneous, and q is the quotient; the marked points are isolated. -/
def HasHeightExchange (o : Manifold.Orientation I S) (hM : IsTotallyDisconnected M)
    {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (q : Rˣ)
    (f : MarkedTangle I M → N) : Prop :=
  ∀ (L : MulticurveLink I M)
    (hL : ∀ x ∈ L.curves, ∀ t, x.toFun t ∈ I.boundary S ↔ x.toFun t ∈ M) (p : S) (a b)
    (ha : a ∈ multicurveStrands L.curves p) (hb : b ∈ multicurveStrands L.curves p),
    p ∈ M → a ≠ b → L.Over a b →
    (∀ x ∈ multicurveStrands L.curves p, x ≠ a → x ≠ b → (L.Over x a ↔ L.Over x b)) →
    MulticurveLink.IsClockwiseFrom o p (a.1.1.outward a.2) (b.1.1.outward b.2) →
    ∀ (η η') (r r') (h : IsAdmissible L η r) (h' : IsAdmissible (exchangeStrands L ha hb) η' r'),
      f (liftedTangle L hM hL h) =
        (q : R) • f (liftedTangle (exchangeStrands L ha hb) hM hL h')

end Published2.MarkedSkein
