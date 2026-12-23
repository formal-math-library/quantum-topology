import Canon.Published2.DehnTwist.Band

/-!
# Chains of plumbed annuli

A chain of simple closed curves on a surface is a sequence of curves in which neighbours cross once
and the others are disjoint.  Annular bands around such curves are plumbed: two neighbours overlap
in a square, which each of them crosses once, in directions perpendicular to each other.  The Dehn
twist along a band is `Published2.DehnTwist.AnnularBand.twist`.

## Main definitions

* `Published2.DehnTwist.AnnularBand.IsPlumbed b b'`: two bands are plumbed.
* `Published2.DehnTwist.AnnularBand.IsPlumbedChain b`: a chain of bands, each plumbed into the next.
-/

open scoped Manifold ContDiff
open Set Topology

namespace Published2.DehnTwist.AnnularBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- Two annular bands in a surface are *plumbed*: they overlap exactly in a square, which is the
piece of the first over an arc `α` of the circle and the piece of the second over an arc `α'`, and
there the two parametrisations differ by a quarter turn, so that either band runs across the other.

See more: Stallings, Constructions of fibred knots and links
Convention: the heights of either band are the parameters of the arc of the other; the arcs may run either way round the circle. -/
def IsPlumbed (b b' : AnnularBand I S) : Prop :=
  ∃ α α' : Icc (0 : ℝ) 1 → Circle, IsEmbedding α ∧ IsEmbedding α' ∧
    (∀ s t, b (α s, t) = b' (α' t, unitInterval.symm s)) ∧
    range b ∩ range b' = range fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => b (α q.1, q.2)

/-- The annular bands `b 0, …, b (n - 1)` form a *chain*: each is plumbed into the next one, and
bands that are not neighbours are disjoint.  Their cores are a chain of simple closed curves.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Wajnryb, An elementary approach to the mapping class group of a surface, arXiv:math/9912248,
Lemma 21; Aramayona and Souto, Homomorphisms between mapping class groups, arXiv:1011.1855 -/
def IsPlumbedChain {n : ℕ} (b : Fin n → AnnularBand I S) : Prop :=
  ∀ i j : Fin n, ((i : ℕ) + 1 = j → IsPlumbed (b i) (b j)) ∧
    ((i : ℕ) + 1 < j → Disjoint (range (b i)) (range (b j)))

end Published2.DehnTwist.AnnularBand
