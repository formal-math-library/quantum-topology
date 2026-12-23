/-
Surgery on an oriented link along oriented bands.
-/
import Canon.Knot.Basic
import Mathlib.Topology.Path

/-!
# Band surgery

A band for a link is an embedded square that meets the link in two opposite edges.  Surgery along
the band removes these two edges from the link and puts in the two other edges of the square.  For
an oriented link the band has to be oriented: the link runs along the two edges against the
boundary orientation of the square, and then the new link runs in the direction of the old one.

## Main definitions

* `Published3.IsOrientedBand b L`: the map `b` of the plane restricts to an oriented band for the
  oriented link `L`.
* `Published3.IsBandSurgery b L K`: the oriented link `K` is obtained from `L` by surgery along the
  disjoint oriented bands `b i`.
-/

open scoped Manifold ContDiff Function
open Set

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n m : ℕ}

/-- The map `b : ℝ × ℝ → M` restricts to an **oriented band** for the oriented link `L`:

* it is smooth and embeds the square `[0,1] × [0,1]`: it is injective there, and so is its
  differential at every point of the square;
* a point `b (s, t)` of the embedded square lies on `L` exactly when `s = 0` or `s = 1`;
* `L` runs along the edge `s = 0` in the direction of growing `t`, and along the edge `s = 1` in
  the direction of falling `t`: against the boundary orientation of the square.

See more: zemke-link-cobordisms-functoriality p.48
Convention: the square is `[0,1] × [0,1]`, not `[-1,1] × [-1,1]`; the manifold may have any dimension. -/
def IsOrientedBand (b : ℝ × ℝ → M) (L : Knot.Link I M n) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b ∧ InjOn b (Icc 0 1) ∧
    (∀ p ∈ Icc (0 : ℝ × ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b p)) ∧
    (∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ L.carrier ↔ p.1 = 0 ∨ p.1 = 1) ∧
    ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ k u, L k u = b p →
      ∃ r : ℝ, (p.1 = 0 → 0 < r) ∧ (p.1 = 1 → r < 0) ∧
        mfderiv 𝓘(ℝ, ℝ) I (L k) u (1 : ℝ) = r • mfderiv 𝓘(ℝ, ℝ × ℝ) I b p ((0, 1) : ℝ × ℝ)

/-- The oriented link `K` is obtained from the oriented link `L` by **surgery along the bands**
`b i`.  These are disjoint oriented bands for `L`, and `K` is the link `L(B)`, with its corners
rounded:

* outside the bands, `K` and `L` have the same points;
* in each band, `K` consists of two disjoint arcs which replace the free edges `t = 0` and `t = 1`:
  they have the same ends as these edges and meet the edges `s = 0` and `s = 1` only there;
* at every common point, `K` runs in the direction of `L`.

See more: zemke-link-cobordisms-functoriality p.48
Convention: the surgery is made along a family of disjoint bands at once, the source's case being one band; links are smooth, so the two arcs in a band may leave its free edges, to round the corners. -/
def IsBandSurgery {ι : Type*} (b : ι → ℝ × ℝ → M) (L : Knot.Link I M n) (K : Knot.Link I M m) :
    Prop :=
  (∀ i, IsOrientedBand (b i) L) ∧ Pairwise (Disjoint on fun i => b i '' Icc 0 1) ∧
    K.carrier \ ⋃ i, b i '' Icc 0 1 = L.carrier \ ⋃ i, b i '' Icc 0 1 ∧
    (∀ i, ∃ (c : Path ((0, 0) : ℝ × ℝ) (1, 0)) (d : Path ((0, 1) : ℝ × ℝ) (1, 1)),
      b i ⁻¹' K.carrier ∩ Icc 0 1 = range c ∪ range d ∧ Disjoint (range c) (range d) ∧
        ∀ u ∈ Ioo 0 1, (c u).1 ∈ Ioo 0 1 ∧ (d u).1 ∈ Ioo 0 1) ∧
    ∀ k u l v, K k u = L l v → ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) I (K k) u (1 : ℝ) = r • mfderiv 𝓘(ℝ, ℝ) I (L l) v (1 : ℝ)

end Published3
