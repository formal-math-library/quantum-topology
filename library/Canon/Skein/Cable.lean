/-
Parallel cables of framed links.
-/
import Canon.Skein.FramedLink

/-!
# Parallel cables of framed links

A framed link is a union of bands.  When its bands are parametrised by maps `b i : ℝ × ℝ → M`,
the `i`-th band being the image of the strip `ℝ × [-1, 1]`, every choice of multiplicities `k i`
gives a parallel cable: the `i`-th band is replaced by `k i` thinner bands inside it, each running
once along it.

## Main definitions

* `Skein.FramedLink.ofSet I S`: the framed link with underlying subset `S`, or the empty link
  when `S` is not swept out by bands.
* `Skein.parallelStrip k`: the widths of `k` parallel strips inside the strip `ℝ × [-1, 1]`.
* `Skein.cable I b k`: the parallel cable of the bands `b` with multiplicities `k`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open Classical in
/-- The framed link whose underlying subset is `S`, for a subset `S` of `M` that is swept out by
some family of bands; for every other subset of `M`, the empty link. -/
def FramedLink.ofSet [IsManifold I ∞ M] [T2Space M] (S : Set M) : FramedLink I M :=
  if h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ S = bandSet b then ⟨S, h⟩ else ∅

/-- The second coordinates of `k` parallel strips inside the strip `ℝ × [-1, 1]`.  The interval
`[-1, 1]` is cut into `2 * k - 1` intervals of the same length, and the first, the third, and so
on up to the last of them are kept: the `j`-th kept interval, for `j = 0, …, k - 1`, is the set
of `t` at distance at most `1 / (2 * k - 1)` from its midpoint `-1 + (4 * j + 1) / (2 * k - 1)`.
For `k = 1` this is all of `[-1, 1]`, and for `k = 0` it is empty. -/
def parallelStrip (k : ℕ) : Set ℝ :=
  {t | ∃ j : ℕ, j < k ∧
    |t - (-1 + (4 * (j : ℝ) + 1) / (2 * (k : ℝ) - 1))| ≤ 1 / (2 * (k : ℝ) - 1)}

/-- The parallel cable of a framed link.  The maps `b i : ℝ × ℝ → M` parametrise the bands of a
framed link as in `Skein.IsBandFamily`: the `i`-th band is the image of the strip `ℝ × [-1, 1]`,
and its core runs in the direction of the first coordinate.  The cable `cable I b k` is the
framed link obtained by replacing, for every `i`, the `i`-th band by `k i` parallel bands inside
it, namely the images of the strips `ℝ × J` for the `k i` intervals `J` that make up
`parallelStrip (k i)`.  A component with `k i = 0` is removed, and a component with `k i = 1`
is left as it is.  For a framed link given by curves with a normal vector field, this is the link
made of `k i` parallel copies of the `i`-th curve, pushed off in the direction of its framing.

See more: le-roots-of-unity p.2
See more: bullock-frohman-kania-bartoszynska-understanding p.11
See more: bonahon-wong-representations-I p.8
Convention: the parallel copies of a component are bands inside its given band, at the second coordinates of `parallelStrip`, so the cable depends on the parametrisation only through these strips; if the maps `b` are such that the union of these bands is not a framed link, the value is the empty link. -/
def cable [IsManifold I ∞ M] [T2Space M] {n : ℕ} (b : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) : FramedLink I M :=
  FramedLink.ofSet I {x | ∃ i s t, t ∈ parallelStrip (k i) ∧ b i (s, t) = x}

end Skein
