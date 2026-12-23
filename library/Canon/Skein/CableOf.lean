/-
Parallel copies of a framed link, as a relation between framed links.
-/
import Canon.Skein.Cable

/-!
# Parallel copies of a framed link

For a framed link `L` and a natural number `k`, a framed link made of `k` parallel copies of `L`
has `k` thin bands inside every annulus of `L`, each running once along it. The parallel cable
`Skein.cable` builds such a link from a parametrisation of the annuli of `L`. Here the same is
said as a relation between two framed links, with no parametrisation named, so that one can
speak of the parallel copies of a framed link that is given only as a subset.

## Main definitions

* `Skein.FramedLink.IsCableOf L' k L`: the framed link `L'` consists of `k` parallel copies of
  the framed link `L`.
-/

open scoped Manifold

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- `L'.IsCableOf k L` says that the framed link `L'` consists of `k` parallel copies of the
framed link `L`: for some family of bands `b` sweeping out `L`, in the sense of
`Skein.IsBandFamily`, the link `L'` is the parallel cable `Skein.cable` of `b` in which every
band is replaced by `k` parallel bands inside it. When `L` is a framed knot these are `k`
parallel copies of the knot, pushed off along its framing; when `L` has several components, each
of them is replaced by `k` copies. For `k = 0` the link `L'` is empty, and for `k = 1` it is `L`.
For `k ≥ 2` the link `L'` depends on the family `b`, but in a Hausdorff manifold only up to
isotopy.

See more: le-roots-of-unity p.2
See more: bonahon-wong-representations-I p.8
Convention: one number `k` is used for all components, so for a knot `K` this is the link of `k` parallels `K^(k)`, and for a link the union of these over its components (separate numbers for separate components are the tuple cable `Skein.cable`); zero copies form the empty link and one copy is the link itself; the sources fix the parallel copies only up to isotopy, and here they are the parallel cable `Skein.cable` of any parametrisation of `L` by bands, any two of which are isotopic in a Hausdorff manifold. -/
def FramedLink.IsCableOf (L' : FramedLink I M) (k : ℕ) (L : FramedLink I M) : Prop :=
  haveI := L.isManifold
  haveI := L.t2Space
  ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
    L' = cable I b fun _ => k

end Skein
