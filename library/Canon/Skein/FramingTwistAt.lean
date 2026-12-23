/-
One more positive twist of the framing of a chosen component of a framed oriented link.
-/
import Canon.Skein.Kauffman

/-!
# A twist of the framing of one component

A framed oriented link with `n` numbered components in a manifold `M` is given by a family of
bands `b i : ℝ × ℝ → M`, `i : Fin n`, as in `Skein.IsBandFamily`: the `i`-th component is the
closed curve `s ↦ b i (s, 0)`, the centre line of the `i`-th annulus, run in the direction of
increasing `s`, and its framing is the annulus.

For a component `k`, the link `L⁽¹⁾` has the same oriented components and the same annuli, except
that the annulus of `k` makes one more positive full turn about its centre line.  It is
determined by `L` and `k` up to isotopy only, and so it is described by a relation.

## Main definitions

* `Skein.IsFramingTwistAt o b k a`: the annulus `a` is the annulus of the component `k` of the
  framed oriented link `b` with one more positive full twist, so that `Function.update b k a`
  is the framed oriented link `L⁽¹⁾`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The annulus `a` is the annulus of the component `k` of the framed oriented link `b`, with one
more positive full twist.  Here `b` is a framed oriented link with `n` numbered components in
the oriented manifold `M`: a family of `n` pairwise disjoint annuli `b i`, whose centre lines
`s ↦ b i (s, 0)`, run in the direction of increasing `s`, are the oriented components.  The
conditions are: the family `Function.update b k a`, in which `a` has taken the place of the
`k`-th annulus and the other annuli are kept, is again a framed oriented link, the link
`L⁽¹⁾`; the centre line of `a` is the centre line of `b k`, run in the same direction; and the
framed link swept out by the new family is obtained from the framed link swept out by `b` by
one positive twist of the framing, a full right-handed turn of a band about its centre line
(`Skein.IsFramingTwist`).  The turn is then made by the annulus of `k`, since no other annulus
has changed.

See more: przytycki-skein-modules-handbook p.8
See more: przytycki-skein-modules-handbook p.8
Convention: a relation, `L⁽¹⁾` being fixed by `L` and `k` only up to isotopy: `a` is the new annulus of `k` and `Function.update b k a` is `L⁽¹⁾`. Components are numbered, each oriented by the parametrisation of its annulus. No twist exists unless `M` has dimension 3.
-/
def IsFramingTwistAt (o : Manifold.Orientation I M) {n : ℕ} (b : Fin n → ℝ × ℝ → M) (k : Fin n)
    (a : ℝ × ℝ → M) : Prop :=
  IsBandFamily I b ∧ IsBandFamily I (Function.update b k a) ∧
    (∃ ρ : ℝ → ℝ, StrictMono ρ ∧ ∀ s, a (s, 0) = b k (ρ s, 0)) ∧
    ∃ L L' : FramedLink I M, (L : Set M) = bandSet b ∧
      (L' : Set M) = bandSet (Function.update b k a) ∧ IsFramingTwist o L L'

end Skein
