/-
The invariant of Blanchet, Habegger, Masbaum and Vogel of a closed oriented 3-manifold with a
framed link in it, computed on a surgery presentation of signature zero.
-/
import Canon.WRT.Pair

/-!
# The invariant `⟨M, L⟩_A` of a 3-manifold with a framed link, at an odd level

Let `p ≥ 3` be odd, let `A` be a primitive `2p`-th root of unity and let `d` be a square root of
`-p / (A² - A⁻²)²`.  A closed oriented 3-manifold `M` with a framed link `Λ` in it is presented by
a framed link `L ∪ L₀` in the 3-sphere: surgery along `L` gives `M` and carries `L₀` onto a link
isotopic to `Λ`.  When the linking matrix of `L` has signature zero, the number

`⟨M, Λ⟩_A = d ^ (-1 - n(L)) ⟨L(Ω_p) ∪ L₀⟩`

is the invariant in the normalisation of Blanchet, Habegger, Masbaum and Vogel.  Here `n(L)` is
the number of components of `L`, the colour `Ω_p = ∑_{i=0}^{(p-3)/2} ⟨e_i⟩ e_i` is put on every
component of `L`, and the bracket is the Kauffman bracket at `A`.

As the invariants of `Canon.WRT.Pair`, this one is defined as a relation: a number is a value of
`⟨M, Λ⟩_A` when the formula gives it on some presentation of signature zero.

## Main definitions

* `WRT.IsBHMVPairValue.diagramValue p A d D o f c`: the formula on a framed link diagram whose
  components are divided into surgery components and link components.
* `WRT.IsBHMVPairValue.IsDiagram D o f c M oM Λ`: the diagram presents `M` with a link isotopic
  to `Λ`, and the linking matrix of its surgery components has signature zero.
* `WRT.IsBHMVPairValue p A d M oM Λ z`: the number `z` is a value of `⟨M, Λ⟩_A`.
-/

open scoped Manifold ContDiff
open Metric Polynomial

noncomputable section

namespace WRT

/-- The number `d ^ (-1 - n) ⟨Ω, …, Ω, L₀⟩` attached to a framed link diagram `(D, f)` whose
components are divided by `c` into surgery components (`c a = true`) and link components
(`c a = false`).  Here `n` is the number of surgery components, and the last factor is the
Kauffman bracket at `A` of the framed link drawn by `(D, f)` with every surgery component
coloured by `Ω_p = ∑_{i=0}^{(p-3)/2} ⟨e_i⟩ e_i`, the sum over the colours `0, …, (p - 1) / 2 - 1`,
and every link component coloured by the core `z` of the solid torus.  A component `a` is drawn
by the diagram with its writhe as framing, so its colour is taken with `f a - D.linking o a a`
full twists, each of which multiplies the core `z` by `-A³`. -/
def IsBHMVPairValue.diagramValue (p : ℕ) (A : ℂˣ) (d : ℂ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (c : D.Component → Bool) : ℂ :=
  d⁻¹ ^ (1 + Fintype.card {a // c a = true}) *
    LinkPoly.multiBracketAt A D fun a =>
      if c a = true then twistedColor A (Finset.range ((p - 1) / 2)) (f a - D.linking o a a)
      else C (((twistFactor A 1 ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * X

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The framed link diagram `(D, f)`, with the orientation `o` of the code and with its
components divided by `c` into surgery components and link components, is a presentation of
signature zero of the oriented 3-manifold `(M, oM)` with the framed link `Λ`: it presents
`(M, oM)` together with a framed link isotopic to `Λ` (`WRT.IsPairDiagram`), and the linking
matrix of its surgery components, whose diagonal entries are their framings, has signature
zero. -/
def IsBHMVPairValue.IsDiagram (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ)
    (c : D.Component → Bool) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) : Prop :=
  (∃ Λ₀ : Skein.FramedLink I M, Λ₀.IsotopicB Λ ∧ IsPairDiagram D o f c M oM Λ₀) ∧
    (((framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature = 0

/-- The number `z` is a value of the invariant `⟨M, Λ⟩_A` of Blanchet, Habegger, Masbaum and
Vogel of the pair `(M, Λ)`, an oriented 3-manifold `(M, oM)` with a framed link `Λ` in it, for an
odd integer `p ≥ 3`, a primitive `2p`-th root of unity `A` and a square root `d` of
`-p / (A² - A⁻²)²`:

`⟨M, Λ⟩_A = d ^ (-1 - n(L)) ⟨L(Ω_p) ∪ L₀⟩`

for a framed link `L` in the 3-sphere with `n(L)` components whose linking matrix has signature
zero and on which surgery gives `M`, and a framed link `L₀` in the complement of `L` whose image
in `M` is isotopic to `Λ`.  The last factor is the Kauffman bracket at `A`, with the value `1` on
the empty link, of the link `L ∪ L₀` in the 3-sphere with every component of `L` coloured by
`Ω_p = ∑_{i=0}^{(p-3)/2} ⟨e_i⟩ e_i` and the components of `L₀` kept; `e_i` is the `i`-th
Chebyshev polynomial in the core of the solid torus and `⟨e_i⟩` its bracket.

The values are computed by `WRT.IsBHMVPairValue.diagramValue` on the framed link diagrams that
present the pair with signature zero (`WRT.IsBHMVPairValue.IsDiagram`).

See more: gilmer-masbaum-skein-surface-times-circle p.6
See more: gilmer-masbaum-skein-surface-times-circle p.6
Convention: a relation (no presentation of signature zero, no value; independence of it is a theorem); `d` is the source's `D`; no value unless `p ≥ 3` is odd, `A` is a primitive `2p`-th root of unity and `d² = -p / (A² - A⁻²)²`; the manifold, a result of surgery, is closed and connected. -/
def IsBHMVPairValue (p : ℕ) (A : ℂˣ) (d : ℂ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (z : ℂ) :
    Prop :=
  Odd p ∧ 3 ≤ p ∧ IsPrimitiveRoot A (2 * p) ∧
    d ^ 2 = -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 ∧
    ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool),
      IsBHMVPairValue.IsDiagram D o f c M oM Λ ∧ z = IsBHMVPairValue.diagramValue p A d D o f c

end WRT
