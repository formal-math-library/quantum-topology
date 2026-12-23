/-
The surgery formula of Blanchet, Habegger, Masbaum and Vogel on a framed link diagram whose
components are divided into surgery components and link components.
-/
import Canon.Export.TQFT.LevelConstants

/-!
# The surgery formula on a marked diagram

A closed oriented 3-manifold with a framed link in it is the result of surgery on a framed link `L`
in the 3-sphere together with the image of a framed link `L'` in the complement of `L`.  It is drawn
as one framed link diagram `(D, o, f)` of `L ∪ L'`: a code `D` with an orientation `o` and an
integer `f a`, the framing, for each component `a`.  A function `c` marks the surgery components,
those of `L`, with `true` and the link components, those of `L'`, with `false`.  This file has the
number that the skein theory attaches to such a diagram and two of its ingredients.

## Main definitions

* `Published3.MarkedDiagram.signature D o f c`: the signature `σ(L)` of the surgery link.
* `Published3.MarkedDiagram.bracket A s D o f c m`: the Kauffman bracket of `L ∪ L'` with the Kirby
  colour on the surgery components and a colour `e_(m a)` on each link component `a`.
* `Published3.MarkedDiagram.pairValue p A D o f c`: the number
  `η ^ (1 + n(L)) κ ^ (-σ(L)) ⟨ω_p, …, ω_p, L'⟩`.
-/

open Polynomial

noncomputable section

namespace Published3.MarkedDiagram

/-- The signature `σ(L)` of the surgery link `L` of a marked framed diagram: the number of positive
minus the number of negative eigenvalues of the linking matrix of `L`, which has the framings of the
components of `L` on the diagonal and their linking numbers off it.  The other components of the
diagram do not count.

See more: blanchet-hecke-algebras-modular p.13
Convention: the diagram is oriented so that its linking numbers are defined; another orientation gives the same signature. -/
def signature (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ)
    (c : D.Component → Bool) : ℤ :=
  (((WRT.framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
    Subtype.val).map (Int.cast : ℤ → ℝ)).signature

/-- The Kauffman bracket, at the unit `A` of a commutative ring, of the framed link `L ∪ L'` of a
marked framed diagram with every surgery component coloured by `Ω = ∑_{i ∈ s} ⟨e_i⟩ e_i` and
the link component `a` coloured by `e_(m a)`.

A component coloured by a polynomial in the core `z` of the solid torus is replaced by the
combination of parallel copies of itself, along its framing, that the polynomial describes: `z ^ k`
stands for `k` copies.  The polynomials `e_i` are given by `e_0 = 1`, `e_1 = z` and
`e_(i+1) = z e_i - e_(i-1)`, and `⟨e_i⟩` is the bracket of the unknot coloured by `e_i`.  So a link
component with the colour `1` is kept as it is, and one with the colour `0` is left out.

A component is drawn with its writhe as framing, so its colour is taken with as many full twists as
its framing exceeds the writhe; a full twist multiplies `e_i` by `(-1) ^ i A ^ (i (i + 2))`.

See more: gilmer-masbaum-skein-surface-times-circle p.6
See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: `s` is any finite set of colours: `s = {0, …, (p - 3) / 2}` gives the first source's `Ω_p`, and `{0, …, r - 2}` and `{0, 2, …, r - 3}` give the second's `ω_r` and `ω'_r`, whose last entry `1` stands for link components kept as they are; the bracket of the empty link is 1. -/
def bracket {R : Type*} [CommRing R] (A : Rˣ) (s : Finset ℕ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (c : D.Component → Bool) (m : D.Component → ℕ) : R :=
  LinkPoly.multiBracketAt A D fun a =>
    if c a = true then WRT.twistedColor A s (f a - D.linking o a a)
    else C ((WRT.twistFactor A (m a) ^ (f a - D.linking o a a) : Rˣ) : R) *
      Chebyshev.S R (m a)

/-- The number `η ^ (1 + n(L)) κ ^ (-σ(L)) ⟨ω_p, …, ω_p, L'⟩` that the theory of Blanchet,
Habegger, Masbaum and Vogel at a root of unity `A` of order `2p` attaches to a marked framed diagram
of `L ∪ L'`.  Here `n(L)` is the number of surgery components, `σ(L)` is the signature of their
linking matrix, and the last factor is the Kauffman bracket with the Kirby colour `ω_p` on the
surgery components and the link components kept.  The constants are `η = (A² - A⁻²) / √(-p)` and
`κ = η ⟨ω_p⟩_{U₊}`, with `U₊` the unknot with framing `1`.

If surgery on `L` gives the manifold `M` and carries `L'` to the framed link `Λ`, this is the
invariant `⟨M, Λ⟩`; the values of `WRT.IsPairValue` are these numbers.

See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: the source's `⟨M, L'⟩_r` is `p = 2r` and its `⟨M, L'⟩'_r` is `p = r` odd; `√(-p) = i √p`; any unit `A` is allowed, with `0⁻¹ = 0` in the power of `κ`, and any `p`, with `η = 0` for `p = 0` and no colours for `p ≤ 2`. -/
def pairValue (p : ℕ) (A : ℂˣ) (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ)
    (c : D.Component → Bool) : ℂ :=
  Export.levelEta p A ^ (1 + Fintype.card {a // c a = true}) *
    Export.levelKappa p A ^ (-signature D o f c) *
      bracket A (WRT.levelColours p) D o f c fun _ => 1

end Published3.MarkedDiagram

end
