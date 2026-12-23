/-
The invariant `θ_p` of Blanchet, Habegger, Masbaum and Vogel, on framed link diagrams and on framed
links.
-/
import Canon.Diagram.FramedDiagram
import Canon.WRT.Bracket

/-!
# The invariant `θ_p` of a framed link

For `p ≥ 3` and a primitive `2p`-th root of unity `A`, the Kauffman bracket at `A` of a framed link
with the colour `Ω_p = ∑_{i=0}^{n-1} ⟨e_i⟩ e_i`, `n = ⌊(p - 1) / 2⌋`, on every component becomes an
invariant of the 3-manifold given by surgery on the link when it is divided by a power of the
brackets of the unknots with framing `1` and `-1` so coloured.  For even `p = 2r` this is the
`SU(2)` invariant of Reshetikhin and Turaev at the level `r`, for odd `p` the `SO(3)` invariant.

## Main definitions

* `Published3.WRT.thetaValue p A D o f`: the number `θ_p` computed on a framed link diagram.
* `Published3.WRT.IsThetaValue p A L z`: the number `z` is a value of `θ_p` on the framed link `L`
  in the 3-sphere.
-/

open scoped Manifold ContDiff
open Metric

namespace Published3.WRT

/-- The number `θ_p` of a framed link diagram `(D, f)` at a unit `A` of a field:
`⟨Ω_p, …, Ω_p⟩ / (⟨Ω_p⟩_{U₊} ^ b₊ * ⟨Ω_p⟩_{U₋} ^ b₋)`.
Here `⟨Ω_p, …, Ω_p⟩` is the Kauffman bracket at `A` of the framed link drawn by `(D, f)` with every
component coloured by `Ω_p = ∑_{i=0}^{n-1} ⟨e_i⟩ e_i`, where `n` is the integer part of
`(p - 1) / 2`, the numbers `⟨Ω_p⟩_{U₊}` and `⟨Ω_p⟩_{U₋}` are the same for the unknots with framing
`1` and `-1`, and `b₊`, `b₋` are the numbers of positive and of negative eigenvalues of the linking
matrix of the framed link.  The orientation `o` of the diagram serves only to form the linking
matrix and the writhes of the components.

See more: habiro-unified-wrt p.37
See more: detcherry-kalfagianni-sikora-small-manifolds p.9
Convention: `A` is any unit, meant to be a primitive `2p`-th root of unity, and `x / 0 = 0`; for `p = 2r` this is the first source's `τ_ζ` with `ζ^{1/4} = -A`, for odd `p` the second source's `SO(3)` invariant with `ζ = A`, no further link, and the same colour on the unknots of the denominator. -/
noncomputable def thetaValue {K : Type*} [Field K] (p : ℕ) (A : Kˣ) (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ) : K :=
  _root_.WRT.colouredSum A (Finset.range ((p - 1) / 2)) D o f /
    (_root_.WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) 1 ^
        ((_root_.WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).posInertia *
      _root_.WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) (-1) ^
        ((_root_.WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).negInertia)

/-- The complex number `z` is a value of the invariant `θ_p` of Blanchet, Habegger, Masbaum and
Vogel, `p ≥ 3`, of the framed link `L` in the 3-sphere at the unit `A`: it is the number
`⟨Ω_p, …, Ω_p⟩ / (⟨Ω_p⟩_{U₊} ^ b₊ * ⟨Ω_p⟩_{U₋} ^ b₋)` computed by `Published3.WRT.thetaValue` on
some diagram of the link of `L`, with the framings of `L` written on its components.  For odd `p`
it is a value of the `SO(3)` invariant of Reshetikhin and Turaev.

See more: habiro-unified-wrt p.37
See more: detcherry-kalfagianni-sikora-small-manifolds p.9
Convention: a relation, as independence of the diagram is a theorem; `p = 2r` is the first source's case and odd `p` the second's; there is no value for `p < 3`; any unit `A` is allowed, meant to be a primitive `2p`-th root of unity. -/
def IsThetaValue {n : ℕ} (p : ℕ) (A : ℂˣ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : ℂ) : Prop :=
  3 ≤ p ∧ ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
    D.IsFramedDiagramOfSphere o f L ∧ z = thetaValue p A D o f

end Published3.WRT
