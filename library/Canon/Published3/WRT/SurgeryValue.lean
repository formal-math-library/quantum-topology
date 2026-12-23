/-
The SU(2) and SO(3) invariants of Reshetikhin and Turaev, as functions of a framed link.
-/
import Canon.WRT.Pair

/-!
# The invariants of Reshetikhin and Turaev on framed links

A framed link in the 3-sphere gives a closed oriented 3-manifold by surgery, and the invariants of
this manifold are computed from the Kauffman bracket of the link.  The normalisation is that for
which the 3-sphere has the value `η` and the product of a circle and a 2-sphere the value `1`.

## Main definitions

* `Published3.WRT.IsSurgeryValue p A L z`: the complex number `z` is a value of the invariant on
  the framed link `L` in the 3-sphere.
-/

open scoped Manifold ContDiff
open Metric

namespace Published3.WRT

/-- The complex number `z` is a value of the invariant of Reshetikhin and Turaev `⟨M⟩`, at the unit
`A`, of the 3-manifold `M` given by surgery on the framed link `L` in the 3-sphere: it is the number
`η ^ (1 + n) κ ^ (-σ) ⟨ω, …, ω⟩_L`.  Here `n` is the number of components of `L`, `σ` is the
signature of its linking matrix, and the last factor is the Kauffman bracket of `L` with the Kirby
colour `ω` on every component; `η = (A² - A⁻²) / √(-p)`, and `κ = η ⟨ω⟩_{U₊}` with the unknot `U₊`
with framing `1`.

For odd `p = r` the Kirby colour is `ω'_r = ∑_{i=0}^{(r-3)/2} ⟨e_{2i}⟩ e_{2i}`, and this is the
`SO(3)` invariant `⟨M⟩'_r`; for `p = 2r` it is `ω_r = ∑_{i=0}^{r-2} ⟨e_i⟩ e_i`, and this is the
`SU(2)` invariant `⟨M⟩_r`.  The number is computed on some diagram of the link of `L`, with the
framings of `L` written on its components.

See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: a relation, as independence of the diagram is a theorem; `A` is meant to be a root of unity of order `2p`, any unit being allowed, and `√(-p) = i√p`; with `0⁻¹ = 0` in `κ ^ (-σ)`, `η = 0` for `p = 0` and no colours for `p ≤ 2`. -/
def IsSurgeryValue {n : ℕ} (p : ℕ) (A : ℂˣ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (z : ℂ) : Prop :=
  ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
    D.IsFramedDiagramOfSphere o f L ∧ z = _root_.WRT.pairDiagramValue p A D o f fun _ => true

end Published3.WRT
