/-
The quantum SU(2) invariant of framed links in the normalisation of Kirby and Melvin.
-/
import Canon.WRT.KirbyMelvin
import Canon.Diagram.FramedDiagram

/-!
# The quantum `SU(2)` invariant of framed links

The invariant `τ_r` of Witten, Reshetikhin and Turaev of a 3-manifold is computed from a framed link
on which surgery gives the manifold.  In the normalisation of Kirby and Melvin the 3-sphere has the
value `1`.  This file has the invariant as a function of a framed link diagram and of a framed link.

## Main definitions

* `Published3.WRT.kirbyMelvinValue r D o f`: the value of the framed link diagram `(D, f)`.
* `Published3.WRT.IsKirbyMelvinLinkValue r L t`: the number `t` is the value of the framed link `L`.
-/

open scoped Manifold
open Metric

namespace Published3.WRT

/-- The value `τ_r` of the framed link diagram `(D, f)` at `q^{1/4} = exp (π i / 2r)`, **in the
normalisation of Kirby and Melvin**: the number

`b ^ n c ^ σ ∑_k [k] J_{L, k}`, where `b = √(2/r) sin (π / r)`, `c = exp (-3πi (r - 2) / 4r)`.

The diagram has `n` components, and `σ` denotes the signature of its matrix of linking numbers, with
the framings `f` on the diagonal. The sum is the evaluation of the link with every component
coloured by `∑_{k = 1}^{r - 1} [k] k`, the Kirby colour.

See more: detcherry-kalfagianni-yang-tv-volume p.7
See more: ohtsuki-problems-invariants p.99
Convention: the first source's invariant `⟨M⟩_r` is `b` times this one, as its value at the 3-sphere is `b`; the orientation `o` is needed for the linking numbers only. -/
noncomputable def kirbyMelvinValue (r : ℕ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) : ℂ :=
  _root_.WRT.IsKirbyMelvinValue.diagramValue r D o f

/-- The complex number `t` is the value `τ_r` of the framed link `L` in the 3-sphere, for `r ≥ 2`,
in the normalisation of Kirby and Melvin: some diagram of `L`, with the framings of `L` on its
components, has the value `t`.

See more: detcherry-kalfagianni-yang-tv-volume p.7
See more: ohtsuki-problems-invariants p.99
Convention: a relation, as independence of the diagram is a theorem; normalisation as in `kirbyMelvinValue`; the sources have `r ≥ 3`. -/
def IsKirbyMelvinLinkValue {n : ℕ} (r : ℕ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (t : ℂ) : Prop :=
  2 ≤ r ∧ ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
    D.IsFramedDiagramOfSphere o f L ∧ t = kirbyMelvinValue r D o f

end Published3.WRT
