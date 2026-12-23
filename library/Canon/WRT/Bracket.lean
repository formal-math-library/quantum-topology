/-
The surgery formula of Reshetikhin and Turaev on a framed link diagram, in Kauffman bracket form.
-/
import Canon.Diagram.Linking
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.LinkPoly.MultiBracket
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The surgery formula on a framed link diagram

A framed link in the 3-sphere is drawn as a link diagram with an integer, the framing, on each
component.  Colouring every component with the Kirby colour and taking the Kauffman bracket gives
a number; divided by suitable powers of the same numbers for the unknots of framing `1` and `-1`
it is the invariant of Reshetikhin and Turaev of the 3-manifold obtained by surgery on the link.
This file contains the formula as a function of the diagram.

A diagram draws each component with its blackboard framing, the writhe of the component.  A
component whose framing differs from its writhe by `k` is the blackboard-framed component with `k`
full twists added, and a full twist multiplies a component coloured by the Chebyshev polynomial
`e_n` by `μ_n = (-1)^n A^(n(n+2))`.  The twists are therefore put into the colours.

## Main definitions

* `WRT.twistFactor A n`: the factor `μ_n = (-1)^n A^(n(n+2))` of a full twist on the colour `e_n`.
* `WRT.twistedColor A s k`: the colour `∑_{i ∈ s} ⟨e_i⟩ e_i` with `k` full twists.
* `WRT.colouredSum A s D o f`: the Kauffman bracket of the framed diagram `(D, f)` with every
  component coloured by `∑_{i ∈ s} ⟨e_i⟩ e_i`.
* `WRT.colouredStabilizer A s ε`: the same for the unknot with framing `ε`.
* `WRT.framedLinkingMatrix D o f`: the linking matrix of the framed diagram.
* `WRT.diagramInvariant A r D o f`: the invariant of level `r` computed on the framed diagram
  `(D, f)`; it is `1` for `r = 1`.
-/

open Polynomial

namespace WRT

variable {R : Type*} [CommRing R]

/-- The twist factor `μ_n = (-1)^n A^(n(n+2))`: adding one full positive twist to a component
coloured by the Chebyshev polynomial `e_n` multiplies the Kauffman bracket by `μ_n`.  For `n = 1`
this is the factor `-A³` of a positive curl. -/
def twistFactor (A : Rˣ) (n : ℕ) : Rˣ :=
  (-1) ^ n * A ^ (n * (n + 2))

/-- The colour `∑_{i ∈ s} ⟨e_i⟩ μ_i^k e_i`, a polynomial in the core `z` of the solid torus: the
colour `∑_{i ∈ s} ⟨e_i⟩ e_i` with `k` full twists added.  Here `e_i` is the `i`-th Chebyshev
polynomial `Polynomial.Chebyshev.S R i`, `⟨e_i⟩` is its value at `-A² - A⁻²`, and `μ_i` is the
twist factor.  For `s = {0, …, r - 2}` and `k = 0` this is the Kirby colour `ω_r`. -/
noncomputable def twistedColor (A : Rˣ) (s : Finset ℕ) (k : ℤ) : R[X] :=
  ∑ i ∈ s, C ((Chebyshev.S R i).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) *
    ((twistFactor A i ^ k : Rˣ) : R)) * Chebyshev.S R i

/-- The Kauffman bracket, at the unit `A`, of the framed link diagram `(D, f)` with every
component coloured by `∑_{i ∈ s} ⟨e_i⟩ e_i`.  The integer `f c` is the framing of the component
`c`; the diagram draws `c` with the framing `D.linking o c c`, its writhe, so the colour of `c`
is taken with `f c - D.linking o c c` full twists. -/
noncomputable def colouredSum (A : Rˣ) (s : Finset ℕ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) : R :=
  LinkPoly.multiBracketAt A D fun c => twistedColor A s (f c - D.linking o c c)

/-- The Kauffman bracket, at the unit `A`, of the unknot with framing `ε` coloured by
`∑_{i ∈ s} ⟨e_i⟩ e_i`: the number `∑_{i ∈ s} ⟨e_i⟩² μ_i^ε`. -/
noncomputable def colouredStabilizer (A : Rˣ) (s : Finset ℕ) (ε : ℤ) : R :=
  (twistedColor A s ε).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ))

/-- The linking matrix of the framed link diagram `(D, f)`: the entry at two different components
is their linking number in the oriented diagram, and the diagonal entry at a component is its
framing. -/
def framedLinkingMatrix (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) :
    Matrix D.Component D.Component ℤ :=
  Matrix.of fun a b => if a = b then f a else D.linking o a b

/-- The invariant of Reshetikhin and Turaev of level `r` at the unit `A` of a field, computed on
the framed link diagram `(D, f)`.  For `r = 1`, the case `ζ = 1` of the source, it is `1`.
Otherwise it is

`τ = I(D, f) / (I(U₊) ^ σ₊ * I(U₋) ^ σ₋)`.

Here `I(D, f)` is the Kauffman bracket of the framed diagram with every component coloured by the
Kirby colour `ω_r = ∑_{i=0}^{r-2} ⟨e_i⟩ e_i`, the numbers `I(U₊)` and `I(U₋)` are the same for the
unknots with framing `1` and `-1`, and `σ₊`, `σ₋` are the numbers of positive and of negative
eigenvalues of the linking matrix of the framed diagram.  The orientation `o` of the diagram is
used only to form the linking matrix and the writhes of the components, and the number does not
depend on it.

See more: habiro-unified-wrt p.37
Convention: written with the Kauffman bracket at `A`; the source's `ζ^{1/4}` is `-A`, its `V_i` is `(-1)^i e_i`, so a full twist acts on `V_n` by `ζ^{n(n+2)/4}`; `r = 1` is the source's `ζ = 1`; outside the source's `r ≥ 2` and `A` a primitive `4r`-th root of unity the same formula is taken, with `x / 0 = 0`. -/
noncomputable def diagramInvariant {K : Type*} [Field K] (A : Kˣ) (r : ℕ) (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ) : K :=
  if r = 1 then 1
  else
    colouredSum A (Finset.range (r - 1)) D o f /
      (colouredStabilizer A (Finset.range (r - 1)) 1 ^
          ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).posInertia *
        colouredStabilizer A (Finset.range (r - 1)) (-1) ^
          ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).negInertia)

end WRT
