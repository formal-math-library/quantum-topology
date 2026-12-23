/-
The linking matrix of a framed Hopf chain and the integrand of surgery on it.
-/
import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.Jacobi.WheelsPairing.Series

/-!
# Hopf chains in the rational surgery formula

A Hopf chain is a row of unknots, each of them linked with the next one as a Hopf link.  Rational
surgery on a component of a link is surgery on a framed Hopf chain around it.  In the formula of
Bar-Natan and Lawrence the components of the chain are integrated out, and the integrand is the
exponential of struts with the linking matrix as coefficients times wheels at both ends.

## Main definitions

* `Published2.HopfChain.linkingMatrix a`: the linking matrix of the chain with the framings `a i`.
* `Published2.HopfChain.integrand a`: the series integrated in the formula.
-/

noncomputable section

namespace Published2.HopfChain

open Jacobi

/-- The **linking matrix of the Hopf chain** with the framings `a 0, …, a (m - 1)`: the framings
stand on the diagonal, next to it stand ones, and all other entries are zero.

See more: bar-natan-lawrence-rational-surgery-formula p.9
Convention: the components are numbered along the chain and oriented so that neighbours have linking number one. -/
def linkingMatrix {R : Type*} [Zero R] [One R] {m : ℕ} (a : Fin m → R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => if i = j then a i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

/-- The **integrand of surgery on the Hopf chain** with the framings `a 0, …, a m`: the series
`exp (½ ∑ l_ij x_i x_j) Ω_{x_0} Ω_{x_m}` of open diagrams with legs labelled by the components,
where `l` is the linking matrix of the chain, `x_i x_j` is the strut with the labels `x_i` and `x_j`
and `Ω_x` is the wheels element with all legs labelled `x`.

It is the wheeled Kontsevich integral of the chain times `Ω_{x_i}` for every component, without the
constant factor, which stands in front of the integral. For a single unknot with the framing `p` it
is `exp (p x x / 2) Ω_x²`.

See more: bar-natan-lawrence-rational-surgery-formula p.49 ; bar-natan-lawrence-rational-surgery-formula p.38 ; bar-natan-lawrence-rational-surgery-formula p.48
Convention: the constant factor, a series of diagrams without legs, is left out: as on p. 49 it stands in front of the integral; the wheeled integral has the factor `Ω⁻¹` at each inner component, so that after multiplication by all the `Ω_x` only those of the two ends remain; for a single unknot (`m = 0`) this leaves `Ω²`. -/
def integrand {k : Type*} [Field k] [CharZero k] {m : ℕ} (a : Fin (m + 1) → k) :
    GradedCompletion (TangleSpace.degreePart k (colourKinds (m + 1))) :=
  quadraticExp (linkingMatrix a) * wheelsColour k 0 * wheelsColour k (Fin.last m)

end Published2.HopfChain

end
