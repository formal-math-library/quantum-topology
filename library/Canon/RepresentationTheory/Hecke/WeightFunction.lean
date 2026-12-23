import Canon.GroupTheory.SpecificGroups.SLTwo.Semigroup
import Canon.RepresentationTheory.Hecke.Iwahori
import Mathlib.Algebra.MvPolynomial.Rename

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The split (equal-parameter) case: the weight function `L` is the length function `ℓ` itself,
`L(w) = ℓ(w)` for all `w ∈ W`; then `v_s = v^{L(s)} = v` for every simple reflection `s`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §3.1, p. 22.
Catalogue: rt-def-equal-parameter-case. -/
def IsEqualParameter (L : W → ℤ) : Prop :=
  ∀ w, L w = cs.length w

/-- The Bott–Samelson element `b(s) = (T_r + 1) ⋯ (T_t + 1)` of a finite sequence
`s = (r, …, t)` of simple reflections, in the Iwahori–Hecke algebra with the generic parameters
`(T_s − q)(T_s + 1) = 0`; `b(∅) = 1`. It depends on the sequence, not only on its product in `W`.
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln über Polynomringen*,
Bemerkung 5.12, p. 17.
Catalogue: rt-not-bott-samelson-element-b-hecke-algebra. -/
def bottSamelsonElement (ω : List B) :
    cs.iwahoriHeckeAlgebra (CoxeterMatrix.HeckeParameters.generic M) :=
  (ω.map fun i ↦ cs.iwahoriHeckeGenerator _ i + 1).prod

end CoxeterSystem

namespace CoxeterSystem

variable {n : ℕ} {W : Type*} [Group W]

/-- The two-parameter weight function `L = (a, b)` on the Weyl group `W_n` of type `B_n`:
`L(s_i) = a` for `1 ≤ i ≤ n − 1` and `L(s_n) = b`, extended along reduced expressions,
`L(s_{i_1} ⋯ s_{i_q}) = L(s_{i_1}) + ⋯ + L(s_{i_q})` (here `s_n` is the index `n - 1` of
`CoxeterMatrix.B n`, the end of the bond `4`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.11, p. 108.
Catalogue: rt-con-two-parameter-weight-function-l-wn. -/
def twoParameterWeight (cs : CoxeterSystem (CoxeterMatrix.B n) W) (a b : ℤ) (w : W) : ℤ :=
  ((cs.exists_isReduced w).choose.map fun i : Fin n ↦ if (i : ℕ) + 1 = n then b else a).sum

end CoxeterSystem

namespace MvPolynomial

/-- Williamson's `κ`: for `(w_1, a_1, b_1), …, (w_m, a_m, b_m)` (`w_i ∈ S_n` given by expressions
in the `s_k = (k, k+1)`, `n = m' + 1`),
`κ = ∂_{w_m}(x_1^{a_m} x_n^{b_m} ∂_{w_{m-1}}(⋯ ∂_{w_1}(x_1^{a_1} x_n^{b_1}) ⋯))`, an integer
when `Σ ℓ(w_i) = Σ a_i + Σ b_i`; in general the constant coefficient of that polynomial.
See more: Williamson, *Schubert calculus and torsion explosion*, §1.1, unnumbered displayed
formula, p. 3.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators. -/
def dividedDifferenceKappa {m : ℕ} (data : List (List (Fin m) × ℕ × ℕ)) : ℤ :=
  coeff 0 <| data.foldl
    (fun P d ↦ d.1.foldr
      (fun k g ↦ dividedDifference k.castSucc k.succ (Fin.castSucc_lt_succ (i := k)).ne g)
      (X 0 ^ d.2.1 * X (Fin.last m) ^ d.2.2 * P))
    (1 : MvPolynomial (Fin (m + 1)) ℤ)

end MvPolynomial
