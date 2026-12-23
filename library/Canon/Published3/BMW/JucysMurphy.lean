/-
The Jucys–Murphy elements of the Birman–Wenzl–Murakami algebras.
-/
import Canon.BMW.MinusForm

/-!
# The Jucys–Murphy elements of the Birman–Wenzl–Murakami algebras

The braid in which a strand runs once around all strands before it differs from the trivial braid by
a multiple of the skein parameter.  The quotient is an element of the Birman–Wenzl–Murakami algebra
also when this parameter is not invertible, and these elements commute.

## Main definition

* `Published3.BWMAlgebra.jucysMurphy lam δ z k`: the Jucys–Murphy element of the strand `k`.
-/

namespace Published3.BWMAlgebra

open _root_.BWMAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

/-- The **Jucys–Murphy element** `x k` of the strand `k` in the Birman–Wenzl–Murakami algebra, in
its additive form: `x 0 = 0` and `x (k + 1) = g k * x k * g k + g k * (1 - e k)`.  The braid in
which the strand `k` runs once around all strands before it is `1 - z * x k`, the Jucys–Murphy
element in its multiplicative form.

See more: standard notion (Jucys–Murphy elements of the Birman–Murakami–Wenzl algebras; Leduc and Ram, Adv. Math. 125 (1997), for the multiplicative form)
Convention: strands and generators are numbered from 0; for `z = q⁻¹ - q`, `λ = r`, the relation of the two forms is `1 + (q - q⁻¹) * x k`; every `z` is allowed. -/
def jucysMurphy : {n : ℕ} → Fin n → BWMAlgebra R lam δ z n
  | n + 1, k => k.induction 0 fun (i : Fin (n + 1 - 1)) x =>
    g lam δ z i * x * g lam δ z i + g lam δ z i * (1 - e lam δ z i)

end Published3.BWMAlgebra
