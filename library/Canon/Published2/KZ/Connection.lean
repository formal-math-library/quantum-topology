/-
The operators and the connection form of the Knizhnik–Zamolodchikov equations.
-/
import Canon.KZ.Monodromy
import Canon.Topology.Knot.Kontsevich.KZOneForm

/-!
# The Knizhnik–Zamolodchikov connection on a tensor power

Let `𝔤` be a complex Lie algebra with a symmetric tensor `t` in `𝔤 ⊗ 𝔤`, and let `V` be a
`𝔤`-module. For two different factors `a` and `b` of the tensor power `V^{⊗n}` the tensor acts as
an operator `t_ab`. The forms `d log (z_a - z_b)` on the space of `n` distinct complex points with
these operators as coefficients give the connection form of the Knizhnik–Zamolodchikov equations.

## Main definitions

* `Published2.KZ.pairOperator`: the operator `t_ab` on `V^{⊗n}`.
* `Published2.KZ.connectionForm`: the form `(ħ/2πi) ∑_{a<b} t_ab d log (z_a - z_b)`.
-/

namespace Published2.KZ

open scoped TensorProduct

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- The operator `t_ab` on the tensor power `V^{⊗n}` of a module `V` over a complex Lie algebra
`𝔤`, for a tensor `t` in `𝔤 ⊗ 𝔤` and two different factors `a` and `b`: for `t = ∑ x_k ⊗ y_k` it
is the sum of the operators that let `x_k` act on the factor `a`, `y_k` on the factor `b` and the
identity on the other factors.

See more: egno-tensor-categories p.286
See more: egno-tensor-categories p.286
See more: egno-tensor-categories p.285 -/
noncomputable def pairOperator (t : 𝔤 ⊗[ℂ] 𝔤) (a b : Fin n) (_hab : a ≠ b) :
    Module.End ℂ (⨂[ℂ]^n V) :=
  _root_.KZ.leg V t a b

/-- The connection form of the Knizhnik–Zamolodchikov equations with values in the operators on
the tensor power `V^{⊗n}`, at the point `z` of the space of `n` pairwise distinct complex numbers:
`(ħ/2πi) ∑_{a<b} t_ab (dz_a - dz_b) / (z_a - z_b)`. The equations say that the differential of a
function with values in `V^{⊗n}` is this form applied to the function.

See more: egno-tensor-categories p.286
See more: bar-natan-vassiliev-invariants p.22
Convention: each pair of factors is counted once, in increasing order; for the symmetric tensors of the source the order does not matter. Here `ħ` is any complex number, and `ħ = 2πi` gives the form without a factor. -/
noncomputable def connectionForm (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤)
    (z : KnizhnikZamolodchikov.configurationSpace n) :
    (Fin n → ℂ) →ₗ[ℂ] Module.End ℂ (⨂[ℂ]^n V) :=
  (ħ / (2 * Real.pi * Complex.I)) • ∑ p : {p : Fin n × Fin n // p.1 < p.2},
    (KnizhnikZamolodchikov.oneForm p.1.1 p.1.2 p.2.ne z).toLinearMap.smulRight
      (pairOperator V t p.1.1 p.1.2 p.2.ne)

end Published2.KZ
