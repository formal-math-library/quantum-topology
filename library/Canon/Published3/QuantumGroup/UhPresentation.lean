/-
The Cartan generators and the parameters of the relations of the h-adic quantum group.
-/
import Canon.QuantumGroup.UhLift

/-!
# The relation between `E_i` and `F_i` in `U_h(𝔤)`

The quantized enveloping algebra `QuantumGroup.UhB k C t` of a Cartan datum `C` has the generators
`E_i`, `F_i`, `H_i`.  The relation `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` uses a
parameter `q_i` for each index and a quotient of two elements that are divisible by `h`.

## Main definitions

* `Published3.DrinfeldJimbo.q`: the parameters `q_i = e^{d_i t h}`.
* `Published3.DrinfeldJimbo.H`: the Cartan generators `H_i`.
* `Published3.DrinfeldJimbo.cartanQuotient`: the quotient `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)`.
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The parameter `q_i = q ^ d_i = e^{d_i t h}` of an index `i` in the relations of the quantized
enveloping algebra `U_h(𝔤)` of a Cartan datum `C` with the symmetrizers `d_i`: a unit of the ring of
power series in `h`, where `q = e^{t h}`.

See more: lyubashenko-invariants-mcg p.4
See more: habiro-le-unified-simple-lie p.36
Convention: `t` is any power series; `t = 1/2` gives `e^{d_i h / 2}`, the `v_α` of Habiro and Lê for `α = α_i`, and `t = 1` gives the `q_i` of Lyubashenko for `q = e^h`. -/
def q (i : I) : k⟦X⟧ˣ :=
  UhB.q k t ^ C.d i

/-- The Cartan generator `H_i` of the quantized enveloping algebra `U_h(𝔤)` of a Cartan datum `C`,
in the normalisation by the coroots: `H_i E_j - E_j H_i = a i j E_j` for the Cartan matrix `a`.

See more: lyubashenko-invariants-mcg p.4
See more: habiro-le-unified-simple-lie p.37
Convention: the `H_i` of Lyubashenko, with `K_i = e^{d_i h H_i}`; the generator of Habiro and Lê for the simple root `α = α_i` is `H_α = d_i H_i`; the algebra is taken at `q = e^{t h}`, with `t = 1` for the first source and `t = 1/2` for the second. -/
def H (i : I) : UhB k C t :=
  UhB.H k C t i

/-- The quotient `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` of the relation between `E_i` and `F_i` in the
quantized enveloping algebra, with an element `b` in the place of the Cartan generator `H_i`: here
`q_i = e^{d_i t h}` and `K_i = e^{d_i t h b}`. The element `b` belongs to a separated and complete
algebra `B` over the ring `k⟦X⟧` of power series in `h = X`. Both differences are multiples of `h`,
and the quotient is the sum of the convergent series `b · sinhc (d_i t h b) / sinhc (d_i t h)`,
where `sinhc u = sinh u / u`.

See more: habiro-le-unified-simple-lie p.37
Convention: `q = e^{t h}` for a power series `t`, with `t = 1/2` in the source, whose `H_α` is `d_i b`; for `t = 0`, where both differences vanish, the value is `b`. -/
def cartanQuotient {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (i : I) (b : B) : B :=
  UhB.cartanEval k b (UhB.cartanSeries k (C.d i • t))

end Published3.DrinfeldJimbo

end
