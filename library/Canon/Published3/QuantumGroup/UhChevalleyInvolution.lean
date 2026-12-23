/-
The Chevalley involution of the h-adic quantized enveloping algebra.
-/
import Canon.Lemmas.QuantumGroup.UhMirror

/-!
# The Chevalley involution of `U_h(𝔤)`

## Main definition

* `Published3.DrinfeldJimbo.chevalleyInvolution`: the automorphism of `U_h(𝔤)` that exchanges `E_i`
  and `F_i` and changes the sign of `H_i`.
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The **Chevalley involution** `ω` of the quantized enveloping algebra `U_h(𝔤)` of a Cartan datum:
the automorphism of algebras over the power series ring `k⟦h⟧` with `ω (E_i) = F_i`, `ω (F_i) = E_i`
and `ω (H_i) = -H_i`.  Hence it inverts `K_i = e^{d_i t h H_i}`.

See more: habiro-le-unified-simple-lie p.38
Convention: over any `ℚ`-algebra `k`, for any Cartan datum and at `q = e^{t h}` for any power series `t`; the source has `t = 1/2` and the generators `H_α = d_i H_i`. -/
def chevalleyInvolution : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t :=
  AlgEquiv.ofAlgHom (UhB.omegaHom k C t) (UhB.omegaHom k C t)
    (UhB.omegaHom_comp_omegaHom k C t) (UhB.omegaHom_comp_omegaHom k C t)

end Published3.DrinfeldJimbo

end
