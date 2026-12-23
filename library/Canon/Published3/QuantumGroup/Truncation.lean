/-
The truncations of the h-adic quantum group.
-/
import Canon.Lemmas.Hadic.Truncation.Hopf
import Canon.QuantumGroup.UhHopf

/-!
# The quantum group `U_h(𝔤)` modulo a power of `h`

The quantized enveloping algebra `U_h(𝔤)`, `QuantumGroup.UhB k C t`, is complete for the `h`-adic
topology: it is the inverse limit of its quotients by the ideals `h^N U_h(𝔤)`.

## Main definitions

* `Published3.DrinfeldJimbo.Truncation k C t N`: the quotient algebra `U_h(𝔤) / h^N U_h(𝔤)`.
* `Published3.DrinfeldJimbo.truncate k C t N`: the quotient map.
* `Published3.DrinfeldJimbo.truncationCounit k C t N`: the counit of the quotient.
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧) (N : ℕ)

/-- The **truncation** `U_h(𝔤) / h^N U_h(𝔤)` of the quantized enveloping algebra of a Cartan datum
`C`: its quotient by the two-sided ideal of the multiples of `h^N`, an algebra over the ring
`k⟦X⟧ / (X^N)` of power series in `h = X` up to order `N`.

See more: habiro-le-unified-simple-lie p.12
See more: habiro-le-unified-simple-lie p.37
Convention: the parameter, `v = e^{h/2}` in the source, is `e^{t h}` for any power series `t`. -/
abbrev Truncation : Type _ :=
  Hadic.Truncation k (UhB k C t) N

/-- The **reduction modulo `h^N`**: the quotient map from the quantized enveloping algebra `U_h(𝔤)`
onto its truncation `U_h(𝔤) / h^N U_h(𝔤)`.

See more: habiro-le-unified-simple-lie p.12 -/
def truncate : UhB k C t →ₐ[k⟦X⟧] Truncation k C t N :=
  Hadic.Truncation.mk k _ _

/-- The **counit of the truncation** `U_h(𝔤) / h^N U_h(𝔤)`: the algebra map to the truncated power
series `k⟦X⟧ / (X^N)` that the counit of `U_h(𝔤)` induces on the quotients.  It sends the classes of
the generators `E_i`, `F_i` and `H_i` to `0`.

See more: habiro-le-unified-simple-lie p.37 -/
def truncationCounit :
    Truncation k C t N →ₐ[Hadic.TruncatedSeries k N] Hadic.TruncatedSeries k N :=
  Hadic.Truncation.counit k N (UhB.counit k C t)

end Published3.DrinfeldJimbo

end
