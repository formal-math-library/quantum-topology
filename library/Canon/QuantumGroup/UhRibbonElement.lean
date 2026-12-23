/-
The ribbon element of the h-adic quantum group of `𝔰𝔩₂` at `v = e^{h/2}`.
-/
import Canon.QuantumGroup.UhUniversalRMatrix
import Canon.QuantumGroup.UhHopf
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.SmallRank

/-!
# The ribbon element of `U_h(𝔰𝔩₂)`

Habiro's `U_h` is the `h`-adic quantum group of `𝔰𝔩₂` with `v = e^{h/2}` and `K = v^H`.  In this
library it is the algebra `QuantumGroup.UhB k (CartanDatum.typeA 1) (UhB.halfParameter k)`, with
the antipode `QuantumGroup.UhB.antipode` and the universal R-matrix `R = D Θ⁻¹`, the element
`QuantumGroup.UhB.rMatrixOp` at the parameter `1/2` along the one-letter word.  This file names
its ribbon element, the contraction `∑ S(α) K⁻¹ β` of the universal R-matrix `R = ∑ α ⊗ β`.

## Main definitions

* `QuantumGroup.UhB.slTwoRibbonElement k`: the ribbon element `r = ∑ S(α) K⁻¹ β` of
  `U_h(𝔰𝔩₂)`.
-/

namespace QuantumGroup

open PowerSeries

namespace UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The ribbon element `r = ∑ S(α) K⁻¹ β` of `U_h`, the `h`-adic quantum group of `𝔰𝔩₂` at
`v = e^{h/2}`: an element of the algebra `UhB k (CartanDatum.typeA 1) (halfParameter k)`.  In the
formula

* `S` is the antipode of the algebra;
* `K = v^H` is its group-like generator, the unit `K 0`;
* `R = ∑ α ⊗ β` is its universal R-matrix `D Θ⁻¹` along the one-letter word, an element of the
  completed tensor square.

The sum is the value at `R` of the extension to the completed tensor square of the linear map
`a ⊗ b ↦ S(a) K⁻¹ b`.

See more: habiro-unified-wrt p.11
See more: habiro-unified-wrt p.12
See more: habiro-unified-wrt p.11
Convention: `k` is any commutative `ℚ`-algebra, the source's `U_h` being the case `k = ℚ`; `U_h` is `UhB` at the Cartan datum of `𝔰𝔩₂` and the parameter `1/2`, where `q = v = e^{h/2}` and `K = e^{h H / 2}`; the list of the one letter `0` is the reduced word of the longest element. -/
noncomputable def slTwoRibbonElement : UhB k (CartanDatum.typeA 1) (halfParameter k) :=
  Hadic.completionLinearLift k
    (TensorProduct.lift
      ((LinearMap.mul k⟦X⟧ (UhB k (CartanDatum.typeA 1) (halfParameter k))).compl₁₂
        (LinearMap.mulRight k⟦X⟧
            (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
              (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
              UhB k (CartanDatum.typeA 1) (halfParameter k)) ∘ₗ
          antipode k (CartanDatum.typeA 1) (halfParameter k))
        LinearMap.id))
    (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])

end UhB

end QuantumGroup
