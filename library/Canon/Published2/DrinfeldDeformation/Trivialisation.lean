/-
Isomorphisms of the quantum group with the formal series over the enveloping algebra.
-/
import Mathlib.Algebra.Lie.UniversalEnveloping
import Canon.Hadic.FormalSeries
import Canon.QuantumGroup.Uh

/-!
# Trivialisations of the quantum group as an algebra

The quantum group `U_h(𝔤)` of a semisimple Lie algebra `𝔤` is a deformation of the enveloping
algebra `U(𝔤)`.  As an algebra it is a trivial one: there is an isomorphism over the power series
in `h` from `U_h(𝔤)` to the algebra `U(𝔤)[[h]]` of formal series.

* `Published2.DrinfeldDeformation.IsTrivialisation ψ e f x`: the isomorphism `ψ` is the identity
  modulo `h`.
* `Published2.DrinfeldDeformation.FixesCartan ψ x`: the isomorphism `ψ` leaves the Cartan
  generators where they are, to all orders in `h`.
-/

open PowerSeries QuantumGroup

namespace Published2.DrinfeldDeformation

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {C : CartanDatum I} {t : k⟦X⟧}
  {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The isomorphism `ψ` from the quantum group `U_h(𝔤)` to the algebra `U(𝔤)[[h]]` of formal series
over the enveloping algebra, an isomorphism of algebras over the power series in `h`, is a
**trivialisation** of `U_h(𝔤)` as a deformation of `U(𝔤)`: it is the identity modulo `h`.  This
means that the images of the generators `E i`, `F i` and `H i` have the constant terms `e i`,
`f i` and `x i`, the Chevalley generators of `𝔤`.

See more: egno-tensor-categories p.286
Convention: the parameter is `q = exp (t h)`, so that the source's `exp (h / 2)` is `t = 1/2`; `𝔤` is any Lie algebra with elements `e i`, `f i`, `x i`, simple in the source, and the ring of scalars any algebra over the rational numbers. -/
def IsTrivialisation (ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (e f x : I → g) : Prop :=
  ∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.E k C t i))) =
      UniversalEnvelopingAlgebra.ι k (e i) ∧
    constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.F k C t i))) =
      UniversalEnvelopingAlgebra.ι k (f i) ∧
    constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.H k C t i))) =
      UniversalEnvelopingAlgebra.ι k (x i)

/-- The isomorphism `ψ` from the quantum group `U_h(𝔤)` to the algebra `U(𝔤)[[h]]` of formal series
over the enveloping algebra **fixes the Cartan generators**: the image of the generator `H i` is
the element `x i` of `𝔤`, as a constant series.

See more: standard textbooks
Convention: nothing is asked of the images of the other generators `E i` and `F i`. -/
def FixesCartan (ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (x : I → g) : Prop :=
  ∀ i, Hadic.FormalSeries.toPowerSeries (ψ (UhB.H k C t i)) =
    PowerSeries.C (UniversalEnvelopingAlgebra.ι k (x i))

end Published2.DrinfeldDeformation
