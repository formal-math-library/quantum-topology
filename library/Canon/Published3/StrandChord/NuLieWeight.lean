/-
The weight of the element `ν` of Le and Murakami in the universal enveloping algebra.
-/
import Canon.Lemmas.StrandChord.Zigzag
import Canon.Published3.StrandChord.LieWeightSeries

/-!
# The weight of `ν` in the universal enveloping algebra

Glue the three strands of an associator end to end, the middle one turned upside down. This gives a
formal sum of chord diagrams on one strand, and `ν` is its inverse. It corrects the universal
Vassiliev–Kontsevich invariant at every maximum of a link diagram.

## Main definitions

* `Published3.nuLieWeight B hB b hb Φ`: the weight of `ν` for a Lie algebra.
-/

noncomputable section

namespace Published3

open StrandChord

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis κ K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)

/-- The **weight of `ν`** for a Lie algebra `L` with an invariant form: the power series over the
universal enveloping algebra `U(L)` that is the value of `ν` under the weight system of `L` on one
strand. Here `ν` is the inverse of the zigzag of the associator `Φ`, the formal sum of chord
diagrams that arises from `Φ` when its three strands are glued to one strand: the last one at the
bottom, then the middle one turned upside down, then the first one.

See more: standard notion (the weight in `U(L)⟦h⟧` of the element `ν`; T. Q. T. Le and J. Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, Theorems 2 and 10)
Convention: `Φ` is any formal sum, and the value is 0 if its zigzag is not invertible, which cannot happen for an associator; the form is any invariant form with an orthonormal basis, over any commutative ring. -/
def nuLieWeight (Φ : CompletedChordAlgebra K (Fin 3)) :
    PowerSeries (UniversalEnvelopingAlgebra K L) :=
  PowerSeries.mk fun d => PiTensorProduct.subsingletonEquiv (0 : Fin 1)
    (PowerSeries.coeff d (strandLieWeightSeries B hB b hb (Fin 1) (Ring.inverse (zigzag K Φ))))

end Published3

end
