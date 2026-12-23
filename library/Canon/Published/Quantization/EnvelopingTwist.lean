import Canon.Lie.EnvelopingTensorPower
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Twisting the enveloping algebra

Let `g` be a Lie algebra and `J` an invertible element of `U(g)^{⊗ 2}[[ℏ]]`. Conjugation by `J`
changes the comultiplication `Δ` of `U(g)[[ℏ]]`, and an R-matrix of `Δ`, such as `exp(ℏ t / 2)` for
an invariant tensor `t`, becomes one of the new comultiplication. For a suitable `J` the result is a
quantized enveloping algebra with its universal R-matrix.

## Main definitions

* `Published.Quantization.twistedComul k g J`: the comultiplication `x ↦ J⁻¹ Δ(x) J`.
* `Published.Quantization.twistedRMatrix k g J R`: the element `J₂₁⁻¹ R J`.
-/

open scoped TensorProduct

namespace Published.Quantization

open UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The comultiplication of `U(g)[[ℏ]]` twisted by an invertible element `J` of
`U(g)^{⊗ 2}[[ℏ]]`: the homomorphism of algebras `x ↦ J⁻¹ Δ(x) J`, where `Δ` is the comultiplication
of `U(g)`, applied to the coefficients.

See more: etingof-kazhdan-quantization-lie-bialgebras p.11; egno-tensor-categories p.128
Convention: the inverse of `J` stands on the left, as on the cited pages; a twist written `F Δ(x) F⁻¹` is the one by `J = F⁻¹`. The formula is taken for every invertible `J`. -/
noncomputable def twistedComul
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    PowerSeries (UniversalEnvelopingAlgebra k g) →ₐ[k]
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) where
  toFun x := (J⁻¹ : (PowerSeries _)ˣ) * PowerSeries.map (comul k g).toRingHom x * J
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by rw [map_add, mul_add, add_mul]
  commutes' r := by
    have h : PowerSeries.map (comul k g).toRingHom (algebraMap k _ r) = algebraMap k _ r :=
      (PowerSeries.mapAlgHom (comul k g)).commutes r
    rw [h, ← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]

/-- The **twisted R-matrix** `R^J = J₂₁⁻¹ R J` of the enveloping algebra twisted by an invertible
element `J` of `U(g)^{⊗ 2}[[ℏ]]`, for an R-matrix `R` of `U(g)[[ℏ]]`. Here `J₂₁` is `J` with its two
tensor factors exchanged. For a symmetric invariant tensor `t` in `g ⊗ g` and the series
`R = exp(ℏ t / 2)`, which is `UniversalEnvelopingAlgebra.expHalf`, this is the universal R-matrix of
a quantized enveloping algebra.

See more: egno-tensor-categories p.217
See more: etingof-kazhdan-quantization-lie-bialgebras p.12; etingof-gelaki-exponent-finite-dimensional p.4
Convention: the formula is taken for every invertible `J` and every series `R`; it gives an R-matrix of the twisted comultiplication when `R` is an R-matrix of the comultiplication, as `exp(ℏ t / 2)` is for an invariant tensor `t`. -/
noncomputable def twistedRMatrix
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
  PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
    (J⁻¹ : (PowerSeries _)ˣ) * R * J

end Published.Quantization
