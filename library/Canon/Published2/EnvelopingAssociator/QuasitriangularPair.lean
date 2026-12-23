import Mathlib.RingTheory.PowerSeries.Basic
import Canon.Lie.EnvelopingTensorPower

/-!
# Quasitriangular quasi-Hopf structures on `U(g)[[ℏ]]` with the usual coproduct

Let `g` be a Lie algebra over a commutative ring `k`.  The algebra `U(g)[[ℏ]]` keeps the coproduct
`Δ` and the counit `ε` of `U(g)`, but its modules get a new associativity constraint, the action
of a series `Φ` in `U(g)^{⊗ 3}[[ℏ]]`, and a new braiding, the action of a series `R` in
`U(g)^{⊗ 2}[[ℏ]]` followed by the exchange of the two factors.  This file states the axioms of the
pair `(R, Φ)`.

## Main definitions

* `Published2.EnvelopingAssociator.IsQuasitriangularPair k g R Φ`: the series `R` and `Φ` are the
  R-matrix and the associator of such a structure.
-/

namespace Published2.EnvelopingAssociator

open scoped TensorProduct

open UniversalEnvelopingAlgebra

universe u v

/-- The series `R` in `U(g)^{⊗ 2}[[ℏ]]` and the invertible series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` are the
R-matrix and the associator of a quasitriangular quasi-Hopf algebra that deforms `U(g)` and has
the usual coproduct `Δ` and counit `ε` of `U(g)`:

* `R` and `Φ` are `1` modulo `ℏ`, and their coefficients are invariant under the diagonal adjoint
  action of `g`, which says that `R Δ(a) = Δᵒᵖ(a) R` and
  `(id ⊗ Δ)(Δ(a)) Φ = Φ (Δ ⊗ id)(Δ(a))` for `a` in `U(g)`;
* `(id ⊗ ε ⊗ id)(Φ) = 1`;
* the pentagon relation
  `Φ₂₃₄ · (id ⊗ Δ ⊗ id)(Φ) · Φ₁₂₃ = (id ⊗ id ⊗ Δ)(Φ) · (Δ ⊗ id ⊗ id)(Φ)`;
* the two hexagon relations `(Δ ⊗ id)(R) = Φ³¹² · R₁₃ · (Φ¹³²)⁻¹ · R₂₃ · Φ` and
  `(id ⊗ Δ)(R) = (Φ²³¹)⁻¹ · R₁₃ · Φ²¹³ · R₁₂ · Φ⁻¹`.

All homomorphisms act on the coefficients of the series.  For given `R`, these are the equations
of an associator `Φ` with R-matrix `R`.

See more: egno-tensor-categories p.285; entries p.9073
Convention: in `Φ^{ijk}` the factors of `Φ` go to the places `i`, `j`, `k` in this order; the sources take `R = exp(ℏ t / 2)` for a symmetric invariant tensor `t` over a field of characteristic zero, here `R` is any series and `k` any commutative ring; the antipode is not part of the definition. -/
structure IsQuasitriangularPair (k : Type u) [CommRing k] (g : Type v) [LieRing g]
    [LieAlgebra k g] (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    (Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) : Prop where
  /-- The constant term of `R` is `1`. -/
  coeff_zero_rMatrix : PowerSeries.coeff 0 R = 1
  /-- The coefficients of `R` are invariant. -/
  invariant_rMatrix : ∀ n, PowerSeries.coeff n R ∈ invariants k g 2
  /-- The constant term of `Φ` is `1`. -/
  coeff_zero : PowerSeries.coeff 0
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 1
  /-- The coefficients of `Φ` are invariant. -/
  invariant : ∀ n, PowerSeries.coeff n
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 3
  /-- The counit applied in the middle factor sends `Φ` to `1`. -/
  counit : PowerSeries.map (counitAt k g (1 : Fin 3)).toRingHom Φ = 1
  /-- The pentagon relation. -/
  pentagon :
    PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g (1 : Fin 3)).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (comulAt k g (2 : Fin 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g (0 : Fin 3)).toRingHom Φ
  /-- The hexagon relation `(Δ ⊗ id)(R) = Φ³¹² · R₁₃ · (Φ¹³²)⁻¹ · R₂₃ · Φ`. -/
  hexagon_left :
    PowerSeries.map (comulAt k g (0 : Fin 2)).toRingHom R =
      PowerSeries.map (legs k g (finRotate 3).symm.toEmbedding).toRingHom Φ *
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
        PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom R * Φ
  /-- The hexagon relation `(id ⊗ Δ)(R) = (Φ²³¹)⁻¹ · R₁₃ · Φ²¹³ · R₁₂ · Φ⁻¹`. -/
  hexagon_right :
    PowerSeries.map (comulAt k g (1 : Fin 2)).toRingHom R =
      PowerSeries.map (legs k g (finRotate 3).toEmbedding).toRingHom
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
        PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R *
        (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ)

end Published2.EnvelopingAssociator
