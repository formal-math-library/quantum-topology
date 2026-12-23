import Canon.Published.Quantization.EnvelopingTwist

/-!
# R-matrices and twists of an enveloping algebra

The algebra `H = U(g)[[ℏ]]` of formal series over the enveloping algebra of a Lie algebra `g` is a
Hopf algebra with the cocommutative coproduct `Δ` of `U(g)`, its tensor powers being the
`U(g)^{⊗ n}[[ℏ]]`. A twist `J` changes the coproduct to `Δ^J = J⁻¹ Δ J`, which is
`Published.Quantization.twistedComul`.

## Main definition

* `Published2.EnvelopingTwist.IsQuasitriangularTwist k g J R`: `(H, Δ^J, R)` is a quasitriangular
  QUE-algebra.
-/

noncomputable section

namespace Published2.EnvelopingTwist

open scoped TensorProduct
open PowerSeries Published.Quantization UniversalEnvelopingAlgebra

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]

/-- The element `J` is a twist, and the algebra `U(g)[[ℏ]]` is a **quasitriangular QUE-algebra**, a
quantized universal enveloping algebra that is a quasitriangular Hopf algebra, with the coproduct
`Δ^J = J⁻¹ Δ J` twisted by `J`, the counit `ε` of `U(g)` and the R-matrix `R`.

See more: standard textbooks
See more: egno-tensor-categories p.215
See more: egno-tensor-categories p.128
Convention: `J` and `R` are `1` modulo `ℏ`, so that `U(g)` is the classical limit; the antipode is no part of the structure, as it exists for every such `J`. -/
structure IsQuasitriangularTwist
    (J R : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : Prop where
  /-- `J` is `1` modulo `ℏ`. -/
  coeff_zero : coeff 0 J.val = 1
  /-- `R` is `1` modulo `ℏ`. -/
  coeff_zero_rMatrix : coeff 0 R.val = 1
  /-- `(ε ⊗ id)(J) = 1 = (id ⊗ ε)(J)`: the normalisation of a twist. It makes `ε` a counit
  of `Δ^J`. -/
  counit (i : Fin 2) : map (counitAt k g i).toRingHom J.val = 1
  /-- `(Δ^J ⊗ id) Δ^J = (id ⊗ Δ^J) Δ^J`. -/
  coassoc (a : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    map (legs k g Fin.castSuccEmb).toRingHom J⁻¹.val *
        map (comulAt k g 0).toRingHom (twistedComul k g J a) *
        map (legs k g Fin.castSuccEmb).toRingHom J.val =
      map (legs k g (Fin.succEmb 2)).toRingHom J⁻¹.val *
        map (comulAt k g 1).toRingHom (twistedComul k g J a) *
        map (legs k g (Fin.succEmb 2)).toRingHom J.val
  /-- `R Δ^J(a) = Δ^J(a)₂₁ R`. -/
  comul_op (a : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    R.val * twistedComul k g J a =
      map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom (twistedComul k g J a) * R.val
  /-- `(Δ^J ⊗ id)(R) = R₁₃ R₂₃`. -/
  comul_fst :
    map (legs k g Fin.castSuccEmb).toRingHom J⁻¹.val * map (comulAt k g 0).toRingHom R.val *
        map (legs k g Fin.castSuccEmb).toRingHom J.val =
      map (legs k g (Fin.succAboveEmb 1)).toRingHom R.val *
        map (legs k g (Fin.succEmb 2)).toRingHom R.val
  /-- `(id ⊗ Δ^J)(R) = R₁₃ R₁₂`. -/
  comul_snd :
    map (legs k g (Fin.succEmb 2)).toRingHom J⁻¹.val * map (comulAt k g 1).toRingHom R.val *
        map (legs k g (Fin.succEmb 2)).toRingHom J.val =
      map (legs k g (Fin.succAboveEmb 1)).toRingHom R.val *
        map (legs k g Fin.castSuccEmb).toRingHom R.val

end Published2.EnvelopingTwist

end
