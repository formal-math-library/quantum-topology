import Canon.Hecke.Tower
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Lemmas.Homfly.SkeinAlgebra
import Canon.Lemmas.Links3.YangBaxter.AdjacentOperator
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Artin

/-!
# Hecke algebras and skein algebras acting on tensor powers

A solution `R` of the Yang–Baxter equation on `V ⊗ V` with a quadratic relation makes the Hecke
algebra of type `A`, or the HOMFLY skein algebra of braids, act on the tensor power `V^{⊗n}`: the
generator with index `i` acts by `R` on the factors `i` and `i + 1`.

## Main definitions

* `Published3.YangBaxter.heckeRepresentation`: the representation of the Hecke algebra.
* `Published3.YangBaxter.skeinRepresentation`: the representation of the skein algebra.
-/

open scoped TensorProduct

namespace Published3.YangBaxter

/-- The representation of the Hecke algebra `H_n` on the tensor power `V^{⊗n}` given by an operator
`R` on `V ⊗ V` that satisfies the Yang–Baxter equation
`(R ⊗ id) (id ⊗ R) (R ⊗ id) = (id ⊗ R) (R ⊗ id) (id ⊗ R)` and the quadratic relation
`R² = a R + b`: the algebra homomorphism that sends the generator `T i` to
`R_{i, i+1} = id^{⊗i} ⊗ R ⊗ id^{⊗(n-i-2)}`. For `V = k^N` and Jimbo's R-matrix of the vector
representation of `U_q(gl_N)`, where `a = q - q⁻¹` and `b = 1`, it is the action of quantum
Schur–Weyl duality.

See more: crampe-d-andecy-fused-braids-centralisers p.27
Convention: generators and tensor factors are numbered from 0; `R` is any solution with a quadratic relation over a commutative ring, the source's being Jimbo's (`QuantumGroup.jimboRMatrix` up to the order of the basis); in a product of operators the right one acts first. -/
noncomputable def heckeRepresentation {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (R : Module.End k (V ⊗[k] V))
    (hR : (TensorProduct.assoc k V V V).conj (R.rTensor V) * R.lTensor V *
        (TensorProduct.assoc k V V V).conj (R.rTensor V) =
      R.lTensor V * (TensorProduct.assoc k V V V).conj (R.rTensor V) * R.lTensor V)
    {a b : k} (hq : R * R = a • R + b • 1) (n : ℕ) :
    HeckeAlgebraB k a b n →ₐ[k] Module.End k (⨂[k]^n V) :=
  HeckeAlgebraB.lift a b (fun i => TensorPower.adjacentOperator k V n i R)
    (fun i => by
      rw [← adjacentHom_apply, ← map_mul, hq, map_add, map_smul, map_smul, map_one,
        Algebra.algebraMap_eq_smul_one])
    (fun i j h => TensorPower.adjacentOperator_braid i j h R hR)
    (fun i j h => TensorPower.adjacentOperator_comm i j h R R)

/-- The representation of the HOMFLY skein algebra of braids on `n` strands on the tensor power
`V^{⊗n}` given by an R-matrix `R`, an automorphism of `V ⊗ V` that satisfies the Yang–Baxter
equation and the skein relation `t R - t⁻¹ R⁻¹ = x`: the algebra homomorphism that sends the class
of a braid `β` to its operator `Φ(β)` in the braid group representation `Φ` of `R`, in which `σ_i`
acts by `R` on the factors `i` and `i + 1`.

See more: aiston-morton-idempotents-hecke p.25
See more: standard textbooks
Convention: the skein of `(n, n)`-tangles is given by braids, with `t = x⁻¹` and `x = z`; `R` is any R-matrix with the skein relation, the source's being that of the fundamental representation of quantum `SU(N)`; tensor factors are numbered from 0; in a product the right operator acts first. -/
noncomputable def skeinRepresentation {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (R : V ⊗[K] V ≃ₗ[K] V ⊗[K] V)
    (hR : (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) * R.toLinearMap.lTensor V *
        (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) =
      R.toLinearMap.lTensor V * (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) *
        R.toLinearMap.lTensor V)
    {t x : K} (ht : t • R.toLinearMap - t⁻¹ • R.symm.toLinearMap = x • LinearMap.id) (n : ℕ) :
    Homfly.SkeinAlgebra K t x n →ₐ[K] Module.End K (⨂[K]^n V) :=
  Homfly.SkeinAlgebra.lift t x
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      ((QuantumGroup.braidGroupRepresentation R n (TuraevBraid.yangBaxterArtin R hR n)).comp
        (BraidGroup.ofArtin n)))
    (fun i => by
      have h := braidGroupRepresentation_sigma R n (TuraevBraid.yangBaxterArtin R hR n) i
      simp only [MonoidHom.comp_apply, map_inv (BraidGroup.ofArtin n), BraidGroup.ofArtin_σ]
      refine (congrArg₂ (fun X Y => t • X - t⁻¹ • Y) h.1 h.2).trans ?_
      rw [← adjacentHom_apply, ← adjacentHom_apply, ← map_smul, ← map_smul, ← map_sub, ht, map_smul]
      exact congrArg _ (map_one _))

end Published3.YangBaxter
