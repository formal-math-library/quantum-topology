/-
Cartan elements of the h-adic quantum group attached to combinations of simple roots.
-/
import Mathlib.Data.Finset.NoncommProd
import Canon.QuantumGroup.UhLift
import Canon.Lemmas.QuantumGroup.UhRelations

/-!
# Cartan elements of `U_h(𝔤)` attached to combinations of simple roots

The Cartan generators `H i` of `QuantumGroup.UhB k C t` are normalised as coroots.  The elements
attached to the simple roots are `H_(α_i) = d_i • H i`, with `[H_(α_i), E_j] = (α_i, α_j) E_j`.
This file defines the elements attached to a linear combination `γ = ∑ i, γ i • α_i` of simple
roots, with coefficients in a ring `R` over which `k` is an algebra: the integers for the root
lattice, the real numbers inside the complex numbers for the real span of the roots.

## Main definitions

* `QuantumGroup.UhB.simpleRootH k C t i`: the element `H_(α_i) = d_i • H i`.
* `QuantumGroup.UhB.rootH k C t γ`: the element `H_γ = ∑ i, γ i • H_(α_i)`.
* `QuantumGroup.UhB.rootK k C t γ`: the unit `K_γ = e^{t h H_γ}`.
* `QuantumGroup.UhB.cartanMonomial k C t n`: the monomial `H^n = ∏ j, H_(α_j) ^ n j`.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : PowerSeries k)

/-- The Cartan element `H_(α_i) = d_i • H i` of `U_h(𝔤)` attached to the simple root `α_i`; it
satisfies `[H_(α_i), E_j] = (α_i, α_j) E_j`. -/
noncomputable def simpleRootH (i : I) : UhB k C t :=
  C.d i • H k C t i

/-- The Cartan elements of the simple roots commute with each other. -/
theorem simpleRootH_commute (i j : I) :
    Commute (simpleRootH k C t i) (simpleRootH k C t j) :=
  Commute.smul_left (Commute.smul_right (H_mul_H k C t i j) _) _

section Combination

variable {R : Type*} [CommSemiring R] [Algebra R k]

/-- The combination `∑ i, (γ i * d_i) • H_i` of the symbols `H_i` in the free algebra on the
symbols `E_i`, `F_i`, `H_i`, for a family `γ` of coefficients with finite support: the Cartan
element `H_γ = ∑ i, γ i • H_(α_i)` of `γ = ∑ i, γ i • α_i`, with `H_(α_i) = d_i • H_i`, before
the passage to `U_h(𝔤)`. -/
noncomputable def preRootH (C : CartanDatum I) (γ : I →₀ R) : FreeAlgebra k (I ⊕ I ⊕ I) :=
  γ.sum fun i c => (algebraMap R k c * (C.d i : k)) • FreeAlgebra.ι k (Sum3.in₂ i)

/-- The Cartan element `H_γ = ∑ i, γ i • H_(α_i)` of `U_h(𝔤)` attached to a combination
`γ = ∑ i, γ i • α_i` of simple roots, where `H_(α_i) = d_i • H i` is the Cartan element of the
simple root `α_i`: the class of the constant series `preRootH γ`. -/
noncomputable def rootH (γ : I →₀ R) : UhB k C t :=
  mk k C t (PowerSeries.C (preRootH k C γ))

/-- The invertible element `K_γ = e^{t h H_γ}` of `U_h(𝔤)` attached to a combination
`γ = ∑ i, γ i • α_i` of simple roots with coefficients in a ring `R` over which `k` is an
algebra, where `H_γ = ∑ i, γ i • H_(α_i)` and `H_(α_i) = d_i • H i`: the class of the
exponential series in `X T t` with `H_γ` substituted for `T` in every coefficient, which is
the sum of the exponential series of `t h H_γ`; its inverse is `e^{-t h H_γ}`.  For a simple
root it is the generator `K i`, and `γ ↦ K_γ` turns sums into products.

See more: habiro-le-unified-simple-lie p.37
Convention: the generators `H i` of `UhB` are normalised as coroots, so the source's Cartan element of the simple root `α_i` is `d_i • H i`; the source's `exp(h H_γ / 2)` with real coefficients is the case `k = ℂ`, `R = ℝ`, `t = 1/2`, and the elements of the root lattice are the case `R = ℤ`. -/
noncomputable def rootK (γ : I →₀ R) : (UhB k C t)ˣ where
  val := mk k C t (PowerSeries.map (Polynomial.aeval (preRootH k C γ)).toRingHom
    ((exp (Polynomial k)).subst (cartanArg k t)))
  inv := mk k C t (PowerSeries.map (Polynomial.aeval (preRootH k C γ)).toRingHom
    ((exp (Polynomial k)).subst (-cartanArg k t)))
  val_inv := by
    rw [← map_mul, ← map_mul, exp_subst_mul_neg (constantCoeff_cartanArg k _), map_one, map_one]
  inv_val := by
    rw [← map_mul, ← map_mul, mul_comm, exp_subst_mul_neg (constantCoeff_cartanArg k _),
      map_one, map_one]

end Combination

/-- The monomial `H^n = ∏ j, H_(α_j) ^ n j` in the Cartan elements `H_(α_j) = d_j • H j` of the
simple roots, for a family `n` of exponents with finite support; the factors commute, so the
order of the product does not matter.

See more: habiro-le-unified-simple-lie p.42
Convention: the generators `H j` of `UhB` are normalised as coroots, so the source's Cartan element of the simple root `α_j` is `d_j • H j`. -/
noncomputable def cartanMonomial (n : I →₀ ℕ) : UhB k C t :=
  n.support.noncommProd (fun j => simpleRootH k C t j ^ n j) fun i _ j _ _ =>
    (simpleRootH_commute k C t i j).pow_pow _ _

end UhB

end QuantumGroup
