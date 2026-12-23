/-
Modules over skew polynomial rings, change of coefficients and leading coefficients.
-/
import Canon.Published3.Algebra.SkewPolynomialRing.Basic

/-!
# Modules and ideals of skew polynomial rings

## Main definitions

* `Published3.SkewPolynomialRing.map`: a homomorphism of the coefficients.
* `Published3.SkewPolynomialRing.moduleOfSemilinear`: the module given by a semilinear endomorphism.
* `Published3.SkewPolynomialRing.leadingIdeal`: the leading coefficients of a left ideal.
-/

universe u v

noncomputable section

namespace Published3

namespace SkewPolynomialRing

variable {R : Type u} [Ring R] {σ : R →+* R}

/-- The ring homomorphism of skew polynomial rings **induced by a homomorphism `f` of the
coefficients** that commutes with the two endomorphisms: it applies `f` to every coefficient.

See more: standard textbooks -/
def map {S : Type v} [Ring S] {τ : S →+* S} (f : R →+* S) (h : ∀ a, f (σ a) = τ (f a)) :
    SkewPolynomialRing σ →+* SkewPolynomialRing τ :=
  lift ((C τ).comp f) (X τ) fun a => (X_mul_C (f a)).trans (by rw [← h]; rfl)

/-- The module over the skew polynomial ring **given by a semilinear endomorphism** `ε` of an
`R`-module `M`, which satisfies `ε(a m) = σ(a) ε(m)`: the constants act as they did, and the variable
acts as `ε`.

See more: brinon-conrad-cmi p.96 -/
abbrev moduleOfSemilinear {M : Type v} [AddCommGroup M] [Module R M] (ε : M →ₛₗ[σ] M) :
    Module (SkewPolynomialRing σ) M :=
  Module.compHom M (lift (T := AddMonoid.End M) (Module.toAddMonoidEnd R M) ε.toAddMonoidHom
    fun a => AddMonoidHom.ext fun m => ε.map_smulₛₗ a m)

/-- The **leading coefficients in degree `k`** of a left ideal `I` of the skew polynomial ring: the
elements `a` of `R` such that some element of `I` has the form `σᵏ(a) xᵏ + ⋯`, with terms of lower
degree at the end.  They form a left ideal of `R`.

See more: standard textbooks
Convention: the coefficient is `σᵏ(a)`, not `a`, so that these ideals grow with `k`; this is the form used to prove the Hilbert basis theorem for an automorphism `σ`. -/
def leadingIdeal (I : Ideal (SkewPolynomialRing σ)) (k : ℕ) : Ideal R where
  carrier := {a | ∃ p ∈ I, coeff p k = (σ ^ k) a ∧ ∀ n, k < n → coeff p n = 0}
  add_mem' := by
    rintro a b ⟨p, hp, ha, hp'⟩ ⟨q, hq, hb, hq'⟩
    refine ⟨p + q, I.add_mem hp hq, ?_, fun n hn => ?_⟩
    · rw [coeff_add, ha, hb, map_add]
    · rw [coeff_add, hp' n hn, hq' n hn, add_zero]
  zero_mem' := ⟨0, I.zero_mem, (map_zero _).symm, fun _ _ => rfl⟩
  smul_mem' := by
    rintro b a ⟨p, hp, ha, hp'⟩
    refine ⟨C σ ((σ ^ k) b) * p, I.mul_mem_left _ hp, ?_, fun n hn => ?_⟩
    · rw [coeff_C_mul, ha, smul_eq_mul, map_mul]
    · rw [coeff_C_mul, hp' n hn, mul_zero]

end SkewPolynomialRing

end Published3
