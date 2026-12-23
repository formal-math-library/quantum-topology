import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf
import Canon.StatementNotions.WebsterWilliamson.Restriction
import Mathlib.Algebra.Homology.LocalCohomology

/-!
# The constant `ℓ`-adic sheaf on a quotient stack

## Main definitions

* `WebsterWilliamson.Adic.constantSheaf S F E`: the constant sheaf with values in the ring of
  integers of an extension `E` of the field of `ℓ`-adic numbers.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.Adic

/-- The number `ℓ ^ m` kills the module `R / ℓ ^ m`. -/
theorem smul_id_ringModIdeals {R : Type} [CommRing R] (ℓ m : ℕ) :
    ℓ ^ m • 𝟙 ((localCohomology.ringModIdeals (localCohomology.idealPowersDiagram
      (Ideal.span {(ℓ : R)}))).obj (op m)) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  change ℓ ^ m • Ideal.Quotient.mk _ x = 0
  rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Nat.cast_pow (α := R) ℓ m ▸
    Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m)

variable {k : Type} [Field k] [Fintype k]

instance {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
    {R : Type} [CommRing R] : (Weil.constantSheaf S F R).Additive where

/-- The constant `ℓ`-adic sheaf with values in the ring `O` of integers of an extension `E` of the
field of `ℓ`-adic numbers: the projective system of the constant sheaves with values in `O / ℓ ^ m`,
on which the Frobenius automorphism acts trivially. -/
def constantSheaf (S : QuotientStack k) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
    {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) :
    ModuleSystem S F E :=
  ⟨Weil.constantSystem S F (1 : Aut (localCohomology.ringModIdeals
    (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : IntegerRing E)})))), fun m ↦
      (Weil.constantSheaf S F _).nsmul_id_obj_eq_zero (smul_id_ringModIdeals ℓ m)⟩

end WebsterWilliamson.Adic
