import Canon.RingTheory.FiniteTorsionFree
import Canon.RingTheory.CompleteIntersection.NumericalCriterion
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Tests for finite torsion-free algebras

Over a Dedekind domain, such as the discrete valuation ring of the source, the finite
torsion-free algebras are the algebras that are finite and flat; over a principal ideal domain
they are the algebras that are finite and free; over a field they are the finite-dimensional
algebras. On the complete noetherian local algebras over a Dedekind domain the notion is
`Algebra.IsFiniteFlat`.

Examples: the ring itself, the dual numbers, finite products, the `p`-adic integers over
themselves. Non-examples: the quotient of a domain by a nonzero proper ideal, such as the
residue field of the `p`-adic integers, which is finite with torsion; the power series ring,
which is torsion-free and not finite; the product of a domain and a proper quotient, which is
finite with an injective structure map, and has torsion.
-/

namespace Algebra.FiniteTorsionFreeSanity

open Module

section General

variable {O : Type*} [CommRing O]

/-- Property. Over a Dedekind domain, such as a discrete valuation ring, the finite
torsion-free algebras are the algebras that are finite and flat. -/
theorem isFiniteTorsionFree_iff_finite_flat [IsDedekindDomain O] (A : Type*) [CommRing A]
    [Algebra O A] : IsFiniteTorsionFree O A ↔ Module.Finite O A ∧ Module.Flat O A :=
  ⟨fun h => ⟨h.1, have := h.2; inferInstance⟩, fun h => ⟨h.1, have := h.2; inferInstance⟩⟩

/-- Property. Over a principal ideal domain, such as a discrete valuation ring, the finite
torsion-free algebras are the algebras that are finite and free. -/
theorem isFiniteTorsionFree_iff_finite_free [IsDomain O] [IsPrincipalIdealRing O] (A : Type*)
    [CommRing A] [Algebra O A] : IsFiniteTorsionFree O A ↔ Module.Finite O A ∧ Module.Free O A :=
  ⟨fun h => ⟨h.1, have := h.1; have := h.2; inferInstance⟩,
    fun h => ⟨h.1, have := h.2; inferInstance⟩⟩

/-- Property. Over a field the finite torsion-free algebras are the finite-dimensional ones. -/
theorem isFiniteTorsionFree_iff_finite_of_field {k : Type*} [Field k] (A : Type*) [CommRing A]
    [Algebra k A] : IsFiniteTorsionFree k A ↔ Module.Finite k A :=
  ⟨fun h => h.1, fun h => ⟨h, inferInstance⟩⟩

/-- Link. For a Dedekind domain `O`, on the complete noetherian local `O`-algebras with the
residue field of `O`, the notion is `Algebra.IsFiniteFlat`. -/
theorem isFiniteFlat_iff (O : Type*) [CommRing O] [IsDedekindDomain O] (A : Type*) [CommRing A]
    [Algebra O A] :
    Algebra.IsFiniteFlat O A ↔ Algebra.IsCompleteLocalNoetherian O A ∧ IsFiniteTorsionFree O A :=
  ⟨fun h => ⟨h.toIsCompleteLocalNoetherian, h.finite, have := h.flat; inferInstance⟩,
    fun h => { h.1 with finite := h.2.1, flat := have := h.2.2; inferInstance }⟩

/-- Example. The ring `O` is a finite torsion-free algebra over itself. -/
theorem isFiniteTorsionFree_self : IsFiniteTorsionFree O O :=
  ⟨inferInstance, inferInstance⟩

/-- Property. An algebra isomorphic to a finite torsion-free algebra is finite torsion-free. -/
theorem isFiniteTorsionFree_of_algEquiv {A B : Type*} [CommRing A] [Algebra O A] [CommRing B]
    [Algebra O B] (e : A ≃ₐ[O] B) (h : IsFiniteTorsionFree O A) : IsFiniteTorsionFree O B :=
  ⟨have := h.1; Module.Finite.equiv e.toLinearEquiv,
    have := h.2; e.symm.injective.moduleIsTorsionFree _ fun r m => map_smul e.symm r m⟩

/-- Example. The product of two finite torsion-free algebras is finite torsion-free. -/
theorem isFiniteTorsionFree_prod {A B : Type*} [CommRing A] [Algebra O A] [CommRing B]
    [Algebra O B] (hA : IsFiniteTorsionFree O A) (hB : IsFiniteTorsionFree O B) :
    IsFiniteTorsionFree O (A × B) :=
  ⟨have := hA.1; have := hB.1; inferInstance, have := hA.2; have := hB.2; inferInstance⟩

/-- Example. The dual numbers `O[ε]`, with `ε² = 0`, are a finite torsion-free algebra over
`O`, free of rank two. -/
theorem isFiniteTorsionFree_dualNumber : IsFiniteTorsionFree O (DualNumber O) :=
  ⟨inferInstanceAs (Module.Finite O (O × O)), inferInstanceAs (Module.IsTorsionFree O (O × O))⟩

/-- Example. The quotient of a domain by a nonzero proper ideal is finite and has torsion: it
is not a finite torsion-free algebra. -/
theorem not_isFiniteTorsionFree_quotient [IsDomain O] {I : Ideal O} (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    Module.Finite O (O ⧸ I) ∧ ¬ IsFiniteTorsionFree O (O ⧸ I) := by
  refine ⟨inferInstance, fun h => ?_⟩
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have := h.2
  have h2 : r • (1 : O ⧸ I) = r • (0 : O ⧸ I) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hr
  have h3 : (1 : O ⧸ I) = 0 := (IsRegular.of_ne_zero hr0).isSMulRegular h2
  exact h1 ((Ideal.eq_top_iff_one I).2 (Ideal.Quotient.eq_zero_iff_mem.1 h3))

/-- Example. The product of a domain and its quotient by a nonzero proper ideal is finite, its
structure map is injective, and it has torsion: it is not a finite torsion-free algebra. -/
theorem not_isFiniteTorsionFree_prod_quotient [IsDomain O] {I : Ideal O} (h0 : I ≠ ⊥)
    (h1 : I ≠ ⊤) :
    Module.Finite O (O × O ⧸ I) ∧ Function.Injective (algebraMap O (O × O ⧸ I)) ∧
      ¬ IsFiniteTorsionFree O (O × O ⧸ I) := by
  refine ⟨inferInstance, fun a b h => congrArg Prod.fst h, fun h => ?_⟩
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have := h.2
  have h2 : r • ((0, 1) : O × O ⧸ I) = r • (0 : O × O ⧸ I) := by
    rw [smul_zero, Prod.smul_mk, smul_zero, Algebra.smul_def, mul_one]
    exact Prod.ext rfl (Ideal.Quotient.eq_zero_iff_mem.2 hr)
  have h3 : ((0, 1) : O × O ⧸ I) = 0 := (IsRegular.of_ne_zero hr0).isSMulRegular h2
  exact h1 ((Ideal.eq_top_iff_one I).2 (Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Prod.snd h3)))

/-- Example. The power series ring over a nonzero ring is torsion-free and is not finitely
generated as a module: it is not a finite torsion-free algebra. -/
theorem not_isFiniteTorsionFree_powerSeries [Nontrivial O] :
    Module.IsTorsionFree O (PowerSeries O) ∧ ¬ IsFiniteTorsionFree O (PowerSeries O) := by
  refine ⟨⟨fun r hr f g hfg => ?_⟩, fun h => ?_⟩
  · ext n
    have h1 := congrArg (PowerSeries.coeff n) hfg
    simp only [PowerSeries.coeff_smul] at h1
    exact hr.1 h1
  · have := h.1
    have hli : LinearIndependent O
        (fun n : ℕ => ((Polynomial.X ^ n : Polynomial O) : PowerSeries O)) := by
      have h1 : LinearIndependent O (fun n : ℕ => (Polynomial.X ^ n : Polynomial O)) := by
        have h2 := (Polynomial.basisMonomials O).linearIndependent
        rw [Polynomial.coe_basisMonomials] at h2
        simpa only [Polynomial.monomial_one_right_eq_X_pow] using h2
      exact h1.map' (Polynomial.coeToPowerSeries.algHom O).toLinearMap
        (LinearMap.ker_eq_bot.2 (Polynomial.coe_injective O))
    exact absurd hli.finite (not_finite_iff_infinite.2 inferInstance)

end General

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- Example. The ring of `p`-adic integers, a complete discrete valuation ring, is a complete
noetherian local algebra over itself with the same residue field, and it is finite flat. -/
theorem isFiniteFlat_padicInt : Algebra.IsFiniteFlat ℤ_[p] ℤ_[p] :=
  (isFiniteFlat_iff ℤ_[p] ℤ_[p]).2
    ⟨{ isLocalRing := inferInstance
       isNoetherianRing := inferInstance
       isAdicComplete := inferInstance
       surjective_residue := Ideal.Quotient.mk_surjective }, isFiniteTorsionFree_self⟩

/-- Example. The residue field of the ring of `p`-adic integers is finite over it and is not
a finite torsion-free algebra: it is killed by `p`. -/
theorem not_isFiniteTorsionFree_padicInt_residueField :
    ¬ IsFiniteTorsionFree ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]) :=
  (not_isFiniteTorsionFree_quotient
    (fun h => IsDiscreteValuationRing.not_a_field ℤ_[p] h)
    (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top).2

end Padic

end Algebra.FiniteTorsionFreeSanity
