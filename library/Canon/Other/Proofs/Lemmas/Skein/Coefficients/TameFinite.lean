import Canon.Other.Proofs.Lemmas.Skein.Coefficients.LaurentPoints
import Canon.Other.Proofs.Skein.Tame
import Mathlib.Algebra.Module.PID
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Finitely generated modules over `ℚ[A, A⁻¹]` are tame

A finitely generated module over a principal ideal domain is a sum of cyclic modules, and a
non-zero element that kills its torsion has only finitely many cyclotomic factors.

## Main results

* `Canon.Skein.IsDirectSumOfCyclic.of_finite`
* `Canon.Skein.IsTame.of_finite`
-/

noncomputable section

open Polynomial
open scoped DirectSum LaurentPolynomial nonZeroDivisors

namespace Canon.Skein

/-- Over a principal ideal domain a finitely generated module is a direct sum of cyclic
modules. -/
theorem IsDirectSumOfCyclic.of_finite {R S : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup S] [Module R S] [Module.Finite R S] :
    IsDirectSumOfCyclic R S := by
  classical
  obtain ⟨n, ι, _, p, -, e, ⟨g⟩⟩ := Module.equiv_free_prod_directSum (R := R) (M := S)
  let J : Fin n ⊕ ι → Ideal R := Sum.elim (fun _ => ⊥) (fun i => R ∙ p i ^ e i)
  exact ⟨Fin n ⊕ ι, J, ⟨g.trans ((((Finsupp.linearEquivFunOnFinite R R (Fin n)).trans
      (LinearEquiv.piCongrRight fun _ => (Submodule.quotEquivOfEqBot ⊥ rfl).symm)).prodCongr
      (DirectSum.linearEquivFunOnFintype R ι _)).trans
    ((LinearEquiv.sumPiEquivProdPi R (Fin n) ι fun s => R ⧸ J s).symm.trans
      (DirectSum.linearEquivFunOnFintype R (Fin n ⊕ ι) _).symm))⟩⟩

/-- A non-zero Laurent polynomial is divisible by finitely many cyclotomic polynomials only. -/
lemma exists_odd_notMem_cyclotomicIdeal {a : ℚ[T;T⁻¹]} (ha : a ≠ 0) :
    ∃ N, Odd N ∧ a ∉ cyclotomicIdeal (2 * N) := by
  obtain ⟨k, p, hp⟩ := LaurentPolynomial.exists_T_pow a
  have hp0 : p ≠ 0 := fun h => ha <| by
    rw [h, map_zero] at hp
    exact (mul_eq_zero.1 hp.symm).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero
  set s := (p.map (algebraMap ℚ ℂ)).roots.toFinset.sup orderOf
  refine ⟨2 * s + 1, odd_two_mul_add_one s, fun hmem => ?_⟩
  set n := 2 * (2 * s + 1) with hn
  set z := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n (by omega)
  set φ : ℚ[T;T⁻¹] →+* ℂ :=
    LaurentPolynomial.eval₂ (algebraMap ℚ ℂ) (Units.mk0 z (Complex.exp_ne_zero _)) with hφ
  have hroot : φ (toLaurent p) = 0 := by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    have h0 : φ (toLaurent (cyclotomic n ℚ)) = 0 := by
      rw [hφ, LaurentPolynomial.eval₂_toLaurent, eval₂_eq_eval_map, map_cyclotomic]
      exact (hz.isRoot_cyclotomic (by omega)).eq_zero
    rw [hp, ← hy, map_mul, map_mul, h0, mul_zero, zero_mul]
  rw [hφ, LaurentPolynomial.eval₂_toLaurent, eval₂_eq_eval_map] at hroot
  have hle : orderOf z ≤ s :=
    Finset.le_sup (f := orderOf) (Multiset.mem_toFinset.2 ((mem_roots (map_ne_zero hp0)).2 hroot))
  rw [← hz.eq_orderOf] at hle
  omega

/-- A finitely generated module over `ℚ[A, A⁻¹]` is tame. -/
theorem IsTame.of_finite {S : Type} [AddCommGroup S] [Module ℚ[T;T⁻¹] S]
    [Module.Finite ℚ[T;T⁻¹] S] : IsTame S := by
  have := isPrincipalIdealRing_laurentPolynomial
  refine ⟨.of_finite, ?_⟩
  have : IsNoetherian ℚ[T;T⁻¹] S := isNoetherian_of_isNoetherianRing_of_finite _ _
  obtain ⟨a, ha, ha'⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (Submodule.torsion_isTorsion (R := ℚ[T;T⁻¹]) (M := S))
  obtain ⟨N, hN, hmem⟩ := exists_odd_notMem_cyclotomicIdeal (nonZeroDivisors.ne_zero ha')
  refine ⟨N, hN, fun f hf => hmem ((Submodule.Quotient.mk_eq_zero _).1 (hf ?_))⟩
  set c : ℚ[T;T⁻¹] := toLaurent (cyclotomic (2 * N) ℚ) with hc
  have hsmul : ∀ r : ℚ[T;T⁻¹], r • f (Submodule.Quotient.mk 1) = f (Submodule.Quotient.mk r) :=
    fun r => by rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have hc0 : c ∈ ℚ[T;T⁻¹]⁰ := mem_nonZeroDivisors_of_ne_zero fun h =>
    cyclotomic_ne_zero (2 * N) ℚ (toLaurent_injective (h.trans (map_zero _).symm))
  have hx : f (Submodule.Quotient.mk 1) ∈ Submodule.torsion ℚ[T;T⁻¹] S := by
    refine ⟨⟨c, hc0⟩, ?_⟩
    show c • f (Submodule.Quotient.mk 1) = 0
    rw [hsmul, (Submodule.Quotient.mk_eq_zero (cyclotomicIdeal (2 * N))).2
      (Ideal.mem_span_singleton_self _), map_zero]
  rw [map_zero, ← hsmul]
  exact congrArg Subtype.val (Submodule.mem_annihilator.1 ha ⟨_, hx⟩ Submodule.mem_top)

end Canon.Skein

end
