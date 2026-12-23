import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.QuadrupleSpokes
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.DNumberTest
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleSpokeFive
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.CyclotomicIndex
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.GlobalDimension
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts

/-!
# The spokes with two univalent arms on both sides below index five

A realised lattice both principal graphs of which have, behind a chain, a stable quadruple point
with two univalent branches has it at depth four, so both graphs are `3311` and the index is
`3 + √3`: otherwise the index would not be cyclotomic, or the weights not integral, or the even
global dimension not a d-number.

## Main results

* `SmallIndexSubfactors.eq_four_of_quadruple_spoke`.
-/

open Polynomial GapArithmetic Subfactor.Gap

universe u

namespace SmallIndexSubfactors

open Subfactor

/-- **Only `3311`**: a stable quadruple point with two univalent branches on both sides of a
realised lattice of modulus above two is at depth four, and the squared modulus is `3 + √3`. -/
theorem eq_four_of_quadruple_spoke {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} (hst : L.IsStandard) (hL : IsRealised.{u} L)
    (hd : 2 < L.modulus) {n : ℕ} {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    {P B C : L.PrincipalVertex} {P' B' C' : L.dual.PrincipalVertex}
    (h : IsQuadrupleSpoke L n c₁ c₂ P B C P' B' C') : n = 4 ∧ L.modulus ^ 2 = 3 + √3 := by
  classical
  have hrel := relation_of_quadruple_spoke hst h
  obtain ⟨-, hfin⟩ := stable_of_quadruple_spoke hst hd h
  obtain ⟨K, _, _, _, N, M, -, hidx, hinv⟩ := hL
  rcases mem_of_spoke_modulus hd h.two_le hrel (sq_modulus_mem_maxCyclotomic hinv hidx hfin) with
    rfl | rfl | rfl
  · exact absurd (four_le_of_quadruple_spoke hst hd h) (by norm_num)
  · exact ⟨rfl, sq_eq_of_spoke_modulus_four hd (by simpa using hrel)⟩
  exfalso
  have : Finite L.PrincipalVertex := hfin
  let : Fintype L.PrincipalVertex := Fintype.ofFinite _
  obtain ⟨hX, hS⟩ := evenWeightSum_of_quadruple_spoke hst hd h
  set X := L.modulus ^ 2 with hXdef
  have hX4 : 4 < X := by rw [hXdef]; nlinarith
  have hint : ∀ σ : ℂ →+* ℂ, IsIntegral ℤ (((26 * X - 2 : ℝ) : ℂ) / σ ((26 * X - 2 : ℝ) : ℂ)) :=
    fun σ => by
      have := isIntegral_evenWeightSum_div_map hinv σ
      rwa [hS] at this
  have hirr : Irreducible (Polynomial.X ^ 2 - 126 * Polynomial.X + 420 : ℤ[X]) := by
    have hmon : (Polynomial.X ^ 2 - 126 * Polynomial.X + 420 : ℤ[X]).Monic := by monicity!
    have hdeg : (Polynomial.X ^ 2 - 126 * Polynomial.X + 420 : ℤ[X]).natDegree = 2 := by
      compute_degree!
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun k hk => ?_
    rw [mem_roots hmon.ne_zero] at hk
    simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat] at hk
    rcases (show k ≤ 3 ∨ k = 4 ∨ (4 < k ∧ k < 122) ∨ k = 122 ∨ 123 ≤ k by omega) with
      hk' | rfl | hk' | rfl | hk' <;> nlinarith
  have hroot : aeval ((26 * X - 2 : ℝ) : ℂ)
      (Polynomial.X ^ 2 - 126 * Polynomial.X + 420 : ℤ[X]) = 0 := by
    simp only [map_add, map_sub, map_mul, map_ofNat, map_pow, aeval_X]
    push_cast
    have hXc : ((X : ℂ)) ^ 2 - 5 * X + 1 = 0 := by exact_mod_cast hX
    linear_combination 676 * hXc
  have hne : ((26 * X - 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have h1 := coeff_zero_pow_dvd_coeff_pow hne hint (by monicity!) hirr hroot (k := 1)
    (le_of_lt (lt_of_lt_of_eq (by norm_num : 1 < 2) (by symm; compute_degree!)))
  rw [show (Polynomial.X ^ 2 - 126 * Polynomial.X + 420 : ℤ[X]).natDegree = 2 by compute_degree!]
    at h1
  simp [coeff_X] at h1

end SmallIndexSubfactors
