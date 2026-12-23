import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.Lemmas.Links2.HeckeA.PermutationBraid
import Canon.Published2.HeckeA.StandardBasis
import Canon.RepresentationTheory.Hecke.IwahoriStandardBasis

/-!
# Tests for the standard basis and the standard trace of the Hecke algebra of type A

Basis: the vector of the transposition of two neighbours is the generator, on three strands the
longest permutation gives `T₀ T₁ T₀`; the products with the generators; in the group algebra the
basis is the basis of permutations; it is the library's standard basis of the Iwahori-Hecke algebra
of the Coxeter system of type A.

Trace: its values on `1`, on a generator and on the square of a generator; it is symmetric, the
bases `T_π` and `T_{π⁻¹}` are dual up to powers of `b`; it is the library's trace of the
Iwahori-Hecke algebra.

Positive permutation braids: they are the images of the simple elements of the braid group; for
`x = s` they are the standard basis; for `x = 1` they are self-dual.
-/

namespace Published2.HeckeAStandardBasisSanity

open Garside.Perm StandardForms.JimboHecke Published2.HeckeA

variable {R : Type*} [CommRing R]

section Basis

/-- The vector of the transposition of two neighbours is the generator. -/
theorem standardBasis_swap (a b : R) {m : ℕ} (i : Fin m) :
    standardBasis a b (m + 1) (Equiv.swap i.castSucc i.succ) =
      (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) :=
  standardBasis_adjSwap a b i

/-- On three strands the reversal gives `T₀ T₁ T₀`. -/
theorem standardBasis_rev (a b : R) :
    standardBasis a b 3 Fin.revPerm =
      HeckeAlgebraB.T a b (0 : Fin 2) * HeckeAlgebraB.T a b (1 : Fin 2) *
        HeckeAlgebraB.T a b (0 : Fin 2) := by
  have hw : Garside.Perm.IsReduced (m := 2) [0, 1, 0] := by
    unfold Garside.Perm.IsReduced
    decide
  have h : wordPerm (m := 2) [0, 1, 0] = Fin.revPerm := by decide
  rw [← h, standardBasis_apply a b (isReducedWord_wordPerm hw)]
  simp [mul_assoc]

/-- The product of a generator with a basis vector. -/
theorem T_mul_standardBasis (a b : R) {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin (m + 1))) :
    (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) * standardBasis a b (m + 1) π =
      if π⁻¹ i.castSucc < π⁻¹ i.succ then
        standardBasis a b (m + 1) (Equiv.swap i.castSucc i.succ * π)
      else a • standardBasis a b (m + 1) π +
        b • standardBasis a b (m + 1) (Equiv.swap i.castSucc i.succ * π) := by
  split_ifs with h
  · exact T_mul_standardBasis_of_lt a b h
  · exact T_mul_standardBasis_of_gt a b
      (lt_of_le_of_ne (not_lt.1 h) fun e => i.castSucc_lt_succ.ne' (π⁻¹.injective e))

/-- For `a = 0` and `b = 1` the algebra maps to the group algebra of the symmetric group, the
generators going to the transpositions of neighbours; every basis vector goes to its permutation. -/
theorem map_standardBasis {n : ℕ}
    (φ : HeckeAlgebraB R 0 1 n →ₐ[R] MonoidAlgebra R (Equiv.Perm (Fin n)))
    (hφ : ∀ i, φ (HeckeAlgebraB.T 0 1 i) =
      MonoidAlgebra.of R _ (Braid.BraidGroup.toPerm n (Braid.BraidGroup.σ i)))
    (π : Equiv.Perm (Fin n)) : φ (standardBasis 0 1 n π) = MonoidAlgebra.of R _ π := by
  obtain ⟨w, hw⟩ := exists_isReducedWord π
  rw [standardBasis_apply 0 1 hw, ← hw.1, map_list_prod, map_list_prod, map_list_prod, List.map_map,
    List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => hφ i)

open Equiv.Perm in
/-- An algebra map to the Iwahori-Hecke algebra of the Coxeter system of type A that sends
generators to generators sends the standard basis to the library's standard basis. -/
theorem map_standardBasis_coxeter {a b : R} {m : ℕ} (p : (CoxeterMatrix.A m).HeckeParameters R)
    (φ : HeckeAlgebraB R a b (m + 1) →ₐ[R] (coxeterSystem m).iwahoriHeckeAlgebra p)
    (hφ : ∀ i : Fin m, φ (HeckeAlgebraB.T a b i) = (coxeterSystem m).iwahoriHeckeGenerator p i)
    (π : Equiv.Perm (Fin (m + 1))) :
    φ (standardBasis a b (m + 1) π) = (coxeterSystem m).standardBasis p π := by
  obtain ⟨w, rfl, hw⟩ := exists_isReduced π
  have hword : ∀ v : List (Fin m), (coxeterSystem m).wordProd v = wordPerm v := fun v => by
    rw [CoxeterSystem.wordProd, wordPerm]
    exact congrArg List.prod (List.map_congr_left fun i _ => coxeterSystem_simple m i)
  have hred : (coxeterSystem m).IsReduced w := by
    refine le_antisymm ((coxeterSystem m).length_wordProd_le w) ?_
    obtain ⟨v, hv, hv'⟩ := (coxeterSystem m).exists_isReduced ((coxeterSystem m).wordProd w)
    rw [hv', hv.eq, ← hw, ← hword, hv', hword]
    exact invCount_wordPerm_le v
  rw [standardBasis_apply a b (isReducedWord_wordPerm hw), map_list_prod, List.map_map, ← hword,
    CoxeterSystem.standardBasis_apply, ← CoxeterSystem.iwahoriHeckeWord_eq_standard _ _ _ hred,
    CoxeterSystem.iwahoriHeckeWord]
  exact congrArg List.prod (List.map_congr_left fun i _ => hφ i)

end Basis

section Trace

/-- The trace of `1` is `1`. -/
theorem standardTrace_one (a b : R) (n : ℕ) : standardTrace a b n 1 = 1 := by
  rw [← standardBasis_one a b, standardTrace_standardBasis, if_pos rfl]

/-- The trace of a generator is `0`. -/
theorem standardTrace_T (a b : R) {m : ℕ} (i : Fin m) :
    standardTrace a b (m + 1) (HeckeAlgebraB.T a b i) = 0 := by
  rw [← standardBasis_adjSwap, standardTrace_standardBasis, if_neg]
  exact fun h => i.castSucc_lt_succ.ne (by simpa using (DFunLike.congr_fun h i.castSucc).symm)

/-- The trace of the square of a generator is `b`. -/
theorem standardTrace_T_mul_T (a b : R) {m : ℕ} (i : Fin m) :
    standardTrace a b (m + 1)
      (HeckeAlgebraB.T a b (n := m + 1) i * HeckeAlgebraB.T a b (n := m + 1) i) = b := by
  rw [HeckeAlgebraB.T_mul_self, map_add, map_smul, standardTrace_T, smul_zero, zero_add,
    Algebra.algebraMap_eq_smul_one, map_smul, standardTrace_one, smul_eq_mul, mul_one]

/-- The trace is symmetric. -/
theorem standardTrace_mul_comm {a b : R} {n : ℕ} (x y : HeckeAlgebraB R a b n) :
    standardTrace a b n (x * y) = standardTrace a b n (y * x) :=
  standardTrace_comm a b x y

/-- The bases `T_π` and `T_{π⁻¹}` are dual to each other up to powers of `b`. -/
theorem standardTrace_mul_inv (a b : R) {n : ℕ} (π ρ : Equiv.Perm (Fin n)) :
    standardTrace a b n (standardBasis a b n π * standardBasis a b n ρ⁻¹) =
      if π = ρ then b ^ invCount π else 0 := by
  simp only [standardTrace_mul, mul_inv_eq_one]

/-- If `b` is a unit then the trace is nondegenerate: only `0` is orthogonal to the algebra. -/
theorem eq_zero_of_standardTrace_mul_eq_zero {a b : R} (hb : IsUnit b) {n : ℕ}
    {x : HeckeAlgebraB R a b n} (hx : ∀ y, standardTrace a b n (x * y) = 0) : x = 0 := by
  refine (standardBasis a b n).ext_elem fun ρ => ?_
  have h := hx (standardBasis a b n ρ⁻¹)
  rw [← (standardBasis a b n).sum_repr x, Finset.sum_mul, map_sum] at h
  simp only [smul_mul_assoc, map_smul, standardTrace_mul_inv, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [map_zero, Finsupp.zero_apply]
  exact (hb.pow _).mul_left_eq_zero.1 h

open Equiv.Perm in
/-- An algebra map to the Iwahori-Hecke algebra of the Coxeter system of type A that sends
generators to generators carries the trace to the library's trace. -/
theorem iwahoriHeckeTrace_map {a b : R} {m : ℕ} (p : (CoxeterMatrix.A m).HeckeParameters R)
    (φ : HeckeAlgebraB R a b (m + 1) →ₐ[R] (coxeterSystem m).iwahoriHeckeAlgebra p)
    (hφ : ∀ i : Fin m, φ (HeckeAlgebraB.T a b i) = (coxeterSystem m).iwahoriHeckeGenerator p i)
    (x : HeckeAlgebraB R a b (m + 1)) :
    (coxeterSystem m).iwahoriHeckeTrace p (φ x) = standardTrace a b (m + 1) x := by
  have h : (coxeterSystem m).iwahoriHeckeTrace p ∘ₗ φ.toLinearMap = standardTrace a b (m + 1) :=
    (standardBasis a b (m + 1)).ext fun π => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_standardBasis_coxeter p φ hφ,
        CoxeterSystem.standardBasis_apply, standardTrace_standardBasis]
      exact (DFunLike.congr_fun
        ((coxeterSystem m).iwahoriHeckeStandard_apply_single_one p π) 1).trans
          (Finsupp.single_apply ..)
  exact LinearMap.congr_fun h x

end Trace

section PermutationBraids

variable (s x : Rˣ) {n : ℕ}

/-- The basis vectors are the images of the simple elements of the braid group, the positive
permutation braids.  The permutation of the end points is the inverse of the product of the
transpositions, because the strings are followed from the top. -/
theorem crossingHom_simple {P : Braid.BraidGroup n}
    (hP : P ∈ Garside.simples (Set.range Braid.BraidGroup.σ) (Braid.garside n)) :
    crossingHom s x n P = permutationBraidBasis s x n (Braid.BraidGroup.toPerm n P)⁻¹ := by
  obtain ⟨w, hw⟩ := exists_isReducedWord (Braid.BraidGroup.toPerm n P)
  rw [permutationBraidBasis_apply_word s x hw, eq_prod_map_σ hP rfl hw.1 hw.2, map_list_prod,
    List.map_map]
  exact congrArg (fun l => Units.val (List.prod l))
    (List.map_congr_left fun i _ => Braid.BraidGroup.lift_σ ..)

/-- For the framing parameter `s` the basis is the standard basis, with the inverse indices. -/
theorem permutationBraidBasis_self (π : Equiv.Perm (Fin n)) :
    permutationBraidBasis s s n π = standardBasis _ _ n π⁻¹ := by
  rw [permutationBraidBasis_apply, Units.mul_inv, one_pow, one_smul]

/-- For `x = 1` the vectors of `π` and `π⁻¹` are dual to each other for the standard trace. -/
theorem standardTrace_dual (π ρ : Equiv.Perm (Fin n)) :
    standardTrace _ _ n (permutationBraidBasis s 1 n π * permutationBraidBasis s 1 n ρ⁻¹) =
      if π = ρ then 1 else 0 := by
  simp only [standardTrace_permutationBraidBasis_mul, mul_inv_eq_one]

end PermutationBraids

end Published2.HeckeAStandardBasisSanity
