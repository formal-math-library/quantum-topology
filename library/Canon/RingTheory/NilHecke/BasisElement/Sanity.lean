import Canon.GroupTheory.Coxeter.SymmetricGroup.ReducedWord.Sanity
import Canon.RingTheory.NilHecke.Basic.Sanity
import Canon.RingTheory.NilHecke.BasisElement
import Canon.RingTheory.NilHecke.Faithful

/-!
# Tests for the elements `u_w` of the nilCoxeter algebra

`u_1 = 1` and `u_{sᵢ} = uᵢ`.  The element `u_w` does not depend on the reduced word: the product
of the generators along any reduced word of `w` is `u_w`, and along a word that is not reduced it
is `0`.  Hence `u_v u_w` is `u_{vw}` if the lengths add up and `0` otherwise.  For three letters
the six elements are computed, `u_{s₀s₁} ≠ u_{s₁s₀}`, and the element of the longest permutation
is not `0`.  The `u_w` span the algebra, and over a domain they are linearly independent.
-/

namespace NilCoxeterAlgebra

open Equiv

section Semiring

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- The element of the identity permutation is `1`. -/
theorem basisElement_one : basisElement R (1 : Perm (Fin (n + 1))) = 1 := by
  rw [basisElement, Perm.reducedWord_one_eq_nil, List.map_nil, List.prod_nil]

/-- The element of the elementary transposition `sᵢ` is the generator `uᵢ`. -/
theorem basisElement_coxeterGen (i : Fin n) : basisElement R (Perm.coxeterGen n i) = T R i := by
  rw [basisElement, Perm.reducedWord_coxeterGen_eq_singleton, List.map_singleton,
    List.prod_singleton]

/-- Generators whose indices differ by at least two commute. -/
theorem T_mul_T_comm (i j : Fin n) (h : (i : ℕ) + 1 < j) : T R i * T R j = T R j * T R i :=
  RelationSanity.T_mul_T_of_far R i j (by rw [abs_sub_comm, lt_abs]; left; omega)

/-- The element `u_w` does not depend on the reduced word, and the word must be reduced: the
product of the generators along a word is the element of the permutation that the word presents
if the word is reduced, and `0` otherwise. -/
theorem prod_map_T (l : List (Fin n)) :
    (l.map (T R)).prod =
      if Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod = l.length then
        basisElement R (l.map (Perm.coxeterGen n)).prod else 0 := by
  split_ifs with hl
  · exact Perm.prod_map_eq_prod_map_reducedWord (T R) (T_mul_T_comm R)
      (RelationSanity.T_braid R) l hl
  · exact NilHeckeAlgebra.wordProd_eq_zero (T R) (RelationSanity.T_mul_self R) (T_mul_T_comm R)
      (RelationSanity.T_braid R) l hl

/-- The product `u_v u_w` is `u_{vw}` if the length of `vw` is the sum of the lengths of `v` and
`w`, and `0` otherwise. -/
theorem basisElement_mul (v w : Perm (Fin (n + 1))) :
    basisElement R v * basisElement R w =
      if Perm.coxeterLength n (v * w) = Perm.coxeterLength n v + Perm.coxeterLength n w then
        basisElement R (v * w) else 0 := by
  have hp : ((Perm.reducedWord n v ++ Perm.reducedWord n w).map (Perm.coxeterGen n)).prod =
      v * w := by
    rw [List.map_append, List.prod_append, Perm.prod_map_coxeterGen_reducedWord,
      Perm.prod_map_coxeterGen_reducedWord]
  have hlen : (Perm.reducedWord n v ++ Perm.reducedWord n w).length =
      Perm.coxeterLength n v + Perm.coxeterLength n w := by
    rw [List.length_append, MvPolynomial.Schubert.length_reducedWord,
      MvPolynomial.Schubert.length_reducedWord]
  have hmul : basisElement R v * basisElement R w =
      ((Perm.reducedWord n v ++ Perm.reducedWord n w).map (T R)).prod := by
    rw [List.map_append, List.prod_append, basisElement, basisElement]
  rw [hmul, prod_map_T, hp, hlen]

/-- The elements `u_w` span the nilCoxeter algebra. -/
theorem span_range_basisElement :
    Submodule.span R (Set.range (basisElement R : Perm (Fin (n + 1)) → NilCoxeterAlgebra R n)) =
      ⊤ := by
  set S := Submodule.span R
    (Set.range (basisElement R : Perm (Fin (n + 1)) → NilCoxeterAlgebra R n)) with hS
  have hT (i : Fin n) (y : NilCoxeterAlgebra R n) (hy : y ∈ S) : T R i * y ∈ S := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      rw [← basisElement_coxeterGen, basisElement_mul]
      split_ifs
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact S.zero_mem
    | zero => rw [mul_zero]; exact S.zero_mem
    | add y z _ _ hy hz => rw [mul_add]; exact S.add_mem hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact S.smul_mem r hy
  have hmul (x : NilCoxeterAlgebra R n) : ∀ y ∈ S, x * y ∈ S := by
    have hx : x ∈ Algebra.adjoin R (Set.range (T R : Fin n → NilCoxeterAlgebra R n)) := by
      rw [RelationSanity.adjoin_range_T]
      exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hT i
    | algebraMap r =>
      intro y hy
      rw [← Algebra.smul_def]
      exact S.smul_mem r hy
    | add x z _ _ hx hz =>
      intro y hy
      rw [add_mul]
      exact S.add_mem (hx y hy) (hz y hy)
    | mul x z _ _ hx hz =>
      intro y hy
      rw [mul_assoc]
      exact hx _ (hz y hy)
  refine eq_top_iff.mpr fun x _ => ?_
  have h1 : (1 : NilCoxeterAlgebra R n) ∈ S := by
    rw [← basisElement_one R]
    exact Submodule.subset_span ⟨_, rfl⟩
  simpa using hmul x 1 h1

end Semiring

/-- For three letters, the element of `s₀ s₁` is `u₀ u₁`. -/
theorem basisElement_two_zero_one :
    basisElement ℤ (Perm.coxeterGen 2 0 * Perm.coxeterGen 2 1) = T ℤ 0 * T ℤ 1 := by
  rw [basisElement, Perm.reducedWord_two_zero_one]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- For three letters, the element of `s₁ s₀` is `u₁ u₀`, which is not the element of
`s₀ s₁`. -/
theorem basisElement_two_one_zero :
    basisElement ℤ (Perm.coxeterGen 2 1 * Perm.coxeterGen 2 0) = T ℤ 1 * T ℤ 0 ∧
      basisElement ℤ (Perm.coxeterGen 2 0 * Perm.coxeterGen 2 1) ≠
        basisElement ℤ (Perm.coxeterGen 2 1 * Perm.coxeterGen 2 0) := by
  have h : basisElement ℤ (Perm.coxeterGen 2 1 * Perm.coxeterGen 2 0) = T ℤ 1 * T ℤ 0 := by
    rw [basisElement, Perm.reducedWord_two_one_zero]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine ⟨h, ?_⟩
  rw [h, basisElement_two_zero_one]
  exact RelationSanity.T_zero_mul_T_one_ne

/-- For three letters, the element of the longest permutation is `u₀ u₁ u₀ = u₁ u₀ u₁`, the
products along its two reduced words, and it is not `0`. -/
theorem basisElement_two_longest :
    basisElement ℤ (Perm.coxeterGen 2 0 * Perm.coxeterGen 2 1 * Perm.coxeterGen 2 0) =
        T ℤ 0 * T ℤ 1 * T ℤ 0 ∧
      basisElement ℤ (Perm.coxeterGen 2 0 * Perm.coxeterGen 2 1 * Perm.coxeterGen 2 0) =
        T ℤ 1 * T ℤ 0 * T ℤ 1 ∧
      basisElement ℤ (Perm.coxeterGen 2 0 * Perm.coxeterGen 2 1 * Perm.coxeterGen 2 0) ≠ 0 := by
  have h : basisElement ℤ (Perm.coxeterGen 2 0 * Perm.coxeterGen 2 1 * Perm.coxeterGen 2 0) =
      T ℤ 0 * T ℤ 1 * T ℤ 0 := by
    rcases Perm.reducedWord_two_longest.2 with h | h
    · rw [basisElement, h]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    · rw [basisElement, h, RelationSanity.T_braid ℤ 0 1 rfl]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  exact ⟨h, h.trans (RelationSanity.T_braid ℤ 0 1 rfl), h ▸
    RelationSanity.T_zero_mul_T_one_mul_T_zero_ne_zero⟩

/-- Over a domain the elements `u_w` are linearly independent: with
`NilCoxeterAlgebra.span_range_basisElement` they are a basis of the nilCoxeter algebra, indexed
by the permutations. -/
theorem linearIndependent_basisElement (R : Type*) [CommRing R] [IsDomain R] {n : ℕ} :
    LinearIndependent R (basisElement R : Perm (Fin (n + 1)) → NilCoxeterAlgebra R n) := by
  obtain ⟨φ, hφ, -⟩ := RelationSanity.existsUnique_algHom R (NilHeckeAlgebra.u R (n := n))
    (NilHeckeAlgebra.u_mul_self R) (NilHeckeAlgebra.u_braid R)
    (fun i j h => by
      rcases lt_or_gt_of_ne (fun hij : (i : ℕ) = j => by simp [hij] at h) with h' | h'
      · exact NilHeckeAlgebra.u_mul_u_comm R i j (by rw [lt_abs] at h; omega)
      · exact (NilHeckeAlgebra.u_mul_u_comm R j i (by rw [lt_abs] at h; omega)).symm)
  have hmap (w : Perm (Fin (n + 1))) :
      φ (basisElement R w) = NilHeckeAlgebra.partialOfPerm R w := by
    rw [basisElement, NilHeckeAlgebra.partialOfPerm, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => hφ i
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : ∑ w, NilHeckeAlgebra.polynomialInclusion R n (MvPolynomial.C (g w)) *
      NilHeckeAlgebra.partialOfPerm R w = 0 := by
    have := congrArg φ hg
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, hmap, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def]
  have h1 := (NilHeckeAlgebra.sum_eq_zero_iff R fun w => MvPolynomial.C (g w)).mp h0
  exact MvPolynomial.C_injective _ _ ((congrFun h1 i).trans MvPolynomial.C_0.symm)

end NilCoxeterAlgebra
