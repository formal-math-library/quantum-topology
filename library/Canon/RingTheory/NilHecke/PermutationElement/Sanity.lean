import Canon.RingTheory.NilHecke.PermutationElement
import Canon.RingTheory.NilHecke.Faithful

noncomputable section

open Equiv MvPolynomial

namespace NilHeckeAlgebra.PartialOfPerm

/-- A word no longer than every word with the same product is reduced. -/
theorem isReducedWord_of_forall_le (n : ℕ) (l : List (Fin n))
    (h : ∀ l' : List (Fin n), (l'.map (Perm.coxeterGen n)).prod =
      (l.map (Perm.coxeterGen n)).prod → l.length ≤ l'.length) : Perm.IsReducedWord n l := by
  show sInf {m | ∃ l' : List (Fin n), l'.length = m ∧
    (l'.map (Perm.coxeterGen n)).prod = (l.map (Perm.coxeterGen n)).prod} = l.length
  have hl : l.length ∈ {m | ∃ l' : List (Fin n), l'.length = m ∧
      (l'.map (Perm.coxeterGen n)).prod = (l.map (Perm.coxeterGen n)).prod} := ⟨l, rfl, rfl⟩
  obtain ⟨l', hl', hp⟩ := Nat.sInf_mem ⟨_, hl⟩
  refine le_antisymm (Nat.sInf_le hl) ?_
  rw [← hl']
  exact h l' hp

/-- If `l` is the only reduced word of `w` of its length, the chosen reduced word of `w` is `l`. -/
theorem reducedWord_eq (n : ℕ) (w : Perm (Fin (n + 1))) (l : List (Fin n))
    (hw : (l.map (Perm.coxeterGen n)).prod = w) (hred : Perm.IsReducedWord n l)
    (huniq : ∀ l' : List (Fin n), l'.length = l.length →
      (l'.map (Perm.coxeterGen n)).prod = w → l' = l) : Perm.reducedWord n w = l := by
  have hspec : Perm.IsReducedWord n (Perm.reducedWord n w) ∧
      ((Perm.reducedWord n w).map (Perm.coxeterGen n)).prod = w :=
    Perm.reducedWord_spec n w
  refine huniq _ ?_ hspec.2
  have h1 := hspec.1
  have h2 : Perm.coxeterLength n (l.map (Perm.coxeterGen n)).prod = l.length := hred
  unfold Perm.IsReducedWord at h1
  rw [hspec.2] at h1
  rw [hw] at h2
  exact h1.symm.trans h2

/-- The chosen reduced word of the identity is empty. -/
theorem reducedWord_one (n : ℕ) : Perm.reducedWord n 1 = [] :=
  reducedWord_eq n 1 [] rfl (isReducedWord_of_forall_le n [] fun _ _ => Nat.zero_le _)
    fun _ h _ => List.eq_nil_of_length_eq_zero h

/-- The chosen reduced word of `sᵢ` is `[i]`. -/
theorem reducedWord_coxeterGen (n : ℕ) (i : Fin n) :
    Perm.reducedWord n (Perm.coxeterGen n i) = [i] := by
  have hne : Perm.coxeterGen n i ≠ 1 := by
    intro h
    have := congrArg (fun σ : Perm (Fin (n + 1)) => σ i.castSucc) h
    simp only [Perm.coxeterGen_eq_swap, swap_apply_left, Perm.one_apply] at this
    exact (Fin.castSucc_lt_succ (i := i)).ne' this
  refine reducedWord_eq n _ [i] (by simp) (isReducedWord_of_forall_le n [i] fun l' hl' => ?_)
    fun l' hlen hp => ?_
  · rcases l' with _ | ⟨a, l'⟩
    · exact absurd (by simpa using hl'.symm) hne
    · simp
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
    have := congrArg (fun σ : Perm (Fin (n + 1)) => σ a.castSucc) hp
    simp only [Perm.coxeterGen_eq_swap, swap_apply_left, swap_apply_def] at this
    congr 1
    split_ifs at this with h1 h2 <;>
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Rouquier's Demazure operator sends `Xᵢ` to `-1`. -/
theorem demazure_X_castSucc (R : Type*) [CommRing R] [IsDomain R] {n : ℕ} (i : Fin n) :
    demazure R i (X i.castSucc) = -1 := by
  have hd : (X i.succ - X i.castSucc : MvPolynomial (Fin (n + 1)) R) ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne (Fin.castSucc_lt_succ (i := i)).ne')
  have h : (X i.succ - X i.castSucc) * demazure R i (X i.castSucc) =
      X i.castSucc - rename (Perm.coxeterGen n i) (X i.castSucc) :=
    Classical.epsilon_spec (p := fun Q => (X i.succ - X i.castSucc) * Q =
      X i.castSucc - rename (Perm.coxeterGen n i) (X i.castSucc))
      ⟨-1, by rw [rename_X, Perm.coxeterGen, swap_apply_left]; ring⟩
  rw [rename_X, Perm.coxeterGen, swap_apply_left] at h
  exact mul_left_cancel₀ hd (by rw [h]; ring)

end NilHeckeAlgebra.PartialOfPerm

namespace NilHeckeAlgebra

open PartialOfPerm

section Semiring

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- The values `∂_1 = 1` and `∂_{s_j} = u_j`.
Catalogue: qt-def-element-of-the-nilhecke-ring-attached-to-a-permutation. -/
theorem partialOfPerm_one_and_coxeterGen (j : Fin n) :
    partialOfPerm R (1 : Perm (Fin (n + 1))) = 1 ∧
      partialOfPerm R (Perm.coxeterGen n j) = u R j := by
  refine ⟨?_, ?_⟩
  · rw [partialOfPerm, reducedWord_one]
    rfl
  · rw [partialOfPerm, reducedWord_coxeterGen]
    simp

variable (n) in
/-- The idempotent `e_{n+1}` is `x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1} ∂_{w₀}` with `∂_{w₀} = partialOfPerm` at the
longest element: the factor written inline in `idempotent` is this element.
Catalogue: qt-def-element-of-the-nilhecke-ring-attached-to-a-permutation. -/
theorem idempotent_eq_mul_partialOfPerm :
    idempotent R n = (List.ofFn fun k : Fin (n + 1) => x R k ^ (n - (k : ℕ))).prod *
      partialOfPerm R (Perm.longestElement n) :=
  rfl

end Semiring

section Domain

variable (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}

/-- Over a domain, `∂_w` acts on `R[X₀, …, Xₙ]` by Lauda's composite divided difference
`MvPolynomial.divDiffOfPerm R w`, for every `w`.
Catalogue: qt-def-element-of-the-nilhecke-ring-attached-to-a-permutation. -/
theorem polynomialRep_partialOfPerm (w : Perm (Fin (n + 1))) :
    polynomialRep R n (partialOfPerm R w) = divDiffOfPerm R w := by
  rw [partialOfPerm, divDiffOfPerm, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, polynomialRep, u, RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction,
    FreeAlgebra.lift_ι_apply, Sum.elim_inr]

end Domain

/-- The sign: in `NH₂` over `ℤ`, `∂_{s₀}` sends `X₀` to `1` (Khovanov–Lauda's
`∂_a f = (f - s_a f)/(x_a - x_{a+1})`), while Rouquier's `demazureOfPerm` sends it to `-1`.
Catalogue: qt-def-element-of-the-nilhecke-ring-attached-to-a-permutation. -/
theorem polynomialRep_partialOfPerm_swap_X_zero :
    polynomialRep ℤ 1 (partialOfPerm ℤ (Perm.coxeterGen 1 0)) (X 0) = 1 ∧
      demazureOfPerm ℤ (Perm.coxeterGen 1 0) (X 0) = -1 := by
  have h := demazure_X_castSucc ℤ (0 : Fin 1)
  rw [Fin.castSucc_zero] at h
  rw [polynomialRep_partialOfPerm, divDiffOfPerm, demazureOfPerm, reducedWord_coxeterGen]
  simp [divDiff, h]

end NilHeckeAlgebra

namespace NilHeckeAlgebra

namespace PartialOfPermSanity

section Semiring

variable (R : Type*) [CommSemiring R] {n : ℕ}

/-- The chosen word of `w` is a reduced word of `w`: every permutation has one. -/
theorem isReducedWord_reducedWord (w : Perm (Fin (n + 1))) :
    Perm.IsReducedWord n (Perm.reducedWord n w) ∧
      ((Perm.reducedWord n w).map (Perm.coxeterGen n)).prod = w :=
  Schubert.hWordSpec n w

/-- The choice of the reduced word does not matter: the product of the `u_j` along any reduced
word of `w` is `∂_w`. -/
theorem prod_map_u_eq_partialOfPerm (w : Perm (Fin (n + 1))) (l : List (Fin n))
    (hl : Perm.IsReducedWord n l) (hw : (l.map (Perm.coxeterGen n)).prod = w) :
    (l.map (u R)).prod = partialOfPerm R w := by
  subst hw
  exact prod_map_u_of_reduced R l hl

/-- The word has to be reduced: along a word that is not reduced the product of the `u_j` is
zero. -/
theorem prod_map_u_eq_zero_of_not_isReducedWord (l : List (Fin n))
    (hl : ¬Perm.IsReducedWord n l) : (l.map (u R)).prod = 0 :=
  prod_map_u_eq_zero R l hl

/-- `u_j ∂_w = ∂_{s_j w}` when `s_j w` is longer than `w`. -/
theorem u_mul_partialOfPerm_of_length_eq (j : Fin n) (w : Perm (Fin (n + 1)))
    (h : Perm.coxeterLength n (Perm.coxeterGen n j * w) = Perm.coxeterLength n w + 1) :
    u R j * partialOfPerm R w = partialOfPerm R (Perm.coxeterGen n j * w) := by
  rw [u_mul_partialOfPerm, if_pos h]

/-- `u_j ∂_w = 0` when `s_j w` is shorter than `w`. -/
theorem u_mul_partialOfPerm_of_length_ne (j : Fin n) (w : Perm (Fin (n + 1)))
    (h : Perm.coxeterLength n (Perm.coxeterGen n j * w) ≠ Perm.coxeterLength n w + 1) :
    u R j * partialOfPerm R w = 0 := by
  rw [u_mul_partialOfPerm, if_neg h]

end Semiring

section Domain

variable (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}

/-- Over a domain different permutations give different elements. -/
theorem partialOfPerm_injective :
    Function.Injective (partialOfPerm R : Perm (Fin (n + 1)) → NilHeckeAlgebra R n) := by
  classical
  intro v w hvw
  by_contra hne
  have h := (sum_eq_zero_iff R (n := n) (Pi.single v 1 - Pi.single w 1)).mp (by
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single v, Finset.sum_eq_single w]
    · rw [Pi.single_eq_same, Pi.single_eq_same, map_one, one_mul, one_mul, hvw, sub_self]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, map_zero, zero_mul]
    · intro hw
      exact absurd (Finset.mem_univ w) hw
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, map_zero, zero_mul]
    · intro hv
      exact absurd (Finset.mem_univ v) hv)
  have hv := congrFun h v
  rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero, Pi.zero_apply] at hv
  exact one_ne_zero hv

/-- Over a domain no `∂_w` is zero. -/
theorem partialOfPerm_ne_zero (w : Perm (Fin (n + 1))) : partialOfPerm R w ≠ 0 := by
  classical
  intro hw
  have h := (sum_eq_zero_iff R (n := n) (Pi.single w 1)).mp (by
    rw [Finset.sum_eq_single w]
    · rw [Pi.single_eq_same, map_one, one_mul, hw]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, map_zero, zero_mul]
    · intro hw'
      exact absurd (Finset.mem_univ w) hw')
  have hv := congrFun h w
  rw [Pi.single_eq_same, Pi.zero_apply] at hv
  exact one_ne_zero hv

end Domain

/-- In `S₃` the word `s₀ s₁` is reduced. -/
theorem isReducedWord_zero_one : Perm.IsReducedWord 2 [0, 1] := by
  rw [Perm.IsReducedWord, Schubert.hLenInv]
  decide

/-- In `S₃` the word `s₀ s₁ s₀` is reduced. -/
theorem isReducedWord_zero_one_zero : Perm.IsReducedWord 2 [0, 1, 0] := by
  rw [Perm.IsReducedWord, Schubert.hLenInv]
  decide

/-- In `S₃` the word `s₁ s₀ s₁` is reduced. -/
theorem isReducedWord_one_zero_one : Perm.IsReducedWord 2 [1, 0, 1] := by
  rw [Perm.IsReducedWord, Schubert.hLenInv]
  decide

/-- Three strands over the integers: `∂_{s₀ s₁} = u₀ u₁`, in this order. -/
theorem partialOfPerm_int_zero_one :
    partialOfPerm ℤ (Perm.coxeterGen 2 0 * Perm.coxeterGen 2 1) = u ℤ 0 * u ℤ 1 := by
  rw [← prod_map_u_eq_partialOfPerm ℤ _ [0, 1] isReducedWord_zero_one (by simp)]
  simp

/-- Three strands over the integers: for the longest permutation `w₀ = s₀ s₁ s₀ = s₁ s₀ s₁` both
reduced words give the same element, `∂_{w₀} = u₀ u₁ u₀ = u₁ u₀ u₁`. -/
theorem partialOfPerm_int_longest :
    partialOfPerm ℤ (Perm.coxeterGen 2 0 * Perm.coxeterGen 2 1 * Perm.coxeterGen 2 0) =
        u ℤ 0 * u ℤ 1 * u ℤ 0 ∧
      partialOfPerm ℤ (Perm.coxeterGen 2 0 * Perm.coxeterGen 2 1 * Perm.coxeterGen 2 0) =
        u ℤ 1 * u ℤ 0 * u ℤ 1 := by
  constructor
  · rw [← prod_map_u_eq_partialOfPerm ℤ _ [0, 1, 0] isReducedWord_zero_one_zero (by simp [mul_assoc])]
    simp [mul_assoc]
  · rw [← prod_map_u_eq_partialOfPerm ℤ _ [1, 0, 1] isReducedWord_one_zero_one (by decide)]
    simp [mul_assoc]

/-- Two strands over the integers: `∂_1 = 1`. -/
theorem partialOfPerm_int_one : partialOfPerm ℤ (1 : Perm (Fin 2)) = 1 :=
  partialOfPerm_one ℤ

/-- Three strands over the integers: `∂_{s₀ s₁}` and `∂_{s₁ s₀}` are different. -/
theorem partialOfPerm_int_zero_one_ne :
    partialOfPerm ℤ (Perm.coxeterGen 2 0 * Perm.coxeterGen 2 1) ≠
      partialOfPerm ℤ (Perm.coxeterGen 2 1 * Perm.coxeterGen 2 0) :=
  fun h => absurd (partialOfPerm_injective ℤ h) (by decide)

/-- Three strands over the integers: `∂_{w₀}` sends the staircase monomial `X₀² X₁` to `1`. -/
theorem polynomialRep_partialOfPerm_int_longest_apply :
    polynomialRep ℤ 2
        (partialOfPerm ℤ (Perm.coxeterGen 2 0 * Perm.coxeterGen 2 1 * Perm.coxeterGen 2 0))
        (X 0 ^ 2 * X 1) = 1 := by
  have h1 : divDiff ℤ (0 : Fin 2) (X 0 ^ 2 * X 1) = X 0 * X 1 :=
    Schubert.divDiff_eq ℤ 2 0 _ _ (by
      rw [map_mul, map_pow, rename_X, rename_X]
      show (X 0 - X 1) * (X 0 * X 1) = X 0 ^ 2 * X 1 - X 1 ^ 2 * X 0
      ring)
  have h2 : divDiff ℤ (1 : Fin 2) (X 0 * X 1) = X 0 :=
    Schubert.divDiff_eq ℤ 2 1 _ _ (by
      rw [map_mul, rename_X, rename_X]
      show (X 1 - X 2) * X 0 = X 0 * X 1 - X 0 * X 2
      ring)
  have h3 : divDiff ℤ (0 : Fin 2) (X 0) = 1 :=
    Schubert.divDiff_eq ℤ 2 0 _ _ (by
      rw [rename_X]
      show (X 0 - X 1) * 1 = X 0 - X 1
      ring)
  rw [partialOfPerm_int_longest.1, map_mul (polynomialRep ℤ 2), map_mul (polynomialRep ℤ 2),
    polynomialRep_u_eq_divDiff, polynomialRep_u_eq_divDiff, Module.End.mul_apply,
    Module.End.mul_apply, h1, h2, h3]

end PartialOfPermSanity

end NilHeckeAlgebra

end
