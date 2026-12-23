import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationAxis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationTransport
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Mutation
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.ExchangeMatrix

/-!
# The change of degrees under a mutation

Let `S'` be the mutation of `S` at `i`. On the degrees `n` with `n i ≤ L n`, where
`L n = ∑ max (B i j) 0 * n j`, replacing `n i` by `L n - n i` is an involution which respects the
pairings: the exponent `B' n'` is the image of `B n` under the linear map of exponents of the
exchange relation.

## Main statements

* `Canon.QuantumSeed.IsMutationAt.seriesExponent_flipDegree`;
* `Canon.QuantumSeed.IsMutationAt.isDegreeInvolution`;
* `Canon.QuantumSeed.IsMutationAt.incomingLog_flipDegree`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} {ex : Finset ι}

variable (i : ex)

/-- The degree with the `i`-th entry replaced by its distance to `L`. -/
def flipDegree (L : (ex →₀ ℕ) →+ ℕ) (n : ex →₀ ℕ) : ex →₀ ℕ :=
  n.update i (L n - n i)

lemma flipDegree_apply_self (L : (ex →₀ ℕ) →+ ℕ) (n : ex →₀ ℕ) :
    flipDegree i L n i = L n - n i := by
  classical
  simp [flipDegree]

lemma flipDegree_apply_of_ne (L : (ex →₀ ℕ) →+ ℕ) (n : ex →₀ ℕ) {j : ex} (h : j ≠ i) :
    flipDegree i L n j = n j := by
  classical
  simp [flipDegree, Function.update_of_ne h]

lemma offAxisDegree_flipDegree (L : (ex →₀ ℕ) →+ ℕ) (n : ex →₀ ℕ) :
    offAxisDegree i (flipDegree i L n) = offAxisDegree i n := by
  classical
  simp only [offAxisDegree_apply]
  exact Finset.sum_congr rfl fun j hj =>
    flipDegree_apply_of_ne i L n (Finset.mem_erase.1 hj).1

lemma axisBound_flipDegree {c : ex → ℤ} (hc : c i = 0) (L : (ex →₀ ℕ) →+ ℕ) (n : ex →₀ ℕ) :
    axisBound c (flipDegree i L n) = axisBound c n := by
  simp only [axisBound_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [hc]
  · rw [flipDegree_apply_of_ne i L n hj]

variable [DecidableEq ι] [Fintype ι] {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F]
  [Algebra k F] {S S' : QuantumSeed v F ex} {i}

/-- The exponent of a flipped degree is the image of the exponent of the degree. -/
theorem IsMutationAt.seriesExponent_flipDegree (h : IsMutationAt i S S') {n : ex →₀ ℕ}
    (hn : n ∈ boundedDegrees i (S.B i)) :
    seriesExponent S'.B (flipDegree i (axisBound (S.B i)) n) =
      S.exchangeMap i (seriesExponent S.B n) := by
  classical
  set L : (ex →₀ ℕ) →+ ℕ := axisBound (S.B i) with hL
  set n' := flipDegree i L n with hn'
  have hLn : ((L n : ℕ) : ℤ) = ∑ j : ex, max (S.B i j) 0 * n j := by
    simp only [hL, axisBound_apply, Nat.cast_sum, Nat.cast_mul, Int.toNat_eq_max]
  have hcol : ∀ (m : ι) (l : ex), S'.B m l = if l = i then -S.B m i else
      S.exchangeMap i ((fun j => S.B j l) + max (S.B i l) 0 • fun j => S.B j i) m := by
    intro m l
    rw [h.exchangeMatrix_eq]
    split_ifs with hl
    · subst hl; simp [mutateExchangeMatrix_apply_col]
    · rw [← exchangeMap_mutate_col _ _ hl]
      simp only [exchangeMap_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        exchangeNeg_apply_self, Pi.single_eq_same]
      ring
  funext m
  have hflip : ((n' i : ℕ) : ℤ) = L n - n i := by
    rw [hn', flipDegree_apply_self, Nat.cast_sub hn]
  simp only [exchangeMap_def, seriesExponent, Matrix.mulVec, dotProduct, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have e1 : ∑ l, S'.B m l * (n' l : ℤ) = -S.B m i * n' i + ∑ l ∈ univ.erase i,
      (S.B m l + max (S.B i l) 0 * S.B m i +
        S.B i l * (S.exchangeNeg i m - Pi.single (M := fun _ => ℤ) (i : ι) 1 m)) * n l := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hcol, if_pos rfl]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hcol, if_neg (Finset.mem_erase.1 hl).1, hn',
      flipDegree_apply_of_ne i L n (Finset.mem_erase.1 hl).1]
    simp only [exchangeMap_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      B_self, mul_zero, add_zero]
  rw [e1, hflip, hLn, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (univ : Finset ex) (fun l => S.B m l * (n l : ℤ)) (Finset.mem_univ i),
    ← Finset.add_sum_erase (univ : Finset ex) (fun l => S.B i l * (n l : ℤ)) (Finset.mem_univ i)]
  simp only [B_self, max_self, zero_mul, zero_add, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, mul_right_comm _ (S.B m i), mul_right_comm _ (S.exchangeNeg i m - _)]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

lemma exchangeMap_involutive (S : QuantumSeed v F ex) (i : ex) (x : ι → ℤ) :
    S.exchangeMap i (S.exchangeMap i x) = x := by
  funext m
  simp only [exchangeMap_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    exchangeNeg_apply_self, Pi.single_eq_same]
  ring

/-- Pairing with an exponent moved by the exchange map. -/
theorem IsMutationAt.seriesPairing_flipDegree (h : IsMutationAt i S S') {n : ex →₀ ℕ}
    (hn : n ∈ boundedDegrees i (S.B i)) (x : ι → ℤ) :
    seriesPairing S'.B S'.Λ (flipDegree i (axisBound (S.B i)) n)
        (S.exchangeMap i x) =
      seriesPairing S.B S.Λ n x := by
  have hΛ : S'.Λ = S.mutatedMatrix i := by rw [h.eq_mutate]; rfl
  rw [seriesPairing, seriesPairing, hΛ, dotProduct_mutatedMatrix_mulVec,
    h.seriesExponent_flipDegree hn, exchangeMap_involutive, exchangeMap_involutive]
  rfl

/-- The flip of degrees respects the pairings of a seed and of its mutation. -/
theorem IsMutationAt.isDegreeInvolution (h : IsMutationAt i S S') :
    IsDegreeInvolution S.B S.Λ S'.B S'.Λ
      (boundedDegrees i (S.B i))
      (flipDegree i (axisBound (S.B i))) where
  mem n hn := by
    rw [mem_boundedDegrees, flipDegree_apply_self,
      axisBound_flipDegree i (S.B_self i)]
    omega
  involutive n hn := by
    rw [mem_boundedDegrees] at hn
    ext j
    by_cases hj : j = i
    · subst hj
      rw [flipDegree_apply_self, flipDegree_apply_self,
        axisBound_flipDegree j (S.B_self j)]
      omega
    · rw [flipDegree_apply_of_ne i _ _ hj, flipDegree_apply_of_ne i _ _ hj]
  map_add p hp q hq := by
    rw [mem_boundedDegrees] at hp hq
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [Finsupp.add_apply, flipDegree_apply_self, map_add]
      omega
    · simp only [Finsupp.add_apply, flipDegree_apply_of_ne i _ _ hj]
  map_pairing p hp q hq := by
    rw [h.seriesExponent_flipDegree hq, h.seriesPairing_flipDegree hp]

/-- Mutation keeps the compatibility coefficients. -/
lemma IsMutationAt.compatibility_diag (h : IsMutationAt i S S') (l : ex) :
    (S'.Λ * S'.B) l l = (S.Λ * S.B) l l := by
  have key : ∀ (M : Matrix ι ι ℤ) (C : Matrix ι ex ℤ),
      (M * C) (l : ι) l = Pi.single (l : ι) 1 ⬝ᵥ (M *ᵥ fun m => C m l) := fun M C => by
    simp only [single_dotProduct, one_mul]; rfl
  have hΛ : S'.Λ = S.mutatedMatrix i := by rw [h.eq_mutate]; rfl
  rw [key, key, hΛ, h.exchangeMatrix_eq, dotProduct_mutatedMatrix_mulVec]
  change _ = S.pairing _ _
  by_cases hl : l = i
  · subst hl
    rw [show (fun m => mutateExchangeMatrix S.B l m l) = -fun m => S.B m l by
        ext m; simp [mutateExchangeMatrix_apply_col],
      exchangeMap_of_eq_zero (γ := -fun m => S.B m l) _ _ (by simp), exchangeMap_single,
      pairing_neg_right, pairing_col, pairing_col, exchangeNeg_apply_self, Pi.single_eq_same]
    ring
  · have hli : (l : ι) ≠ i := fun e => hl (Subtype.ext e)
    rw [exchangeMap_mutate_col _ _ hl, exchangeMap_of_eq_zero _ _ (Pi.single_eq_of_ne hli.symm 1),
      pairing_add_right, pairing_smul_right, pairing_col, pairing_col,
      Pi.single_eq_of_ne hli.symm]
    ring

/-- The incoming walls correspond where the `i`-th entry of the exponent is not positive. -/
theorem IsMutationAt.incomingLog_flipDegree (h : IsMutationAt i S S') {n : ex →₀ ℕ}
    (hn : n ∈ boundedDegrees i (S.B i))
    (hd : offAxisDegree i n ≠ 0) (hs : seriesExponent S.B n i ≤ 0) :
    incomingLog S'.B S'.Λ (flipDegree i (axisBound (S.B i)) n) =
      incomingLog S.B S.Λ n := by
  classical
  set L : (ex →₀ ℕ) →+ ℕ := axisBound (S.B i)
  have hne : ∀ j : ex, n = Finsupp.single j (n j) → j ≠ i := fun j hj hji => by
    subst hji
    exact hd ((offAxisDegree_eq_zero j).2 hj)
  have hfix : ∀ j : ex, n = Finsupp.single j (n j) → flipDegree i L n = n := fun j hj => by
    have hji := hne j hj
    have hi0 : n i = 0 := by rw [hj]; simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
    have hBj : S.B i j * (n j : ℤ) ≤ 0 := by
      have e : seriesExponent S.B n i = S.B i j * (n j : ℤ) := by
        conv_lhs => rw [hj]
        simp [seriesExponent, Matrix.mulVec, dotProduct, Finsupp.single_apply,
          apply_ite Nat.cast]
      linarith
    have hL : L n = 0 := by
      rw [hj, show L = axisBound (S.B i) from rfl, axisBound_single]
      rcases Nat.eq_zero_or_pos (n j) with h0 | h0
      · simp [h0]
      · have : S.B i j ≤ 0 := by nlinarith
        simp [Int.toNat_of_nonpos this]
    ext l
    by_cases hl : l = i
    · subst hl; simp [flipDegree_apply_self, hL, hi0]
    · rw [flipDegree_apply_of_ne i L n hl]
  by_cases hsingle : ∃ j : ex, n = Finsupp.single j (n j)
  · obtain ⟨j, hj⟩ := hsingle
    rw [hfix j hj]
    have hdiag : ∀ l : ex, (S'.Λ * S'.B) l l = (S.Λ * S.B) l l := h.compatibility_diag
    simp only [incomingLog, hdiag]
    exact Finset.sum_congr rfl fun l _ => by congr
  · have hsingle' : ¬∃ j : ex, flipDegree i L n = Finsupp.single j (flipDegree i L n j) := by
      rintro ⟨j, hj⟩
      refine hsingle ⟨j, ?_⟩
      have hji : j ≠ i := fun e => by
        subst e
        exact hd ((offAxisDegree_flipDegree j L n).symm.trans ((offAxisDegree_eq_zero j).2 hj))
      have hoff : ∀ l, l ≠ j → l ≠ i → n l = 0 := fun l hl hli => by
        rw [← flipDegree_apply_of_ne i L n hli, hj, Finsupp.single_eq_of_ne hl]
      have hLi : L n = n i := by
        have : flipDegree i L n i = 0 := by rw [hj, Finsupp.single_eq_of_ne (Ne.symm hji)]
        rw [flipDegree_apply_self] at this
        have : n i ≤ L n := hn
        omega
      have hLj : L n = (S.B i j).toNat * n j := by
        refine (Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)).trans rfl
        by_cases hli : l = i
        · subst hli; simp
        · simp [hoff l hl hli]
      have e : seriesExponent S.B n i = S.B i j * (n j : ℤ) := by
        simp only [seriesExponent, Matrix.mulVec, dotProduct]
        refine (Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)).trans rfl
        by_cases hli : l = i
        · subst hli; simp
        · simp [hoff l hl hli]
      ext l
      by_cases hl : l = j
      · subst hl; simp
      by_cases hli : l = i
      · subst hli
        rw [Finsupp.single_eq_of_ne hl, ← hLi, hLj]
        rcases Nat.eq_zero_or_pos (n j) with h0 | h0
        · simp [h0]
        · have : S.B l j ≤ 0 := by nlinarith
          simp [Int.toNat_of_nonpos this]
      · rw [Finsupp.single_eq_of_ne hl, hoff l hl hli]
    exact (Finset.sum_eq_zero fun j _ => if_neg fun e => hsingle' ⟨j, e⟩).trans
      (Finset.sum_eq_zero fun j _ => if_neg fun e => hsingle ⟨j, e⟩).symm

end Canon.QuantumSeed
