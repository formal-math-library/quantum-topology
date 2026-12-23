import Canon.Lemmas.QuantumGroup.Sl2RMatrix.TensorPowerRel
import Canon.VolumeConjecture.Proofs.Counterexample.Word

/-!
# Doubled strands as sites of the tensor square

A braid word with every strand doubled acts on a tensor power of the Weyl module as the word acts
on the tensor power of the tensor square of the Weyl module, with the coproducts of `E` and `F`.

## Main definitions

* `ConjectureProofs.VolumeConjecture.Cable.pairUp`: a labelling of pairs as a labelling of
  twice as many sites.
* `ConjectureProofs.VolumeConjecture.Cable.dblWord`: a braid word with every strand doubled.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.repWord_dblWord`: the doubled word is the word on
  the tensor square.
-/

open QuantumGroup QuantumGroup.Sl2RMatrix QuantumGroup.Sl2Weight SiteMatrix ColoredJones

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

variable {𝕜 : Type*} [Field 𝕜] {m : ℕ}

/-- The site number `2 i + r` of the member `r` of the `i`-th pair. -/
def site (i : Fin m) (r : Fin 2) : Fin (m * 2) :=
  finProdFinEquiv (i, r)

/-- The value of a site number. -/
theorem site_val (i : Fin m) (r : Fin 2) : (site i r : ℕ) = r + 2 * i :=
  rfl

/-- Different members of pairs have different site numbers. -/
theorem site_ne {i j : Fin m} {r r' : Fin 2} (h : i ≠ j ∨ r ≠ r') : site i r ≠ site j r' := by
  intro he
  have := finProdFinEquiv.injective he
  rw [Prod.mk.injEq] at this
  tauto

/-- Two sites of a letter of the doubled word. -/
theorem strand_site {m : ℕ} (i : Fin (m - 1)) :
    (∀ h, strand (⟨2 * i + 1, h⟩ : Fin (m * 2 - 1)) = site (strand i) 1 ∧
      strandSucc (⟨2 * i + 1, h⟩ : Fin (m * 2 - 1)) = site (strandSucc i) 0) ∧
    (∀ h, strand (⟨2 * i, h⟩ : Fin (m * 2 - 1)) = site (strand i) 0 ∧
      strandSucc (⟨2 * i, h⟩ : Fin (m * 2 - 1)) = site (strand i) 1) ∧
    ∀ h, strand (⟨2 * i + 2, h⟩ : Fin (m * 2 - 1)) = site (strandSucc i) 0 ∧
      strandSucc (⟨2 * i + 2, h⟩ : Fin (m * 2 - 1)) = site (strandSucc i) 1 := by
  simp only [Fin.ext_iff, site_val, strand, strandSucc, Fin.val_zero, Fin.val_one]
  omega

/-- The word on twice as many strands that doubles one letter. -/
def dblLetter (m : ℕ) (x : Fin (m - 1) × Bool) : List (Fin (m * 2 - 1) × Bool) :=
  if x.2 then
    [(⟨2 * x.1 + 1, by omega⟩, true), (⟨2 * x.1, by omega⟩, true),
      (⟨2 * x.1 + 2, by omega⟩, true), (⟨2 * x.1 + 1, by omega⟩, true)]
  else
    [(⟨2 * x.1 + 1, by omega⟩, false), (⟨2 * x.1 + 2, by omega⟩, false),
      (⟨2 * x.1, by omega⟩, false), (⟨2 * x.1 + 1, by omega⟩, false)]

/-- A braid word with every strand doubled. -/
def dblWord (m : ℕ) (w : List (Fin (m - 1) × Bool)) : List (Fin (m * 2 - 1) × Bool) :=
  w.flatMap (dblLetter m)

variable (m) (V : Type*)

/-- A labelling of pairs of sites as a labelling of twice as many sites. -/
def pairUp : (Fin m → Fin 2 → V) ≃ (Fin (m * 2) → V) :=
  (Equiv.curry (Fin m) (Fin 2) V).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl V))

variable {m V}

/-- The label of a member of a pair. -/
theorem pairUp_site (α : Fin m → Fin 2 → V) (i : Fin m) (r : Fin 2) :
    pairUp m V α (site i r) = α i r := by
  simp [pairUp, site, Equiv.arrowCongr]

variable [Fintype V] [DecidableEq V]

/-- An operator on twice as many sites as an operator on pairs of sites. -/
def doubleOp :
    Matrix (Fin (m * 2) → V) (Fin (m * 2) → V) 𝕜 ≃ₐ[𝕜]
      Matrix (Fin m → Fin 2 → V) (Fin m → Fin 2 → V) 𝕜 :=
  Matrix.reindexAlgEquiv 𝕜 𝕜 (pairUp m V).symm

/-- Entries of an operator on pairs of sites. -/
theorem doubleOp_apply (A : Matrix (Fin (m * 2) → V) (Fin (m * 2) → V) 𝕜)
    (β α : Fin m → Fin 2 → V) : doubleOp A β α = A (pairUp m V β) (pairUp m V α) :=
  rfl

/-- An operator at one member of a pair is an operator at that pair. -/
theorem doubleOp_single (i : Fin m) (r : Fin 2) (X : Matrix V V 𝕜) :
    doubleOp (single (site i r) X) = single i (single r X) := by
  ext β α
  rw [doubleOp_apply, single_apply, single_apply, single_apply, pairUp_site, pairUp_site]
  have h : (∀ l, l ≠ site i r → pairUp m V β l = pairUp m V α l) ↔
      (∀ l, l ≠ i → β l = α l) ∧ ∀ r', r' ≠ r → β i r' = α i r' := by
    constructor
    · refine fun h => ⟨fun l hl => funext fun r' => ?_, fun r' hr => ?_⟩
      · simpa [pairUp_site] using h _ (site_ne (r := r') (r' := r) (Or.inl hl))
      · simpa [pairUp_site] using h _ (site_ne (i := i) (Or.inr hr))
    · intro h l hl
      obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective l
      change pairUp m V β (site a b) = pairUp m V α (site a b)
      rw [pairUp_site, pairUp_site]
      by_cases ha : a = i
      · subst ha
        exact h.2 b fun hb => hl (by rw [hb]; rfl)
      · rw [h.1 a ha]
  by_cases h1 : ∀ l, l ≠ i → β l = α l
  · by_cases h2 : ∀ r', r' ≠ r → β i r' = α i r'
    · rw [if_pos (h.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]
    · rw [if_neg fun hh => h2 (h.1 hh).2, if_pos h1, if_neg h2]
  · rw [if_neg fun hh => h1 (h.1 hh).1, if_neg h1]

/-- An exchange of two pairs, member by member, is an exchange of pairs of sites. -/
theorem doubleOp_permRows (i j : Fin m) (A : Matrix (Fin (m * 2) → V) (Fin (m * 2) → V) 𝕜) :
    doubleOp (permRows (Equiv.swap (site i 0) (site j 0) * Equiv.swap (site i 1) (site j 1)) A) =
      permRows (Equiv.swap i j) (doubleOp A) := by
  ext β α
  rw [doubleOp_apply, permRows_apply, permRows_apply, doubleOp_apply]
  congr 1
  funext l
  obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective l
  change pairUp m V β _ = pairUp m V (β ∘ Equiv.swap i j) (site a r)
  rw [pairUp_site]
  have hσ : ∀ r₀ r₁ : Fin 2, Equiv.swap (site i r₀) (site j r₀) (site a r₁) =
      if r₁ = r₀ then site (Equiv.swap i j a) r₁ else site a r₁ := by
    intro r₀ r₁
    by_cases hr : r₁ = r₀
    · subst hr
      rw [if_pos rfl]
      by_cases hai : a = i
      · subst hai
        rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      by_cases haj : a = j
      · subst haj
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne hai haj,
        Equiv.swap_apply_of_ne_of_ne (site_ne (Or.inl hai)) (site_ne (Or.inl haj))]
    · rw [if_neg hr,
        Equiv.swap_apply_of_ne_of_ne (site_ne (Or.inr hr)) (site_ne (Or.inr hr))]
  have hperm : (Equiv.swap (site i 0) (site j 0) * Equiv.swap (site i 1) (site j 1))
      (finProdFinEquiv (a, r)) = site (Equiv.swap i j a) r := by
    rw [Equiv.Perm.mul_apply]
    change Equiv.swap _ _ (Equiv.swap _ _ (site a r)) = _
    fin_cases r
    · simp [hσ]
    · simp only [hσ, Fin.mk_one, if_pos]
      by_cases hai : a = i
      · subst hai
        rw [Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne (site_ne (Or.inr (by decide)))
          (site_ne (Or.inr (by decide)))
      by_cases haj : a = j
      · subst haj
        rw [Equiv.swap_apply_right]
        exact Equiv.swap_apply_of_ne_of_ne (site_ne (Or.inr (by decide)))
          (site_ne (Or.inr (by decide)))
      rw [Equiv.swap_apply_of_ne_of_ne hai haj]
      exact Equiv.swap_apply_of_ne_of_ne (site_ne (Or.inr (by decide)))
        (site_ne (Or.inr (by decide)))
  rw [hperm, pairUp_site]
  rfl

section Square

variable {n : ℕ} {u s : 𝕜ˣ} {d : 𝕜}

/-- The coproduct of `E` on the tensor square. -/
theorem eAll_two (v : 𝕜ˣ) :
    eAll v n 2 = single 0 (Sl2Weyl.E v n) + single 0 (Sl2Weyl.K v n) * single 1 (Sl2Weyl.E v n)
      := by
  have h0 : (Finset.Iio (0 : Fin 2)) = ∅ := by decide
  have h1 : (Finset.Iio (1 : Fin 2)) = insert 0 ∅ := by decide
  rw [eAll, Fin.sum_univ_two, h0, h1, kSet_empty, one_mul,
    kSet_insert v n (Finset.notMem_empty _), kSet_empty, mul_one]

/-- The coproduct of `F` on the tensor square. -/
theorem fAll_two (v : 𝕜ˣ) :
    fAll v n 2 =
      single 0 (Sl2Weyl.F v n) * single 1 (Sl2Weyl.Kinv v n) + single 1 (Sl2Weyl.F v n) := by
  have h0 : (Finset.Ioi (0 : Fin 2)) = insert 1 ∅ := by decide
  have h1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  rw [fAll, Fin.sum_univ_two, h0, h1, kSet_empty, mul_one,
    kSet_insert v⁻¹ n (Finset.notMem_empty _), kSet_empty, mul_one, K_inv]

/-- The weights of the tensor square lie between `-2 n` and `2 n`. -/
theorem abs_weight_two_le (α : Fin 2 → Fin (n + 1)) : |weight n 2 α| ≤ ((2 * n : ℕ) : ℤ) := by
  rw [weight, Fin.sum_univ_two, abs_le]
  have := (α 0).isLt
  have := (α 1).isLt
  omega

/-- The four braidings of two doubled strands are the braiding of the two pairs. -/
theorem doubleOp_braidings (hs : s ^ 2 = u) (hu : ∀ a : ℤ, u ^ a = 1 → a = 0)
    (hd : d * ((u : 𝕜) - ((u⁻¹ : 𝕜ˣ) : 𝕜)) = 1) (hfac : ∀ r, qFactorial u r ≠ 0) {i j : Fin m}
    (hij : i ≠ j) :
    doubleOp
        (repBraiding u s (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) (2 * n) (site i 1) (site j 0) *
          repBraiding u s (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) (2 * n) (site i 0)
            (site i 1) *
          repBraiding u s (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) (2 * n) (site j 0)
            (site j 1) *
          repBraiding u s (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) (2 * n) (site i 1)
            (site j 0)) =
      repBraiding u s (weight n 2) (eAll u n 2) (fAll u n 2) (2 * n) i j := by
  have hab : site i (0 : Fin 2) ≠ site i 1 := site_ne (Or.inr (by decide))
  have hcd : site j (0 : Fin 2) ≠ site j 1 := site_ne (Or.inr (by decide))
  have hne : ∀ r r' : Fin 2, site i r ≠ site j r' := fun r r' => site_ne (Or.inl hij)
  have hW := isRep_weyl (u := u) n hd hu
  have h2 : IsRep u d (weight n 2) (eAll u n 2) (fAll u n 2) := isRep_eAll_fAll u n 2 hd hu
  have hK : kMat u (weylWt n) = Sl2Weyl.K u n := rfl
  have hKi : kMat u⁻¹ (weylWt n) = Sl2Weyl.Kinv u n := K_inv u n
  have hgen : ∀ (l : Fin m),
      doubleOp (singleHom (site l 0) (Sl2Weyl.E u n) +
        singleHom (site l 0) (Sl2Weyl.K u n) * singleHom (site l 1) (Sl2Weyl.E u n)) =
        singleHom l (eAll u n 2) ∧
      doubleOp (singleHom (site l 1) (Sl2Weyl.F u n) +
        singleHom (site l 0) (Sl2Weyl.F u n) * singleHom (site l 1) (Sl2Weyl.Kinv u n)) =
        singleHom l (fAll u n 2) := by
    intro l
    simp only [singleHom_apply, map_add, map_mul, doubleOp_single, eAll_two, fAll_two,
      ← single_mul, ← single_add]
    exact ⟨trivial, congrArg _ (add_comm _ _)⟩
  have hE : (singleHom (site i 0) (Sl2Weyl.E u n) +
      singleHom (site i 0) (Sl2Weyl.K u n) * singleHom (site i 1) (Sl2Weyl.E u n)) ^
        (2 * n + 1) = 0 := by
    refine (doubleOp (𝕜 := 𝕜) (m := m) (V := Fin (n + 1))).injective ?_
    rw [map_pow, (hgen i).1, ← map_pow, E_pow_eq_zero h2 abs_weight_two_le, map_zero, map_zero]
  have hF : Sl2Weyl.F u n ^ (2 * n + 1) = 0 :=
    F_pow_eq_zero hW fun a => (abs_weylWt_le n a).trans (by push_cast; omega)
  rw [four_braidings hab (hne 0 0) (hne 0 1) (hne 1 0) (hne 1 1) hcd, doubleOp_permRows]
  unfold repBraiding
  congr 1
  rw [mul_assoc (repR u s (weylWt n) _ _ _ (site i 0) (site j 1)),
    (repR_commute hW hs hab (hne 0 1) (hne 1 0).symm hcd).eq, ← mul_assoc, mul_assoc]
  unfold repR
  rw [four_rmat hW.rel (fun a b h x y => single_commute h x y) (cartanRel_repTwist hW hs)
    (coeff_mul_coeff u hfac) hF hab (hne 0 0) (hne 0 1) (hne 1 0) (hne 1 1) hcd
    (by rw [hK]; exact hE), hK, hKi, map_mul, map_sum]
  unfold rmat theta
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, map_mul, map_pow, map_pow, (hgen i).1, (hgen j).2]
  · ext β α
    rw [doubleOp_apply]
    simp only [repTwist, Matrix.diagonal_mul_diagonal]
    by_cases h : β = α
    · subst h
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      simp only [pairUp_site]
      rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, ← zpow_add,
        weight, weight, Fin.sum_univ_two, Fin.sum_univ_two, weylWt, weylWt, weylWt, weylWt]
      congr 2
      ring
    · rw [Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ fun he => h ((pairUp m (Fin (n + 1))).injective he)]

/-- The operator of a doubled word is the operator of the word on the tensor square. -/
theorem repWord_dblWord (hs : s ^ 2 = u) (hu : ∀ a : ℤ, u ^ a = 1 → a = 0)
    (hd : d * ((u : 𝕜) - ((u⁻¹ : 𝕜ˣ) : 𝕜)) = 1) (hfac : ∀ r, qFactorial u r ≠ 0)
    (w : List (Fin (m - 1) × Bool)) :
    doubleOp (repWord u s (2 * n) (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) (m * 2)
        (dblWord m w)) =
      repWord u s (2 * n) (weight n 2) (eAll u n 2) (fAll u n 2) m w := by
  have hU : ∀ a b : Fin (m * 2), a ≠ b → IsUnit
      (repBraiding u s (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) (2 * n) a b).det :=
    fun a b hab => isUnit_det_repBraiding_weyl n hs hfac (by omega) hab
  induction w with
  | nil => simp [dblWord, repWord]
  | cons x w ih =>
    rw [dblWord, List.flatMap_cons, ← dblWord, repWord, List.map_append, List.prod_append,
      map_mul, ← repWord, ← repWord, ih]
    conv_rhs => rw [repWord, List.map_cons, List.prod_cons, ← repWord]
    congr 1
    obtain ⟨i, b⟩ := x
    obtain ⟨h1, h0, h2⟩ := strand_site i
    have key := doubleOp_braidings (n := n) hs hu hd hfac (strand_ne_strandSucc i)
    cases b with
    | true =>
      simp only [dblLetter, if_true, repWord, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, repLetter, (h1 _).1, (h1 _).2, (h0 _).1, (h0 _).2, (h2 _).1,
        (h2 _).2, ← mul_assoc]
      exact key
    | false =>
      simp only [dblLetter, if_false, Bool.false_eq_true, repWord, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, repLetter, (h1 _).1, (h1 _).2, (h0 _).1,
        (h0 _).2, (h2 _).1, (h2 _).2]
      refine (Matrix.inv_eq_left_inv ?_).symm
      rw [← key, ← map_mul]
      conv_lhs => rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev]
      rw [Matrix.nonsing_inv_mul, map_one]
      simp only [Matrix.det_mul]
      exact ((((hU _ _ (site_ne (Or.inl (strand_ne_strandSucc i)))).mul
        (hU _ _ (site_ne (Or.inr (by decide))))).mul
          (hU _ _ (site_ne (Or.inr (by decide))))).mul
            (hU _ _ (site_ne (Or.inl (strand_ne_strandSucc i)))))

end Square

end ConjectureProofs.VolumeConjecture.Cable
