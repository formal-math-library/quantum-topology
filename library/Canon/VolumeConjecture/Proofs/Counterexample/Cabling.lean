import Canon.Lemmas.ColoredJones.BraidingValues
import Canon.VolumeConjecture.Proofs.Counterexample.Fusion

/-!
# The coloured Jones polynomial of a two-strand cable

The quantum trace of a braid word whose closure is a knot, with every strand doubled and one more
crossing between the first two strands, is a combination of the quantum traces of the word for
the colours `1, 3, …, 2 n + 1`.

## Main definitions

* `ConjectureProofs.VolumeConjecture.Cable.cableWord`: the word of the cable.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.map_framed_cableWord`: the cabling formula over a
  field.
-/

open QuantumGroup QuantumGroup.Sl2RMatrix QuantumGroup.Sl2Weight SiteMatrix ColoredJones
  LaurentPolynomial

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

/-- A braid word with every strand doubled, after one more crossing between the first two
strands. -/
def cableWord (m : ℕ) [NeZero m] (w : List (Fin (m - 1) × Bool)) :
    List (Fin (m * 2 - 1) × Bool) :=
  (⟨0, by have := NeZero.pos m; omega⟩, true) :: dblWord m w

variable {𝕜 : Type*} [Field 𝕜] {u s : 𝕜ˣ} {d : 𝕜} {φ : LaurentPolynomial ℤ →+* 𝕜}

section Trace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Type*} [Fintype I] [DecidableEq I]

/-- The weight `s ^ (-2 w)` of a labelling of total weight `w`, as a diagonal matrix. -/
def traceWeight (s : 𝕜ˣ) (wt : I → ℤ) : Matrix (ι → I) (ι → I) 𝕜 :=
  Matrix.diagonal fun α => ((s ^ (-(2 * ∑ l, wt (α l))) : 𝕜ˣ) : 𝕜)

/-- The trace weights pass through a tensor product of intertwiners. -/
theorem traceWeight_mul_kron {J : Type*} [Fintype J] [DecidableEq J] {wJ : J → ℤ}
    {EJ FJ : Matrix J J 𝕜} {wI : I → ℤ} {EI FI : Matrix I I 𝕜} {f : ι → Matrix J I 𝕜}
    (h : ∀ l, Intertwines wJ EJ FJ wI EI FI (f l)) :
    (traceWeight s wJ : Matrix (ι → J) (ι → J) 𝕜) * kron f =
      kron f * (traceWeight s wI : Matrix (ι → I) (ι → I) 𝕜) := by
  ext β α
  rw [traceWeight, traceWeight, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : kron f β α = 0
  · rw [h0, mul_zero, zero_mul]
  · rw [Finset.sum_congr rfl fun l _ => (h l).wt _ _ fun hz =>
      h0 (Finset.prod_eq_zero (Finset.mem_univ l) hz), mul_comm]

omit [DecidableEq ι] [Fintype I] in
/-- Identity matrices tensor to the identity matrix. -/
theorem kron_one : kron (fun _ : ι => (1 : Matrix I I 𝕜)) = 1 := by
  ext β α
  rw [kron_apply]
  by_cases h : β = α
  · subst h
    simp
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (Matrix.one_apply_ne hl)

end Trace

/-- The framed coloured Jones polynomial over a field is the weighted trace of the word on the
Weyl module. -/
theorem map_framed (hφ : φ (T 1) = s) (hs : s ^ 2 = u) (hfac : ∀ r, qFactorial u r ≠ 0) {n M : ℕ}
    (hM : n ≤ M) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    φ (framed (n + 1) m w) = Matrix.trace
      (repWord u s M (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) m w *
        traceWeight s (weylWt n)) := by
  rw [framed, map_sum, ← map_braidMatrix_eq_repWord n hφ hs hfac hM]
  simp only [Matrix.trace, Matrix.diag_apply, traceWeight, Matrix.mul_diagonal, Matrix.map_apply,
    map_mul, map_T φ hφ]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 3
  simp only [weylWt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring

/-- The crossing between the two members of a pair is the braiding of that pair. -/
theorem doubleOp_braiding {m n : ℕ} (i : Fin m) (c : 𝕜) :
    doubleOp (c • braiding u n (site i 0) (site i 1)) =
      single i (c • braiding u n (0 : Fin 2) 1) := by
  ext β α
  rw [doubleOp_apply, Matrix.smul_apply, single_apply, Matrix.smul_apply,
    braiding_apply u n (site_ne (Or.inr (by decide))), braiding_apply u n (by decide)]
  simp only [pairUp_site]
  by_cases h : ∀ l, l ≠ i → β l = α l
  · rw [if_pos h, if_pos, if_pos fun l h0 h1 => by fin_cases l <;> simp at h0 h1]
    intro l h0 h1
    obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective l
    change pairUp m _ β (site a r) = pairUp m _ α (site a r)
    rw [pairUp_site, pairUp_site]
    by_cases ha : a = i
    · subst ha
      fin_cases r
      · exact absurd rfl h0
      · exact absurd rfl h1
    · rw [h a ha]
  · rw [if_neg h, if_neg fun h' => h fun l hl => funext fun r => ?_, smul_zero]
    simpa [pairUp_site] using h' (site l r) (site_ne (Or.inl hl)) (site_ne (Or.inl hl))

/-- The projection to the summand of highest weight `2 k`. -/
def summandProj (n : ℕ) (k : Fin (n + 1)) : Matrix (Summands n) (Summands n) 𝕜 :=
  Matrix.diagonal fun a => if a.1 = k then 1 else 0

/-- The inclusion of the Weyl module of highest weight `2 k`. -/
def summandIncl (n : ℕ) (k : Fin (n + 1)) :
    Matrix (Summands n) (Fin (2 * (k : ℕ) + 1)) 𝕜 :=
  Matrix.of fun a x => if a = ⟨k, x⟩ then 1 else 0

/-- The projections intertwine the sum of the Weyl modules with itself. -/
theorem intertwines_summandProj (n : ℕ) (k : Fin (n + 1)) :
    Intertwines (sumWt n) (sumOpE u n) (sumOpF u n) (sumWt n) (sumOpE u n) (sumOpF u n)
      (summandProj n k : Matrix (Summands n) (Summands n) 𝕜) := by
  have h : ∀ X : (j : Fin (n + 1)) → Matrix (Fin (2 * (j : ℕ) + 1)) (Fin (2 * (j : ℕ) + 1)) 𝕜,
      Matrix.blockDiagonal' X * summandProj n k = summandProj n k * Matrix.blockDiagonal' X := by
    intro X
    ext ⟨j, x⟩ ⟨j', y⟩
    rw [summandProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hj : j = j'
    · subst hj
      exact mul_comm _ _
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj, mul_zero, zero_mul]
  refine ⟨fun b a hba => ?_, h _, h _⟩
  by_contra hne
  exact hba (Matrix.diagonal_apply_ne _ fun hab => hne (by rw [hab]))

/-- The inclusions are intertwiners. -/
theorem intertwines_summandIncl (n : ℕ) (k : Fin (n + 1)) :
    Intertwines (sumWt n) (sumOpE u n) (sumOpF u n) (weylWt (2 * (k : ℕ)))
      (Sl2Weyl.E u (2 * (k : ℕ))) (Sl2Weyl.F u (2 * (k : ℕ)))
      (summandIncl n k : Matrix (Summands n) (Fin (2 * (k : ℕ) + 1)) 𝕜) := by
  have h : ∀ X : (j : Fin (n + 1)) → Matrix (Fin (2 * (j : ℕ) + 1)) (Fin (2 * (j : ℕ) + 1)) 𝕜,
      Matrix.blockDiagonal' X * (summandIncl n k : Matrix (Summands n) (Fin (2 * (k : ℕ) + 1)) 𝕜) =
        (summandIncl n k : Matrix (Summands n) (Fin (2 * (k : ℕ) + 1)) 𝕜) * X k := by
    intro X
    ext ⟨j, x⟩ y
    simp only [Matrix.mul_apply, summandIncl, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, one_mul, zero_mul]
    by_cases hj : j = k
    · subst hj
      rw [Matrix.blockDiagonal'_apply_eq, Finset.sum_eq_single x]
      · rw [if_pos rfl]
      · intro z _ hz
        exact if_neg fun he : (⟨j, x⟩ : Summands n) = ⟨j, z⟩ =>
          hz (eq_of_heq (Sigma.mk.inj he).2).symm
      · exact fun hx => absurd (Finset.mem_univ _) hx
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj]
      exact (Finset.sum_eq_zero fun z _ =>
        if_neg fun he : (⟨j, x⟩ : Summands n) = ⟨k, z⟩ => hj (Sigma.mk.inj he).1).symm
  refine ⟨fun b a hba => ?_, h _, h _⟩
  by_contra hne
  refine hba (if_neg fun hab => hne ?_)
  rw [hab]
  rfl

/-- **The cabling formula.** If every colouring of the strands that a word preserves is constant,
the quantum trace of the cable of the word is the combination of the quantum traces of the word
for the colours `1, 3, …, 2 n + 1` with the eigenvalues of the braiding as coefficients. -/
theorem map_framed_cableWord (hφ : φ (T 1) = s) (hs : s ^ 2 = u)
    (hu : ∀ a : ℤ, u ^ a = 1 → a = 0) (hd : d * ((u : 𝕜) - ((u⁻¹ : 𝕜ˣ) : 𝕜)) = 1) (n m : ℕ)
    [NeZero m] (w : List (Fin (m - 1) × Bool))
    (hw : ∀ c : Fin m → Fin (n + 1), (∀ l, c (Braid.strandPerm w l) = c l) → ∀ l, c l = c 0) :
    φ (framed (n + 1) (m * 2) (cableWord m w)) =
      ∑ k : Fin (n + 1), theta s n k * φ (framed (2 * (k : ℕ) + 1) m w) := by
  have h : IsRep u d (weight n 2) (eAll u n 2) (fAll u n 2) := isRep_eAll_fAll u n 2 hd hu
  have hfac : ∀ r, qFactorial u r ≠ 0 := h.qFactorial_ne_zero
  obtain ⟨G, hG1, hG2⟩ := exists_fusion_inverse h
  set Φ : Matrix (Fin m → Fin 2 → Fin (n + 1)) (Fin m → Summands n) 𝕜 :=
    kron fun _ : Fin m => fusion u n
  set Γ : Matrix (Fin m → Summands n) (Fin m → Fin 2 → Fin (n + 1)) 𝕜 :=
    kron fun _ : Fin m => G
  have hΦΓ : Φ * Γ = 1 := by simp only [Φ, Γ, kron_mul, hG1, kron_one]
  have hΓΦ : Γ * Φ = 1 := by simp only [Φ, Γ, kron_mul, hG2, kron_one]
  have hint : ∀ _ : Fin m, Intertwines (weight n 2) (eAll u n 2) (fAll u n 2) (sumWt n)
      (sumOpE u n) (sumOpF u n) (fusion u n) := fun _ => intertwines_fusion h
  have hU2 : ∀ i j : Fin m, i ≠ j → IsUnit
      (repBraiding u s (weight n 2) (eAll u n 2) (fAll u n 2) (2 * n) i j).det := by
    intro i j hij
    rw [← doubleOp_braidings hs hu hd hfac hij, ← Matrix.isUnit_iff_isUnit_det]
    refine IsUnit.map _ ((Matrix.isUnit_iff_isUnit_det _).2 ?_)
    simp only [Matrix.det_mul]
    have hB : ∀ a b : Fin (m * 2), a ≠ b → IsUnit
        (repBraiding u s (weylWt n) (Sl2Weyl.E u n) (Sl2Weyl.F u n) (2 * n) a b).det :=
      fun a b hab => isUnit_det_repBraiding_weyl n hs hfac (by omega) hab
    exact (((hB _ _ (site_ne (Or.inl hij))).mul (hB _ _ (site_ne (Or.inr (by decide))))).mul
      (hB _ _ (site_ne (Or.inr (by decide))))).mul (hB _ _ (site_ne (Or.inl hij)))
  have hUs : ∀ i j : Fin m, i ≠ j → IsUnit
      (repBraiding u s (sumWt n) (sumOpE u n) (sumOpF u n) (2 * n) i j).det := by
    intro i j hij
    refine Matrix.isUnit_det_of_left_inverse (B := Γ *
      (repBraiding u s (weight n 2) (eAll u n 2) (fAll u n 2) (2 * n) i j)⁻¹ * Φ) ?_
    rw [Matrix.mul_assoc, ← repBraiding_mul_kron u s (2 * n) hint i j, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ Φ, Matrix.nonsing_inv_mul _ (hU2 i j hij), Matrix.one_mul]
    exact hΓΦ
  have hword := repWord_mul_kron hU2 hUs w hint
  set A := repWord u s (2 * n) (sumWt n) (sumOpE u n) (sumOpF u n) m w
  have hzero : ∀ γ : Fin m → Summands n, ¬ (∀ l, (γ l).1 = (γ 0).1) → A γ γ = 0 := by
    intro γ hγ
    have hP := repWord_mul_kron hUs hUs w fun l => intertwines_summandProj (u := u) n (γ l).1
    obtain ⟨l, hl⟩ := not_forall.1 fun hc => hγ (hw (fun l => (γ l).1) hc)
    have hk : ∀ g : Fin m → Fin (n + 1),
        kron (fun l => (summandProj n (g l) : Matrix (Summands n) (Summands n) 𝕜)) =
          Matrix.diagonal fun α => ∏ l, if (α l).1 = g l then (1 : 𝕜) else 0 := by
      intro g
      ext β α
      rw [kron_apply, Matrix.diagonal_apply]
      by_cases hβ : β = α
      · subst hβ
        simp [summandProj]
      · obtain ⟨r, hr⟩ := Function.ne_iff.1 hβ
        rw [if_neg hβ]
        exact Finset.prod_eq_zero (Finset.mem_univ r) (Matrix.diagonal_apply_ne _ hr)
    rw [hk, hk] at hP
    have h1 := congrFun (congrFun hP γ) γ
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
      Finset.prod_eq_one (fun r _ => if_pos rfl), mul_one,
      Finset.prod_eq_zero (Finset.mem_univ l) (if_neg (Ne.symm hl)), zero_mul] at h1
    exact h1
  have hconst : ∀ (k : Fin (n + 1)) (x : Fin m → Fin (2 * (k : ℕ) + 1)),
      A (fun l => ⟨k, x l⟩) (fun l => ⟨k, x l⟩) =
        repWord u s (2 * n) (weylWt (2 * (k : ℕ))) (Sl2Weyl.E u (2 * (k : ℕ)))
          (Sl2Weyl.F u (2 * (k : ℕ))) m w x x := by
    intro k x
    have hk := k.isLt
    have hι := repWord_mul_kron hUs
      (fun a b hab => isUnit_det_repBraiding_weyl _ hs hfac (by omega) hab) w
      fun _ => intertwines_summandIncl (u := u) n k
    have hι' : ∀ (γ : Fin m → Summands n) (z : Fin m → Fin (2 * (k : ℕ) + 1)),
        kron (fun _ : Fin m =>
          (summandIncl n k : Matrix (Summands n) (Fin (2 * (k : ℕ) + 1)) 𝕜)) γ z =
          if γ = fun l => ⟨k, z l⟩ then 1 else 0 := by
      intro γ z
      rw [kron_apply]
      by_cases he : γ = fun l => (⟨k, z l⟩ : Summands n)
      · rw [if_pos he]
        exact Finset.prod_eq_one fun l _ => by rw [he]; exact if_pos rfl
      · rw [if_neg he]
        obtain ⟨l, hl⟩ := Function.ne_iff.1 he
        exact Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl)
    have h1 := congrFun (congrFun hι fun l => ⟨k, x l⟩) x
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (fun l => ⟨k, x l⟩),
      Finset.sum_eq_single x, hι', if_pos rfl, mul_one, one_mul] at h1
    · exact h1
    · intro z _ hz
      rw [hι', if_neg, zero_mul]
      exact fun he => hz (funext fun l => (eq_of_heq (Sigma.mk.inj (congrFun he l)).2).symm)
    · exact fun hx => absurd (Finset.mem_univ _) hx
    · intro γ _ hγ
      rw [hι', if_neg hγ, mul_zero]
    · exact fun hx => absurd (Finset.mem_univ _) hx
  have hsite : strand (⟨0, by have := NeZero.pos m; omega⟩ : Fin (m * 2 - 1)) =
        site (0 : Fin m) (0 : Fin 2) ∧
      strandSucc (⟨0, by have := NeZero.pos m; omega⟩ : Fin (m * 2 - 1)) =
        site (0 : Fin m) (1 : Fin 2) := by
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> simp [site_val, strand, strandSucc]
  rw [map_framed hφ hs hfac (show n ≤ 2 * n by omega), cableWord, repWord, List.map_cons,
    List.prod_cons, ← repWord, repLetter, if_pos rfl, hsite.1, hsite.2,
    repBraiding_weyl n hs hfac (by omega)]
  set B := ((s ^ (-(n : ℤ) ^ 2) : 𝕜ˣ) : 𝕜) • braiding u n (0 : Fin 2) 1
  set Θ : Matrix (Summands n) (Summands n) 𝕜 := Matrix.diagonal fun a => theta s n a.1
  have htr : ∀ X : Matrix (Fin (m * 2) → Fin (n + 1)) (Fin (m * 2) → Fin (n + 1)) 𝕜,
      Matrix.trace (X * traceWeight s (weylWt n)) =
        Matrix.trace (doubleOp X * traceWeight s (weight n 2)) := by
    intro X
    simp only [Matrix.trace, Matrix.diag_apply, traceWeight, Matrix.mul_diagonal]
    refine (Fintype.sum_equiv (pairUp m (Fin (n + 1))) _ _ fun α => ?_).symm
    rw [doubleOp_apply]
    congr 5
    rw [← finProdFinEquiv.sum_comp fun l => weylWt n (pairUp m _ α l), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [weight]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← pairUp_site α i r]
    rfl
  rw [htr, map_mul, doubleOp_braiding, repWord_dblWord hs hu hd hfac]
  have hX : single (0 : Fin m) B * repWord u s (2 * n) (weight n 2) (eAll u n 2) (fAll u n 2) m w =
      Φ * (single 0 Θ * A) * Γ := by
    rw [← Matrix.mul_assoc Φ, ← single_mul_kron (fun _ : Fin m => fusion u n) 0
      (braiding_mul_fusion h hs), Matrix.mul_assoc (single 0 B) Φ, ← hword, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Φ, hΦΓ, Matrix.mul_one]
  have hD : (traceWeight s (weight n 2) :
        Matrix (Fin m → Fin 2 → Fin (n + 1)) (Fin m → Fin 2 → Fin (n + 1)) 𝕜) * Φ =
      Φ * (traceWeight s (sumWt n) : Matrix (Fin m → Summands n) (Fin m → Summands n) 𝕜) :=
    traceWeight_mul_kron hint
  rw [hX, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc Γ, hD, ← Matrix.mul_assoc Γ, hΓΦ, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, traceWeight, Matrix.mul_diagonal, Θ,
    single_diagonal, Matrix.diagonal_mul]
  rw [← Fintype.sum_of_injective
    (fun (p : (k : Fin (n + 1)) × (Fin m → Fin (2 * (k : ℕ) + 1))) (l : Fin m) =>
      (⟨p.1, p.2 l⟩ : Summands n))]
  rotate_left 2
  · exact fun p => theta s n p.1 * (repWord u s (2 * n) (weylWt (2 * (p.1 : ℕ)))
      (Sl2Weyl.E u (2 * (p.1 : ℕ))) (Sl2Weyl.F u (2 * (p.1 : ℕ))) m w p.2 p.2 *
        ((s ^ (-(2 * ∑ l, weylWt (2 * (p.1 : ℕ)) (p.2 l))) : 𝕜ˣ) : 𝕜))
  · intro γ hγ
    rw [hzero γ fun hc => hγ ?_, mul_zero, zero_mul]
    refine ⟨⟨(γ 0).1, fun l => Fin.cast (by rw [hc l]) (γ l).2⟩, funext fun l => ?_⟩
    exact Sigma.ext (hc l).symm ((Fin.heq_ext_iff (by rw [hc l])).2 rfl)
  · rintro ⟨k, x⟩
    simp only [hconst, sumWt, mul_assoc]
  · rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_framed hφ hs hfac (show 2 * (k : ℕ) ≤ 2 * n by omega)]
    simp only [Matrix.trace, Matrix.diag_apply, traceWeight, Matrix.mul_diagonal, Finset.mul_sum]
  · rintro ⟨k, x⟩ ⟨k', x'⟩ he
    have hk : k = k' := congrArg Sigma.fst (congrFun he 0)
    subst hk
    exact congrArg _ (funext fun l => eq_of_heq (Sigma.mk.inj (congrFun he l)).2)

end ConjectureProofs.VolumeConjecture.Cable
