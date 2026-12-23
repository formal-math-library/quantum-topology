import Canon.Other.Proofs.Lemmas.RepresentationTheory.UnitaryGroup.Character
import Canon.Other.Proofs.Lemmas.RepresentationTheory.UnitaryGroup.CharacterFamily
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Highest weight representations of the unitary group

For every strictly decreasing integer exponent `γ` there is a unitary representation of `U(a)`
with scalar commutant whose character is the quotient of the alternant of `γ` by the Vandermonde
alternant, of dimension given by Weyl's formula.

## Main results

* `Canon.UnitaryGroup.exists_highestWeight_rep`
* `Canon.UnitaryGroup.exists_isCharacterFamily`
-/

noncomputable section

namespace Canon.UnitaryGroup

open Matrix Function

variable {a : ℕ}

theorem exists_pairs_prod_eq {e : Fin a → ℕ} (he : StrictAnti e) :
    ∃ G : Polynomial ℂ, (∏ p ∈ pairs a, ((Polynomial.X : Polynomial ℂ) ^ e p.1 -
        Polynomial.X ^ e p.2)) = (Polynomial.X - 1) ^ (pairs a).card * G ∧
      G.eval 1 = ∏ p ∈ pairs a, ((e p.1 : ℂ) - (e p.2 : ℂ)) := by
  refine ⟨∏ p ∈ pairs a, Polynomial.X ^ e p.2 *
    ∑ t ∈ Finset.range (e p.1 - e p.2), Polynomial.X ^ t, ?_, ?_⟩
  · rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h := he.antitone (Finset.mem_filter.1 hp).2.le
    rw [mul_left_comm, mul_geom_sum, mul_sub, ← pow_add, mul_one, add_tsub_cancel_of_le h]
  · rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h := he.antitone (Finset.mem_filter.1 hp).2.le
    simp [Polynomial.eval_finsetSum, Nat.cast_sub h]

theorem cast_staircaseExponent (i : Fin a) : (staircaseExponent i : ℤ) = staircaseWeight a i := by
  simp only [staircaseExponent, staircaseWeight, Fin.val_rev]
  omega

theorem exists_columns {a : ℕ} (μ : Fin a → ℕ) (hμ : Antitone μ) :
    ∃ (M : ℕ) (len : Fin M → ℕ) (h : ∀ j, len j ≤ a),
      ∀ r, tupleWeight (highestTuple h) r = μ r := by
  refine ⟨∑ r, μ r, fun j => (Finset.univ.filter fun r : Fin a => (j : ℕ) < μ r).card,
    fun j => (Finset.card_le_univ _).trans_eq (Fintype.card_fin a), fun r => ?_⟩
  have hlt (j : ℕ) : (r : ℕ) < (Finset.univ.filter fun r' : Fin a => j < μ r').card ↔ j < μ r := by
    constructor
    · intro h
      by_contra hj
      have hsub : (Finset.univ.filter fun r' : Fin a => j < μ r') ⊆ Finset.Iio r := fun r' hr' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
        exact Finset.mem_Iio.2 (lt_of_not_ge fun hge => hj (hr'.trans_le (hμ hge)))
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
    · intro h
      have hsub : Finset.Iic r ⊆ Finset.univ.filter fun r' : Fin a => j < μ r' := fun r' hr' => by
        simpa using h.trans_le (hμ (Finset.mem_Iic.1 hr'))
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
  rw [tupleWeight_apply, Fintype.sum_sigma]
  calc _ = ∑ j : Fin (∑ r, μ r), if (j : ℕ) < μ r then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rw [Finset.sum_eq_single (⟨r, (hlt j).2 hj⟩ : Fin _)]
          · simp [highestTuple]
          · intro s _ hs
            rw [if_neg]
            exact fun e => hs (Fin.ext (congrArg Fin.val e :))
          · simp
        · exact Finset.sum_eq_zero fun s _ => if_neg fun e =>
            hj ((hlt j).1 (lt_of_eq_of_lt (congrArg Fin.val e).symm s.2))
    _ = μ r := by
      rw [Finset.sum_boole, Fin.card_filter_val_lt, Nat.cast_id]
      exact min_eq_right (Finset.single_le_sum (fun i _ => Nat.zero_le (μ i)) (Finset.mem_univ r))

/-- The irreducible representation of `U(a)` of the shifted highest weight `γ`, with Weyl's
character and dimension formulas. -/
theorem exists_highestWeight_rep (γ : Fin a → ℤ) (hγ : StrictAnti γ) :
    ∃ (d : ℕ) (ρ : unitaryGroup (Fin a) ℂ →* Matrix (Fin d) (Fin d) ℂ), 0 < d ∧ Continuous ρ ∧
      (∀ A, (∀ g, Commute A (ρ g)) → ∃ c : ℂ, A = c • 1) ∧
      (∀ x, Matrix.trace (ρ (torus x)) * alternant (staircaseWeight a) x = alternant γ x) ∧
      (∀ g, ‖Matrix.trace (ρ g)‖ ≤ d) ∧ (d : ℂ) = weylDimension γ := by
  set m : ℤ := -∑ i, (|γ i| + staircaseExponent i) with hm
  have hmle (i : Fin a) : m + staircaseExponent i ≤ γ i := by
    have := Finset.single_le_sum (f := fun i => |γ i| + (staircaseExponent i : ℤ))
      (fun i _ => by positivity) (Finset.mem_univ i)
    have := neg_abs_le (γ i)
    simp only [hm] at *
    omega
  set μ : Fin a → ℕ := fun i => (γ i - m - staircaseExponent i).toNat
  have hμ : Antitone μ := by
    rcases a with _ | a
    · exact fun i => i.elim0
    refine Fin.antitone_iff_succ_le.2 fun i => Int.toNat_le_toNat ?_
    have := hγ (Fin.castSucc_lt_succ (i := i))
    simp [staircaseExponent]
    omega
  obtain ⟨M, len, h, hlen⟩ := exists_columns μ hμ
  have hshift (i : Fin a) : (shiftedWeight h i : ℤ) = γ i - m := by
    have := hmle i
    simp [shiftedWeight, hlen, μ]
    omega
  obtain ⟨d, B, hBB, hBalt, hBv, hPcomm, hBscal⟩ := exists_orbit_basis (len := len) h
  set P : TupleMatrix len a ℂ := B * Bᴴ with hPdef
  have halt (φ : Cell len → Fin a) : IsColumnAlternating fun ψ => P ψ φ := fun j s t hst ψ => by
    simp only [hPdef, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [show B (ψ ∘ _) k = -B ψ k from hBalt k j s t hst ψ, neg_mul]
  have hscalar (A : TupleMatrix len a ℂ) (c : ℂ) (hA : ∀ g ∈ unitaryGroup (Fin a) ℂ,
      A *ᵥ (slotMatrix (fun _ : Cell len => g) *ᵥ highestVector h) =
        c • (slotMatrix (fun _ : Cell len => g) *ᵥ highestVector h)) : A * P = c • P := by
    rw [hPdef, ← Matrix.mul_assoc, hBscal A c hA, Matrix.smul_mul]
  let K : Matrix (Fin a) (Fin a) ℂ → TupleMatrix len a ℂ := fun g => slotMatrix fun _ => g
  have hKB (g : Matrix (Fin a) (Fin a) ℂ) (hg : g ∈ unitaryGroup (Fin a) ℂ) :
      B * (Bᴴ * (K g * B)) = K g * B := by
    rw [← Matrix.mul_assoc B, ← Matrix.mul_assoc P, (hPcomm g hg).eq, Matrix.mul_assoc,
      hPdef, Matrix.mul_assoc B, hBB, Matrix.mul_one]
  have hdet (g : unitaryGroup (Fin a) ℂ) : (g : Matrix (Fin a) (Fin a) ℂ).det ≠ 0 := fun e => by
    have := congrArg det (mem_unitaryGroup_iff.1 g.2)
    rw [det_mul, e, zero_mul, det_one] at this
    exact zero_ne_one this
  let ρ : unitaryGroup (Fin a) ℂ →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun g => (g : Matrix (Fin a) (Fin a) ℂ).det ^ m • (Bᴴ * K g * B)
      map_one' := by
        simp [K, show (fun _ : Cell len => (1 : Matrix (Fin a) (Fin a) ℂ)) = 1 from rfl,
          slotMatrix_one, hBB]
      map_mul' := fun g g' => by
        rw [Submonoid.coe_mul, det_mul, mul_zpow, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        show Bᴴ * slotMatrix (fun _ => (g : Matrix (Fin a) (Fin a) ℂ) *
          (g' : Matrix (Fin a) (Fin a) ℂ)) * B = _
        rw [← Pi.mul_def, ← slotMatrix_mul]
        simp only [Matrix.mul_assoc]
        rw [hKB g' g'.2] }
  have hρ (g : unitaryGroup (Fin a) ℂ) :
      ρ g = (g : Matrix (Fin a) (Fin a) ℂ).det ^ m • (Bᴴ * K g * B) := rfl
  have htr (g : Matrix (Fin a) (Fin a) ℂ) :
      Matrix.trace (Bᴴ * K g * B) = Matrix.trace (P * K g) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc]
  have hd : MvPolynomial.eval (fun _ => (1 : ℂ)) (weightPolynomial P) = d := by
    rw [eval_weightPolynomial, diagonal_one,
      show (fun _ : Cell len => (1 : Matrix (Fin a) (Fin a) ℂ)) = 1 from rfl, slotMatrix_one,
      mul_one, hPdef, trace_mul_comm, hBB, trace_one, Fintype.card_fin]
  have hunit (g : unitaryGroup (Fin a) ℂ) : ρ g ∈ unitaryGroup (Fin d) ℂ := by
    rw [mem_unitaryGroup_iff', hρ, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, Matrix.mul_assoc Bᴴ (K g) B, Matrix.mul_assoc (K g)ᴴ, hKB g g.2,
      ← Matrix.mul_assoc (K g)ᴴ, slotMatrix_conjTranspose, slotMatrix_mul, star_zpow₀,
      ← mul_zpow]
    have h1 : star (g : Matrix (Fin a) (Fin a) ℂ).det * (g : Matrix (Fin a) (Fin a) ℂ).det = 1 := by
      simpa [star_eq_conjTranspose, det_conjTranspose] using
        congrArg det (mem_unitaryGroup_iff'.1 g.2)
    rw [h1, _root_.one_zpow, one_smul]
    simp [Pi.mul_def, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 g.2,
      show (fun _ : Cell len => (1 : Matrix (Fin a) (Fin a) ℂ)) = 1 from rfl, slotMatrix_one, hBB]
  have hchar := vandermonde_mul_weightPolynomial h hPcomm halt hBv hscalar
  refine ⟨d, ρ, ?_, ?_, fun A hA => ?_, fun y => ?_, fun g => ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun hd0 => ?_
    subst hd0
    have := congrFun hBv (highestTuple h)
    rw [hPdef, ← mulVec_mulVec] at this
    simp [mulVec, dotProduct, highestVector_highestTuple] at this
  · refine continuous_matrix fun k l => ?_
    simp only [hρ, Matrix.smul_apply, Matrix.mul_apply, K, slotMatrix_apply, smul_eq_mul]
    refine ((continuous_subtype_val.matrix_det).zpow₀ m fun g => Or.inl (hdet g)).mul ?_
    refine continuous_finsetSum _ fun j _ => (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_finsetProd _ fun c _ => ?_)).mul continuous_const
    exact (continuous_apply_apply _ _).comp continuous_subtype_val
  · have hA' (g : Matrix (Fin a) (Fin a) ℂ) (hg : g ∈ unitaryGroup (Fin a) ℂ) :
        Commute (B * A * Bᴴ) (K g) := by
      have e := (hA ⟨g, hg⟩).eq
      rw [hρ, Matrix.mul_smul, Matrix.smul_mul] at e
      have e' := smul_right_injective _ (zpow_ne_zero m (hdet ⟨g, hg⟩)) e
      show _ = _
      calc B * A * Bᴴ * K g = B * A * (Bᴴ * K g * (B * Bᴴ)) := by
            rw [Matrix.mul_assoc Bᴴ, ← (hPcomm g hg).eq]
            simp only [hPdef, K, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B, hBB, Matrix.one_mul]
        _ = B * (A * (Bᴴ * K g * B)) * Bᴴ := by simp only [Matrix.mul_assoc]
        _ = B * (Bᴴ * (K g * B)) * (A * Bᴴ) := by rw [e']; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hKB g hg]; simp only [Matrix.mul_assoc]
    obtain ⟨c, hc⟩ := exists_smul_of_commute h hA' (by
      intro j s t hst φ
      simp only [Matrix.mul_assoc, ← mulVec_mulVec]
      simp only [mulVec, dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        rw [show B (φ ∘ _) k = -B φ k from hBalt k j s t hst φ, neg_mul])
    refine ⟨c, ?_⟩
    have := congrArg (Bᴴ * ·) (hBscal _ c hc)
    simpa [Matrix.mul_assoc, hBB, ← Matrix.mul_assoc Bᴴ B] using this
  · set x : Fin a → ℂ := fun i => (y i : ℂ)
    set g := torus y
    have hg : (g : Matrix (Fin a) (Fin a) ℂ) = diagonal x := coe_torus y
    have ht (e : Fin a → ℤ) : alternant e y = (Matrix.of fun i j => x i ^ e j).det :=
      (det_transpose _).symm
    have hst : (Matrix.of fun i j => x i ^ staircaseWeight a j).det =
        (Matrix.of fun i j => x i ^ staircaseExponent j).det := by
      simp only [← cast_staircaseExponent, zpow_natCast]
    rw [ht, ht, hst]
    have hx (i : Fin a) : x i ≠ 0 := fun e => hdet g (by
      rw [hg, det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) e)
    have hev := congrArg (MvPolynomial.eval x) hchar
    rw [map_mul, map_prod, RingHom.map_det, eval_weightPolynomial] at hev
    simp only [map_sub, MvPolynomial.eval_X, prod_pairs_sub_eq_det] at hev
    rw [hρ, trace_smul, htr, hg, det_diagonal, smul_eq_mul]
    have hfactor : (Matrix.of fun i j => x i ^ γ j).det = (∏ i, x i ^ m) *
        (Matrix.of fun i j => x i ^ shiftedWeight h j).det := by
      rw [← det_mul_column]
      congr 1
      ext i j
      simp only [of_apply]
      rw [← zpow_natCast, hshift, ← zpow_add₀ (hx i), add_sub_cancel]
    rw [hfactor, Finset.prod_zpow]
    have hmap : ((MvPolynomial.eval x).mapMatrix (Matrix.of fun i j =>
        (MvPolynomial.X i : MvPolynomial (Fin a) ℂ) ^ shiftedWeight h j)) =
        Matrix.of fun i j => x i ^ shiftedWeight h j := by
      ext i j
      simp
    rw [hmap] at hev
    linear_combination (∏ i, x i) ^ m * hev
  · calc ‖Matrix.trace (ρ g)‖ ≤ ∑ k, ‖ρ g k k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => entry_norm_bound_of_unitary (hunit g) k k
      _ = d := by simp
  · set q : Fin a → Polynomial ℂ := fun i => Polynomial.X ^ staircaseExponent i
    have hev := congrArg (MvPolynomial.aeval q) hchar
    rw [map_mul, map_prod, AlgHom.map_det] at hev
    simp only [map_sub, MvPolynomial.aeval_X] at hev
    have hmat : ((MvPolynomial.aeval q).mapMatrix (Matrix.of fun i j =>
        (MvPolynomial.X i : MvPolynomial (Fin a) ℂ) ^ shiftedWeight h j)) =
        (Matrix.of fun i j =>
          ((Polynomial.X : Polynomial ℂ) ^ shiftedWeight h i) ^ staircaseExponent j)ᵀ := by
      ext i j
      simp [q, ← pow_mul, mul_comm]
    rw [hmat, det_transpose, ← prod_pairs_sub_eq_det] at hev
    obtain ⟨G, hG, hG1⟩ := exists_pairs_prod_eq (e := staircaseExponent)
      (staircaseExponent_strictAnti (a := a))
    have hanti : StrictAnti (shiftedWeight h) := fun i j hij => Int.ofNat_lt.1 (by
      rw [hshift, hshift]; linarith [hγ hij])
    obtain ⟨G', hG', hG'1⟩ := exists_pairs_prod_eq hanti
    rw [hG, hG', mul_assoc] at hev
    have h1 := congrArg (Polynomial.eval 1)
      (mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (1 : ℂ))) hev)
    have hcomp : Polynomial.eval 1 (MvPolynomial.aeval q (weightPolynomial P)) =
        MvPolynomial.eval (fun _ => (1 : ℂ)) (weightPolynomial P) := by
      change ((Polynomial.evalRingHom (1 : ℂ)).comp (MvPolynomial.aeval q).toRingHom) _ = _
      congr 1
      apply MvPolynomial.ringHom_ext <;> simp [q]
    rw [Polynomial.eval_mul, hG1, hG'1, hcomp, hd, mul_comm] at h1
    have hdiff (p : Fin a × Fin a) : ((γ p.1 - γ p.2 : ℤ) : ℂ) =
        (shiftedWeight h p.1 : ℂ) - (shiftedWeight h p.2 : ℂ) := by
      rw [← sub_sub_sub_cancel_right (γ p.1) (γ p.2) m, ← hshift, ← hshift]
      push_cast
      rfl
    rw [weylDimension, Finset.prod_div_distrib, eq_div_iff]
    · simp only [hdiff, ← cast_staircaseExponent]
      push_cast
      exact h1
    · refine Finset.prod_ne_zero_iff.2 fun p hp => Int.cast_ne_zero.2 (sub_ne_zero.2 ?_)
      simp only [← cast_staircaseExponent, ne_eq, Nat.cast_inj]
      exact (staircaseExponent_strictAnti (Finset.mem_filter.1 hp).2).ne'

/-- The irreducible characters of `U(a)` form a character family. -/
theorem exists_isCharacterFamily (a : ℕ) :
    ∃ χ : (Fin a → ℤ) → unitaryGroup (Fin a) ℂ → ℂ, IsCharacterFamily χ :=
  exists_isCharacterFamily_of_reps exists_highestWeight_rep

end Canon.UnitaryGroup

end
