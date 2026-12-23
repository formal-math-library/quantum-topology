import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.PretzelFinite
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.ClassicalValue
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.MeridianDiagram

/-!
# The relation of the meridian curve

The meridian loop of the top level reads `u v u v⁻¹ u⁻¹ v⁻¹` in the lassos `u`, `v` of the
twice-punctured disc, so beside cores its skein has at `t = -1` the value of the first trace
equation. Beside the cores it is a meridian of the knot, so its class is the value of the meridian
times that of the cores.

## Main results

* `Canon.PretzelTwoThree.loopRepresents_meridian`
* `Canon.PretzelTwoThree.map_symm_mk_meridianLink`
* `Canon.PretzelTwoThree.exists_meridian_relation`
-/

noncomputable section

open Real Set Function MvPolynomial
open LaurentPolynomial (T)
open scoped Manifold ContDiff MatrixGroups LaurentPolynomial
open Canon.Skein Canon.Skein.TwicePuncturedDisc Canon.AxisPunctures

-- Needed to find the module structures over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon.PretzelTwoThree

open KnotPolynomial (tUnit)

/-- The word of the meridian loop. -/
def meridianWord : FreeGroup (Fin 2) :=
  .of 0 * .of 1 * .of 0 * (.of 1)⁻¹ * (.of 0)⁻¹ * (.of 1)⁻¹

lemma meridianWord_eq : meridianWord =
    ((FreeGroup.of 0)⁻¹)⁻¹ * wordF (FreeGroup.of 1)⁻¹ (FreeGroup.of 0)⁻¹ *
      ((FreeGroup.of 0 : FreeGroup (Fin 2)))⁻¹ := by
  rw [meridianWord, wordF]
  group

/-- The halves of the angle between which the loop runs are alternately in the two half planes. -/
lemma sin_two_pi_mul_sign {x : ℝ} (k : ℤ) :
    (x ∈ Icc (k : ℝ) (k + 1 / 2) → 0 ≤ sin (2 * π * x)) ∧
      (x ∈ Icc ((k : ℝ) - 1 / 2) k → sin (2 * π * x) ≤ 0) := by
  rw [show 2 * π * x = 2 * π * (x - k) + (k : ℝ) * (2 * π) by ring, sin_add_int_mul_two_pi]
  constructor <;> rintro ⟨h₁, h₂⟩
  · exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg two_pi_pos.le (by linarith))
      (by nlinarith [pi_pos])
  · exact sin_nonpos_of_nonpos_of_neg_pi_le
      (mul_nonpos_of_nonneg_of_nonpos two_pi_pos.le (by linarith)) (by nlinarith [pi_pos])

/-- The loop represents its word. -/
theorem loopRepresents_meridian :
    LoopRepresents (fun t => toAxisPlane (annulusLoop meridianTurn meridianRadius t))
      (FreeGroup.lift (lasso 2) meridianWord) := by
  obtain ⟨a, ha, ha01, hval, hfirst, hmid, hlast, -, -, u1, u2, u4, u5, u7⟩ := exists_meridian_cuts
  let τ : ℕ → ℝ := fun i => if h : i < 8 then a ⟨i, h⟩ else a 0 + 1
  let j : ℕ → ℕ := fun i => [0, 1, 2, 0, 2, 1, 0, 2, 0].getD i 0
  set V : ℝ → complement 2 := fun t => toAxisPlane (annulusLoop meridianTurn meridianRadius t)
    with hV
  have hh := isAnnulusLoop_meridian
  have hsign : ∀ t, (sin (2 * π * meridianTurn t) ≤ 0 → 0 ≤ (V t).1.im) ∧
      (0 ≤ sin (2 * π * meridianTurn t) → (V t).1.im ≤ 0) := fun t =>
    ⟨(toAxisPlane_annulusPoint (hh.radius_mem t) (hh.avoids t)).1,
      (toAxisPlane_annulusPoint (hh.radius_mem t) (hh.avoids t)).2.1⟩
  have hray : ∀ t (k : ℤ), meridianTurn t = k → (V t).1.im = 0 ∧ (V t).1.re < 0 := fun t k hk => by
    have h := toAxisPlane_annulusPoint (hh.radius_mem t) (hh.avoids t)
    have hs := sin_two_pi_mul_eq_zero_iff.2 (.inl ⟨k, hk⟩)
    exact ⟨le_antisymm ((hsign t).2 hs.ge) ((hsign t).1 hs.le), h.2.2.1 ⟨k, hk⟩⟩
  have hseg : ∀ t (k : ℤ), meridianTurn t = 1 / 2 + k → (V t).1.im = 0 ∧
      (3 / 4 < |sin (2 * π * t)| → 0 < (V t).1.re ∧ (V t).1.re < 1) ∧
      (|sin (2 * π * t)| < 3 / 4 → 1 < (V t).1.re) := fun t k hk => by
    obtain ⟨h₀, h₁, h₂⟩ :=
      (toAxisPlane_annulusPoint (hh.radius_mem t) (hh.avoids t)).2.2.2 ⟨k, hk⟩
    have hs := sin_two_pi_mul_eq_zero_iff.2 (.inr ⟨k, hk⟩)
    exact ⟨le_antisymm ((hsign t).2 hs.ge) ((hsign t).1 hs.le),
      fun h => ⟨h₀, h₁ ((meridianRadius_sides t).1.2 h)⟩,
      fun h => h₂ ((meridianRadius_sides t).2.2 h)⟩
  have hper : ∀ t, V (t + 1) = V t := fun t =>
    congrArg toAxisPlane (periodic_annulusLoop hh t)
  -- the gaps at the nine times
  have hgap : ∀ i, i ≤ 8 → (V (τ i)).1.im = 0 ∧ ∀ k : Fin 2,
      ((k : ℕ) < j i → ((k : ℕ) : ℝ) < (V (τ i)).1.re) ∧
      (j i ≤ (k : ℕ) → (V (τ i)).1.re < (k : ℕ)) := by
    have g0 : ∀ t (k : ℤ), meridianTurn t = k → (V t).1.im = 0 ∧ ∀ k : Fin 2,
        ((k : ℕ) < 0 → ((k : ℕ) : ℝ) < (V t).1.re) ∧
          (0 ≤ (k : ℕ) → (V t).1.re < (k : ℕ)) := fun t k hk =>
      ⟨(hray t k hk).1, fun i => ⟨fun h => absurd h (Nat.not_lt_zero _),
        fun _ => (hray t k hk).2.trans_le (Nat.cast_nonneg _)⟩⟩
    have g1 : ∀ t (k : ℤ), meridianTurn t = 1 / 2 + k → 3 / 4 < |sin (2 * π * t)| →
        (V t).1.im = 0 ∧ ∀ k : Fin 2, ((k : ℕ) < 1 → ((k : ℕ) : ℝ) < (V t).1.re) ∧
          (1 ≤ (k : ℕ) → (V t).1.re < (k : ℕ)) := fun t k hk hσ => by
      obtain ⟨h, h', -⟩ := hseg t k hk
      obtain ⟨l, l'⟩ := h' hσ
      exact ⟨h, fun i => by fin_cases i <;> simp [l, l']⟩
    have g2 : ∀ t (k : ℤ), meridianTurn t = 1 / 2 + k → |sin (2 * π * t)| < 3 / 4 →
        (V t).1.im = 0 ∧ ∀ k : Fin 2, ((k : ℕ) < 2 → ((k : ℕ) : ℝ) < (V t).1.re) ∧
          (2 ≤ (k : ℕ) → (V t).1.re < (k : ℕ)) := fun t k hk hσ => by
      obtain ⟨h, -, h'⟩ := hseg t k hk
      have l := h' hσ
      exact ⟨h, fun i => by fin_cases i <;> simp [l, lt_trans zero_lt_one l]⟩
    intro i hi
    interval_cases i
    · exact g0 _ 0 (by simpa [τ] using hval 0)
    · exact g1 _ 0 (by simpa [τ] using hval 1) (by simpa [τ] using u1.trans_le (le_abs_self _))
    · exact g2 _ 0 (by simpa [τ] using hval 2) (by simpa [τ] using u2)
    · exact g0 _ 0 (by simpa [τ] using hval 3)
    · exact g2 _ (-1) (by simp [τ]; rw [show meridianTurn (a 4) = -1 / 2 by simpa using hval 4]
                          norm_num)
        (by simpa [τ] using u4)
    · exact g1 _ (-1) (by simp [τ]; rw [show meridianTurn (a 5) = -1 / 2 by simpa using hval 5]
                          norm_num)
        (by simp [τ]; rw [lt_abs]; right; linarith)
    · exact g0 _ 0 (by simpa [τ] using hval 6)
    · exact g2 _ 0 (by simpa [τ] using hval 7) (by simpa [τ] using u7)
    · exact g0 _ 1 (by
        have := meridianTurn_add_int (a 0) 1
        rw [show meridianTurn (a 0) = _ from hval 0] at this
        simpa [τ] using this)
  -- the stretches between them
  have hstep : ∀ {i : ℕ} (hi : i < 7) {t : ℝ}, t ∈ uIcc (τ i) (τ (i + 1)) → meridianTurn t ∈
      Icc (![0, 1 / 2, 0, -1 / 2, -1, -1 / 2, 0] ⟨i, hi⟩ : ℝ)
        (![1 / 2, 1, 1 / 2, 0, -1 / 2, 0, 1 / 2] ⟨i, hi⟩) := fun {i} hi {t} ht => by
    refine hmid ⟨i, hi⟩ t ?_
    rw [show (⟨i, hi⟩ : Fin 7).castSucc = ⟨i, by omega⟩ from rfl,
      show (⟨i, hi⟩ : Fin 7).succ = ⟨i + 1, by omega⟩ from rfl]
    have hle : a ⟨i, by omega⟩ ≤ a ⟨i + 1, by omega⟩ := ha.monotone (by simp)
    simp only [τ, dif_pos (show i < 8 by omega), dif_pos (show i + 1 < 8 by omega),
      uIcc_of_le hle] at ht
    exact ht
  have hlow : ∀ i < 4, ∀ t ∈ uIcc (τ (2 * i)) (τ (2 * i + 1)), (V t).1.im ≤ 0 := by
    intro i hi t ht
    refine (hsign t).2 ?_
    have h := hstep (by omega) ht
    interval_cases i <;> simp at h
    · exact (sin_two_pi_mul_sign 0).1 (by simpa using h)
    · exact (sin_two_pi_mul_sign 0).1 (by simpa using h)
    · exact (sin_two_pi_mul_sign (-1)).1 (by constructor <;> push_cast <;> linarith [h.1, h.2])
    · exact (sin_two_pi_mul_sign 0).1 (by simpa using h)
  have hupp : ∀ i < 4, ∀ t ∈ uIcc (τ (2 * i + 1)) (τ (2 * i + 2)), 0 ≤ (V t).1.im := by
    intro i hi t ht
    refine (hsign t).1 ?_
    rcases Nat.lt_or_ge i 3 with h3 | h3
    · have h := hstep (show 2 * i + 1 < 7 by omega) ht
      interval_cases i <;> simp at h
      · exact (sin_two_pi_mul_sign 1).2 (by constructor <;> push_cast <;> linarith [h.1, h.2])
      · exact (sin_two_pi_mul_sign 0).2 (by constructor <;> push_cast <;> linarith [h.1, h.2])
      · exact (sin_two_pi_mul_sign 0).2 (by constructor <;> push_cast <;> linarith [h.1, h.2])
    · obtain rfl : i = 3 := by omega
      have h07 : a 7 ≤ a 0 + 1 := by linarith [(ha01 7).2, (ha01 0).1]
      simp only [τ, show ¬2 * 3 + 2 < 8 by norm_num, show 2 * 3 + 1 < 8 by norm_num, dif_pos,
        dif_neg, not_false_eq_true] at ht
      rw [show (⟨2 * 3 + 1, _⟩ : Fin 8) = 7 from rfl, uIcc_of_le h07] at ht
      refine (sin_two_pi_mul_sign 1).2 ?_
      rcases le_total t 1 with h1 | h1
      · obtain ⟨g₁, g₂⟩ := hlast t ⟨ht.1, h1⟩
        constructor <;> push_cast <;> linarith
      · obtain ⟨g₁, g₂⟩ := hfirst (t - 1) ⟨by linarith, by linarith [ht.2]⟩
        have := meridianTurn_add_int (t - 1) 1
        rw [Int.cast_one, sub_add_cancel] at this
        constructor <;> push_cast <;> linarith
  have := loopRepresents_of_alternating (K := 4)
    ⟨V, toAxisPlane.continuous.comp (continuous_annulusLoop hh)⟩ hper τ (by simp [τ]) j
    (by simp [j]) (fun i hi => (hgap i hi).1) (fun i hi => (hgap i hi).2) hlow hupp
  have hspan : FreeGroup.lift (lasso 2) meridianWord =
      span 2 2 0 * span 2 1 0 * span 2 0 2 * span 2 1 2 := by
    have h20 : lasso 2 0 * lasso 2 1 = span 2 2 0 := by
      simpa [List.ofFn_succ] using prod_lasso 2
    have hinv : ∀ p q : ℕ, span 2 p q = (span 2 q p)⁻¹ := fun p q =>
      eq_inv_of_mul_eq_one_left (by rw [span_trans, span_self])
    rw [hinv 0 2, hinv 1 2, show span 2 2 1 = lasso 2 1 from rfl, ← h20,
      show span 2 1 0 = lasso 2 0 from rfl]
    simp only [meridianWord, map_mul, map_inv, FreeGroup.lift_apply_of]
    group
  rw [hspan]
  simpa [List.ofFn_succ, j, mul_assoc] using this

variable {m : ℕ} {c : Fin m → ℝ}

/-- The value at parameter `-1` of the cores and the loop. -/
theorem map_symm_mk_meridianLink (hc : IsNearRadii c) {R : Type*} [CommRing R] {A : Rˣ}
    (φ : R →+* ℂ) (hφ : φ A = -1)
    (e : MvPolynomial (Fin 3) R ≃ₐ[R] SkeinAlgebra orientation R A)
    (he₀ : e (X 0) = SkeinAlgebra.mk orientation R A loopLeft.flatLift)
    (he₁ : e (X 1) = SkeinAlgebra.mk orientation R A loopRight.flatLift)
    (he₂ : e (X 2) = SkeinAlgebra.mk orientation R A loopOuter.flatLift) :
    map φ (e.symm (SkeinAlgebra.mk orientation R A (meridianLink hc))) =
      X 0 ^ (Finset.univ.filter fun i => c i < 4 / 5).card *
        X 2 ^ (Finset.univ.filter fun i => 4 / 5 < c i).card *
          (X 1 + surfacePoly (-X 1) (-X 0) (-X 2)) := by
  let g : Fin (m + 1) → FreeGroup (Fin 2) :=
    Fin.snoc (fun i => if c i < 4 / 5 then FreeGroup.of 0 else FreeGroup.of 0 * FreeGroup.of 1)
      meridianWord
  have hg : ∀ i : Fin (meridianLink hc).numComponents,
      LoopRepresents (fun t => toAxisPlane ((meridianLink hc).curve i t).1)
        (FreeGroup.lift (lasso 2) (g i)) := by
    intro (i : Fin (m + 1))
    show LoopRepresents (fun t => toAxisPlane (toDisc (meridianCoord c i t))) _
    cases i using Fin.lastCases with
    | last =>
      rw [meridianCoord_last, show g (Fin.last m) = _ from Fin.snoc_last _ _]
      exact loopRepresents_meridian
    | cast i =>
      rw [meridianCoord_castSucc, show g i.castSucc = _ from Fin.snoc_castSucc _ _ i]
      exact loopRepresents_core hc.1 i
  refine map_symm_mk_eq φ hφ e he₀ he₁ he₂ _ g hg fun W V => ?_
  rw [map_mul, map_mul, map_pow, map_pow,
    eval_X_add_surfacePoly (a := (FreeGroup.of 1)⁻¹) (w := (FreeGroup.of 0)⁻¹) (.inr ⟨rfl, rfl⟩)]
  show _ = ∏ i : Fin (m + 1), _
  have hR : ∀ i, 4 / 5 < c i ↔ ¬c i < 4 / 5 := fun i =>
    ⟨fun h' => h'.not_gt, fun h' => lt_of_le_of_ne (not_lt.1 h') (hc.1.ne i).symm⟩
  rw [Fin.prod_univ_castSucc]
  simp only [g, Fin.snoc_castSucc, Fin.snoc_last, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val, hR]
  congr 1
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i => c i < 4 / 5]
    congr 1 <;>
    · rw [Finset.prod_congr rfl fun i hi => ?_, Finset.prod_const]
      simp only [Finset.mem_filter] at hi
      simp [hi.2]
  · rw [meridianWord_eq, map_mul, map_mul, map_inv]
    exact congrArg Neg.neg (trace_inv_mul_mul _ _).symm

/-- The relation of the meridian curve beside `a` left and `b` outer loops. -/
theorem exists_meridian_relation (n : ℤ)
    (e : MvPolynomial (Fin 3) ℂ[T;T⁻¹] ≃ₐ[ℂ[T;T⁻¹]]
      SkeinAlgebra TwicePuncturedDisc.orientation ℂ[T;T⁻¹] tUnit)
    (he₀ : e (X 0) = SkeinAlgebra.mk _ _ _ loopLeft.flatLift)
    (he₁ : e (X 1) = SkeinAlgebra.mk _ _ _ loopRight.flatLift)
    (he₂ : e (X 2) = SkeinAlgebra.mk _ _ _ loopOuter.flatLift) (a b : ℕ) :
    ∃ F ∈ arcSpan tUnit (a + b + 3) (a + 2), ∃ u, evalNegOne u = 1 ∧
      handlebodyClass n F = meridianValue •
        handlebodyClass n (u • loopMonomial ℂ[T;T⁻¹] tUnit ![a, 0, b]) ∧
      map evalNegOne (e.symm F) =
        X 0 ^ a * X 2 ^ b * (X 1 + surfacePoly (-X 1) (-X 0) (-X 2)) := by
  obtain ⟨c, hc, hk, hl⟩ := exists_isNearRadii a b
  refine ⟨SkeinAlgebra.mk _ _ _ (meridianLink hc), ?_, ?_⟩
  · have h := mk_meridianLink_mem_span hc ℂ[T;T⁻¹] tUnit
    rw [hk] at h
    exact h
  set L₀ := (coreLink hc.1).map (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
    (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv
  have hL : ∀ p ∈ L₀.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (18 / 100) ^ 2 :=
    sq_lt_of_mem_image_coreLink hc.1
  have hb := isCrossGraph_meridianWave.isLevelLoop.map (isSideShear_alongShear (-1))
  obtain ⟨k₀, av₀⟩ := isStraightKnot_levelCurve (θ := 18 / 100) hb
    ⟨by norm_num, by norm_num⟩
  obtain ⟨ν₀, hν₀⟩ := exists_isStraightBand (n := n) k₀ av₀
  obtain ⟨k₁, av₁⟩ := isStraightKnot_levelCurve (θ := 18 / 100) isLevelLoop_meridianLoop
    ⟨by norm_num, by norm_num⟩
  obtain ⟨ν₁, hν₁⟩ := exists_isStraightBand (n := n) k₁ av₁
  have hd₀ : Disjoint L₀.image ν₀.image := hν₀.disjoint fun _ => hL
  have hd₁ : Disjoint L₀.image ν₁.image := hν₁.disjoint fun _ => hL
  have hiso := isIsotopic_union_levelCurve_of_moves levelMoves_meridianLoop hb
    ⟨by norm_num, by norm_num⟩ hL hν₀ hν₁ hd₀ hd₁
  obtain ⟨U, hU, h₀⟩ := exists_isMeridianExtension_union_topLoop isCrossGraph_meridianWave hL hν₀
    hd₀ tUnit
  have hF := (mk_map_union_meridianLink_isFramingMultiple hc hν₁ hd₁ tUnit).symm.trans
    ((Skein.IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic
      (Relation.EqvGen.symm _ _ hiso))).trans h₀)
  obtain ⟨u, hu, hclass⟩ := exists_toLocalized_eq_of_isFramingMultiple hF
  refine ⟨u, hu, ?_, ?_⟩
  · rw [Knot.toLocalized_mk, Knot.toLocalized_mk, Knot.localizedClass_meridianExtension _ hU]
      at hclass
    have hcores : loopMonomial ℂ[T;T⁻¹] tUnit ![a, 0, b] =
        SkeinAlgebra.mk TwicePuncturedDisc.orientation _ _ (coreLink hc.1) := by
      rw [mk_coreLink, hk, hl]
    rw [handlebodyClass_mk, hclass, map_smulₛₗ, hcores, handlebodyClass_mk, smul_comm]
  · rw [map_symm_mk_meridianLink hc evalNegOne evalNegOne_tUnit e he₀ he₁ he₂, hk, hl]

end Canon.PretzelTwoThree

end
