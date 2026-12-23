/-
Tests for strainers.
-/
import Canon.Published3.MetricGeometry.Strainer
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for strainers

The points `± eᵢ` strain the origin of `ℝᵏ`.  No point of the line has a strainer of two pairs, and
the end of a half-line has none of one pair.  The points strained by given pairs are an open set.
-/

namespace Published3.StrainerSanity

open MetricGeometry Real

/-- The pairs `(eᵢ, -eᵢ)` are a strainer at the origin of the Euclidean space, for every `δ > 0`. -/
theorem isStrainer_single {k : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    IsStrainer δ (fun i : Fin k => EuclideanSpace.single i (1 : ℝ)) (fun i => -EuclideanSpace.single
      i 1)
      (0 : EuclideanSpace ℝ (Fin k)) := by
  have h0 : ∀ i : Fin k, EuclideanSpace.single i (1 : ℝ) ≠ 0 := fun i h => by
    simpa using congrArg norm h
  have hn : ∀ i : Fin k, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i => by simp
  have horth : ∀ i j : Fin k, i ≠ j →
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0 := fun i j h
        => by
    simp [EuclideanSpace.inner_single_left, h]
  have hd : ∀ i j : Fin k, i ≠ j →
      ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1‖ ^ 2 = 2 := fun i j h => by
    rw [norm_sub_sq_real, hn, hn, horth i j h]
    norm_num
  have hs : ∀ i j : Fin k, i ≠ j →
      ‖EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1‖ ^ 2 = 2 := fun i j h => by
    rw [norm_add_sq_real, hn, hn, horth i j h]
    norm_num
  have hπ : ∀ {θ : ℝ}, θ = π / 2 → π / 2 - δ < θ := fun h => by linarith
  refine ⟨h0, fun i => neg_ne_zero.2 (h0 i), fun i => ?_, fun i j h => hπ ?_, fun i j h => hπ ?_,
    fun i j h => hπ ?_⟩
  · have h2 : ‖EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single i 1‖ = 2 := by
      rw [← two_smul ℝ, norm_smul, hn]
      norm_num
    rw [comparisonAngle, dist_zero_right, dist_zero_right, norm_neg, hn, dist_eq_norm,
      sub_neg_eq_add, h2]
    norm_num
    exact hδ
  · rw [comparisonAngle, dist_zero_right, dist_zero_right, hn, hn, dist_eq_norm, hd i j h]
    norm_num
  · rw [comparisonAngle, dist_zero_right, dist_zero_right, norm_neg, hn, hn, dist_eq_norm,
    sub_neg_eq_add,
      hs i j h]
    norm_num
  · rw [comparisonAngle, dist_zero_right, dist_zero_right, norm_neg, norm_neg, hn, hn, dist_eq_norm,
      neg_sub_neg, hd j i h.symm]
    norm_num

/-- On the line two points on the same side of `p` have the comparison angle `0`. -/
theorem comparisonAngle_line {a p b : ℝ} (h : 0 < (a - p) * (b - p))
    : comparisonAngle a p b = 0 := by
  have h1 : dist a p * dist b p = (a - p) * (b - p) := by
    rw [Real.dist_eq, Real.dist_eq, ← abs_mul, abs_of_pos h]
  rw [comparisonAngle, mul_assoc, h1, Real.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    sq_abs, show ((a - p) ^ 2 + (b - p) ^ 2 - (a - b) ^ 2) / (2 * ((a - p) * (b - p))) = 1 by
      rw [div_eq_one_iff_eq (by positivity)]; ring, arccos_one]

/-- No point of the line has a strainer of two pairs. -/
theorem not_isStrainer_line {δ : ℝ} (hδ : δ ≤ π / 2) (a b : Fin 2 → ℝ) (p : ℝ) :
    ¬ IsStrainer δ a b p := by
  intro h
  have key : ∀ {x y : ℝ}, x ≠ p → y ≠ p → 0 < comparisonAngle x p y → (x - p) * (y - p) < 0 :=
    fun hx hy hxy => lt_of_le_of_ne (not_lt.1 fun h' => hxy.ne' (comparisonAngle_line h'))
      (mul_ne_zero (sub_ne_zero.2 hx) (sub_ne_zero.2 hy))
  have h1 := key (h.left_ne 0) (h.right_ne 0) (by linarith [h.opposite 0, pi_pos])
  have h2 := key (h.left_ne 0) (h.left_ne 1) (by linarith [h.left_left 0 1 zero_ne_one])
  have h3 := key (h.left_ne 1) (h.right_ne 0) (by linarith [h.left_right 1 0 one_ne_zero])
  nlinarith [mul_pos_of_neg_of_neg h1 h2, sq_nonneg (a 0 - p), mul_self_pos.2 (sub_ne_zero.2
    (h.left_ne 0))]

/-- The end of a half-line has no strainer of one pair. -/
theorem not_isStrainer_halfLine {δ : ℝ} (hδ : δ ≤ π) (a b : Fin 1 → Set.Ici (0 : ℝ)) :
    ¬ IsStrainer δ a b ⟨0, Set.self_mem_Ici⟩ := by
  intro h
  have ha : (0 : ℝ) < a 0 := lt_of_le_of_ne (a 0).2 fun e => h.left_ne 0 (Subtype.ext e.symm)
  have hb : (0 : ℝ) < b 0 := lt_of_le_of_ne (b 0).2 fun e => h.right_ne 0 (Subtype.ext e.symm)
  have h1 : comparisonAngle (a 0) ⟨0, Set.self_mem_Ici⟩ (b 0) = comparisonAngle (a 0 : ℝ) 0 (b 0) :=
    rfl
  have h2 := h.opposite 0
  rw [h1, comparisonAngle_line (by simpa using mul_pos ha hb)] at h2
  linarith

variable {X : Type} [MetricSpace X] {k : ℕ} {δ : ℝ} {a b : Fin k → X} {p : X}

/-- The two points of each pair may be exchanged. -/
theorem isStrainer_swap (h : IsStrainer δ a b p) : IsStrainer δ b a p := by
  have hc : ∀ x y : X, comparisonAngle x p y = comparisonAngle y p x := fun x y => by
    rw [comparisonAngle, comparisonAngle, dist_comm x y, add_comm, mul_right_comm]
  exact ⟨h.right_ne, h.left_ne, fun i => hc _ _ ▸ h.opposite i, h.right_right,
    fun i j hij => hc _ _ ▸ h.left_right j i hij.symm, h.left_left⟩

/-- A point between `a` and `b` is strained by this pair. -/
theorem isStrainer_of_between {a b p : X} (hδ : 0 < δ) (ha : a ≠ p) (hb : b ≠ p)
    (h : dist a p + dist p b = dist a b) : IsStrainer δ ![a] ![b] p := by
  have h1 := dist_pos.2 ha
  have h2 := dist_pos.2 hb
  refine ⟨fun i => by simpa, fun i => by simpa, fun i => ?_, fun i j hij => absurd
    (Subsingleton.elim i j) hij,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun i j hij => absurd (Subsingleton.elim i j)
      hij⟩
  simp only [Matrix.cons_val_fin_one]
  rw [comparisonAngle, ← h, dist_comm p b, show (dist a p ^ 2 + dist b p ^ 2 - (dist a p + dist b p)
    ^ 2) /
    (2 * dist a p * dist b p) = -1 by field_simp; ring, arccos_neg_one]
  linarith

/-- The points that are strained by given pairs are an open set. -/
theorem isOpen_setOf_isStrainer (δ : ℝ) (a b : Fin k → X) : IsOpen {p | IsStrainer δ a b p} := by
  have hc : ∀ (x y : X) (t : ℝ), IsOpen {p | x ≠ p ∧ y ≠ p ∧ t < comparisonAngle x p y} := fun x y t
    => by
    have hU : IsOpen {p : X | x ≠ p ∧ y ≠ p} :=
      (isOpen_ne_fun continuous_const continuous_id).inter (isOpen_ne_fun continuous_const
        continuous_id)
    have hf : ContinuousOn (fun p => comparisonAngle x p y) {p : X | x ≠ p ∧ y ≠ p} :=
      continuous_arccos.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
        mul_ne_zero (mul_ne_zero two_ne_zero (dist_pos.2 hp.1).ne') (dist_pos.2 hp.2).ne')
    have := hf.isOpen_inter_preimage hU (isOpen_Ioi (a := t))
    convert this using 1
    ext p
    simp [and_assoc]
  have : {p | IsStrainer δ a b p} = (⋂ i, {p | a i ≠ p ∧ b i ≠ p ∧ π - δ < comparisonAngle (a i) p
    (b i)}) ∩
      (⋂ i, ⋂ j, {p | i ≠ j → a i ≠ p ∧ a j ≠ p ∧ π / 2 - δ < comparisonAngle (a i) p (a j)}) ∩
      (⋂ i, ⋂ j, {p | i ≠ j → a i ≠ p ∧ b j ≠ p ∧ π / 2 - δ < comparisonAngle (a i) p (b j)}) ∩
      ⋂ i, ⋂ j, {p | i ≠ j → b i ≠ p ∧ b j ≠ p ∧ π / 2 - δ < comparisonAngle (b i) p (b j)} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨⟨fun i => ⟨h.left_ne i, h.right_ne i, h.opposite i⟩,
      fun i j hij => ⟨h.left_ne i, h.left_ne j, h.left_left i j hij⟩⟩,
      fun i j hij => ⟨h.left_ne i, h.right_ne j, h.left_right i j hij⟩⟩,
      fun i j hij => ⟨h.right_ne i, h.right_ne j, h.right_right i j hij⟩⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨fun i => (h1 i).1, fun i => (h1 i).2.1, fun i => (h1 i).2.2,
        fun i j hij => (h2 i j hij).2.2, fun i j hij => (h3 i j hij).2.2,
        fun i j hij => (h4 i j hij).2.2⟩⟩
  have hi : ∀ {P : Prop} {q : X → Prop}, IsOpen {p | q p} → IsOpen {p | P → q p} := fun {P q} h
    => by
    by_cases hP : P
    · simpa [hP] using h
    · simp [hP]
  rw [this]
  exact (((isOpen_iInter_of_finite fun i => hc _ _ _).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => hi (hc _ _ _))).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => hi (hc _ _ _))).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => hi (hc _ _ _))

end Published3.StrainerSanity
