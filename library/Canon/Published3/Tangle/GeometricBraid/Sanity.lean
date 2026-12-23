/-
Tests of the tangles of geometric braids.
-/
import Canon.Lemmas.Tangle.BlackboardFrame
import Canon.Published3.Tangle.GeometricBraid
import Canon.Tangle.BraidSet
import Canon.Tangle.FramedElementary

/-!
# Tests for the tangles of geometric braids

* The points of the tangle are those of the graphs, whatever the directions of the strands.
* In a box of unit width the tangle is a braid in the sense of Chmutov, Duzhin and Mostovoy.
* Points that do not move give the parallel strands `TangleB.strands w`, and two points that change
  places give the elementary tangles `TangleB.crossing`.
* With the angle zero the framing is the blackboard framing, and the straight strand whose framing
  makes `m` full turns is `FramedTangleB.twist m`.
-/

namespace Published3.GeometricBraidSanity

open Set TangleB IsSmoothBraid
open scoped ContDiff

noncomputable section

variable {n : ℕ} {W H : ℝ} {P Q : Fin n → ℝ} {γ : Fin n → ℝ → ℂ}

/-! ### The points of the tangle -/

/-- The points of the tangle are the points of the graphs. -/
theorem mem_carrier_tangle (hW : 0 < W) (hH : 0 < H)
    (h : IsSmoothBraid (Ioo 0 W ×ℂ Ioo (-1) 1) (fun i => (P i : ℂ)) (fun i => (Q i : ℂ)) γ)
    (down : Fin n → Bool) (p : ℝ × ℝ × ℝ) : p ∈ (h.tangle hW hH down).carrier ↔
      ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, p = ((γ i t).re, (γ i t).im, H * t) := by
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨i, _, Curve.directed_param_mem (!down i) ht, rfl⟩
    · exact (mem_iUnion.1 hp).elim fun j => j.elim0
  · rintro ⟨i, t, ht, rfl⟩
    refine Or.inl (mem_iUnion.2 ⟨i, if !down i then t else 1 - t,
      Curve.directed_param_mem (!down i) ht, ?_⟩)
    change strandCurve H (γ i) _ = strandCurve H (γ i) t
    congr 1
    cases down i <;> simp

/-- In a box of unit width the tangle is a braid in the sense of Chmutov, Duzhin and Mostovoy. -/
theorem isBraidSet_tangle (hH : 0 < H) {x : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (h : IsSmoothBraid (Ioo 0 1 ×ℂ Ioo (-1) 1) (fun i => (x (σ i) : ℂ)) (fun i => (x i : ℂ)) γ)
    (down : Fin n → Bool) : IsBraidSet 0 1 0 H x σ (h.tangle one_pos hH down).carrier := by
  refine ⟨sub_zero 1, h.tangle one_pos hH down, (sub_zero 1).symm, (sub_zero H).symm, ?_, ?_, ?_⟩
  · have h0 : (fun q : ℝ × ℝ × ℝ => q + (0, 0, 0)) = id := funext fun q => add_zero q
    rw [h0, image_id]
  · intro i
    have h0 : strandCurve H (γ i) 0 = (x (σ i), 0, 0) := by simp [strandCurve, h.apply_zero]
    have h1 : strandCurve H (γ i) 1 = (x i, 0, H) := by simp [strandCurve, h.apply_one]
    change ({Curve.directed _ (strandCurve H (γ i)) 0 + (0, 0, 0),
      Curve.directed _ (strandCurve H (γ i)) 1 + (0, 0, 0)} : Set (ℝ × ℝ × ℝ)) = _
    rw [Curve.directed_zero, Curve.directed_one]
    cases down i
    · simp [h0, h1, pair_comm]
    · simp [h0, h1]
  · exact fun i t _ => strandCurve_deriv_ne_zero hH.ne' (h.contDiff i) _ t

/-! ### Examples -/

/-- Points that stand still at the places `1/2, 3/2, …` of the real line. -/
theorem isSmoothBraid_standing (n : ℕ) :
    IsSmoothBraid (Ioo 0 (max 1 (n : ℝ)) ×ℂ Ioo (-1) 1)
      (fun i : Fin n => ((1 / 2 + (i : ℕ) : ℝ) : ℂ)) (fun i => ((1 / 2 + (i : ℕ) : ℝ) : ℂ))
      fun i _ => ((1 / 2 + (i : ℕ) : ℝ) : ℂ) where
  contDiff _ := contDiff_const
  apply_zero _ := rfl
  apply_one _ := rfl
  injective _ _ i j h := by
    have h1 : 1 / 2 + ((i : ℕ) : ℝ) = 1 / 2 + (j : ℕ) := Complex.ofReal_injective h
    exact Fin.ext (by exact_mod_cast add_left_cancel h1)
  mem _ _ i := by
    have h := Curve.offset_mem (c := 1 / 2) (by norm_num) (by norm_num) i
    exact ⟨⟨h.1, h.2⟩, by simp⟩

/-- Points that stand still give parallel vertical strands. -/
theorem tangle_standing (w : List Bool) :
    (isSmoothBraid_standing w.length).tangle (lt_max_of_lt_left one_pos) one_pos w.get =
      TangleB.strands w := by
  have h : (fun i : Fin w.length => Curve.directed (!w.get i)
      (strandCurve 1 fun _ => ((1 / 2 + (i : ℕ) : ℝ) : ℂ))) =
        fun i : Fin w.length => Curve.strand (1 / 2 + (i : ℕ)) 1 (w.get i) := by
    funext i t
    cases h : w.get i <;> simp [Curve.directed, Curve.strand, strandCurve]
  unfold IsSmoothBraid.tangle TangleB.strands
  congr 1

/-- Two points that change places. -/
def exchange (pos : Bool) : Fin 2 → ℝ → ℂ :=
  ![fun t => ⟨1 / 2 + 1 * Curve.smoothStep t,
      crossSign pos * (Curve.smoothStep t * (1 - Curve.smoothStep t))⟩,
    fun t => ⟨3 / 2 + -1 * Curve.smoothStep t,
      -crossSign pos * (Curve.smoothStep t * (1 - Curve.smoothStep t))⟩]

/-- The two points that change places do not meet. -/
theorem isSmoothBraid_exchange (pos : Bool) :
    IsSmoothBraid (Ioo 0 2 ×ℂ Ioo (-1) 1) (fun i => ((![1 / 2, 3 / 2] i : ℝ) : ℂ))
      (fun i => ((![3 / 2, 1 / 2] i : ℝ) : ℂ)) (exchange pos) where
  contDiff := by
    have h := Curve.smoothStep_contDiff
    have h1 : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        ContDiff ℝ ∞ fun t => (⟨f t, g t⟩ : ℂ) := fun f g hf hg =>
      Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
    exact Fin.forall_fin_two.2 ⟨h1 _ _ (contDiff_const.add (contDiff_const.mul h))
        (contDiff_const.mul (h.mul (contDiff_const.sub h))),
      h1 _ _ (contDiff_const.add (contDiff_const.mul h))
        (contDiff_const.mul (h.mul (contDiff_const.sub h)))⟩
  apply_zero := by
    have h : Curve.smoothStep 0 = 0 := Curve.smoothStep_of_le (by norm_num)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      · apply Complex.ext <;> simp [exchange, h]
  apply_one := by
    have h : Curve.smoothStep 1 = 1 := Curve.smoothStep_of_ge (by norm_num)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      · apply Complex.ext <;> norm_num [exchange, h]
  injective t _ := by
    have h : exchange pos 0 t ≠ exchange pos 1 t := fun h =>
      Curve.crossArc_ne (a := 1 / 2) (a' := 3 / 2) (d := 1) (d' := -1) (by norm_num) (by norm_num)
        (crossSign_ne_neg pos) t t (Prod.ext (congrArg Complex.re h)
          (Prod.ext (congrArg Complex.im h) rfl))
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h
    · exact absurd hij.symm h
    · rfl
  mem t _ := by
    have h0 := Curve.smoothStep_nonneg t
    have h1 := Curve.smoothStep_le_one t
    refine Fin.forall_fin_two.2 ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · change 0 < 1 / 2 + 1 * Curve.smoothStep t
      linarith
    · change 1 / 2 + 1 * Curve.smoothStep t < 2
      linarith
    · change crossSign pos * (Curve.smoothStep t * (1 - Curve.smoothStep t)) ∈ Ioo (-1 : ℝ) 1
      cases pos <;> constructor <;> simp only [crossSign] <;> norm_num <;> nlinarith
    · change 0 < 3 / 2 + -1 * Curve.smoothStep t
      linarith
    · change 3 / 2 + -1 * Curve.smoothStep t < 2
      linarith
    · change -crossSign pos * (Curve.smoothStep t * (1 - Curve.smoothStep t)) ∈ Ioo (-1 : ℝ) 1
      cases pos <;> constructor <;> simp only [crossSign] <;> norm_num <;> nlinarith

/-- Two points that change places give the elementary tangles with one crossing. -/
theorem tangle_exchange (pos up₀ up₁ : Bool) :
    (isSmoothBraid_exchange pos).tangle two_pos one_pos ![!up₀, !up₁] = crossing pos up₀ up₁ := by
  have h : (fun i : Fin 2 => Curve.directed (!(![!up₀, !up₁] : Fin 2 → Bool) i)
      (strandCurve 1 (exchange pos i))) =
        ![Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign pos)),
          Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign pos))] := by
    funext i t
    fin_cases i
    · cases up₀ <;> simp [Curve.directed, Curve.crossArc, strandCurve, exchange]
    · cases up₁ <;> simp [Curve.directed, Curve.crossArc, strandCurve, exchange]
  unfold IsSmoothBraid.tangle TangleB.crossing
  congr 1

/-- With the angle zero the framing is the blackboard framing. -/
theorem isBlackboard_framedTangle (hW : 0 < W) (hH : 0 < H)
    (h : IsSmoothBraid (Ioo 0 W ×ℂ Ioo (-1) 1) (fun i => (P i : ℂ)) (fun i => (Q i : ℂ)) γ)
    (down : Fin n → Bool) :
    (h.framedTangle hW hH (θ := fun _ _ => 0) (fun _ => contDiff_const) (fun _ => Real.cos_zero)
      (fun _ => Real.cos_zero) down).IsBlackboard := by
  refine ⟨fun i t _ => ?_, fun j => j.elim0⟩
  change (Real.sin 0, -Real.cos 0, (0 : ℝ)) = _
  exact frame_eq Real.cos_zero

/-- The straight strand whose framing makes `m` full turns is `FramedTangleB.twist m`. -/
theorem framedTangle_twist (m : ℤ) :
    (isSmoothBraid_standing 1).framedTangle (lt_max_of_lt_left one_pos) one_pos
      (θ := fun _ t => -(2 * Real.pi * m * Curve.smoothStep (1 - t)))
      (fun _ => (contDiff_const.mul
        (Curve.smoothStep_contDiff.comp (contDiff_const.sub contDiff_id))).neg)
      (fun _ => by
        rw [Real.cos_neg, Curve.smoothStep_of_ge (by norm_num), mul_one, mul_comm]
        exact Real.cos_int_mul_two_pi m)
      (fun _ => by
        rw [Real.cos_neg, Curve.smoothStep_of_le (by norm_num), mul_zero, Real.cos_zero])
      (fun _ => true) = FramedTangleB.twist m := by
  have hext : ∀ T T' : FramedTangleB 1 0, T.toTangleB = T'.toTangleB → T.arcFrame = T'.arcFrame →
      T = T' := by
    rintro ⟨T, f, g, _⟩ ⟨T', f', g', _⟩ rfl rfl
    obtain rfl : g = g' := funext fun j => j.elim0
    rfl
  refine hext _ _ ?_ ?_
  · have h : (fun _ : Fin 1 => true) = [true].get := funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl
    change (isSmoothBraid_standing 1).tangle _ _ (fun _ => true) = _
    rw [h]
    exact tangle_standing [true]
  · funext i t
    simp [IsSmoothBraid.framedTangle, FramedTangleB.twist, Curve.directed, Curve.turningFrame]

/-- After a quarter turn the framing vector points in the direction of the `x`-axis. -/
theorem framedTangle_quarter_turn :
    ((isSmoothBraid_standing 1).framedTangle (lt_max_of_lt_left one_pos) one_pos
      (θ := fun _ t => 2 * Real.pi * t) (fun _ => contDiff_const.mul contDiff_id)
      (fun _ => by simp) (fun _ => by simp) (fun _ => false)).arcFrame 0 (1 / 4) = (1, 0, 0) := by
  have h : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  change (Real.sin (2 * Real.pi * (1 / 4)), -Real.cos (2 * Real.pi * (1 / 4)), (0 : ℝ)) = _
  rw [h, Real.sin_pi_div_two, Real.cos_pi_div_two, neg_zero]

end

end Published3.GeometricBraidSanity
