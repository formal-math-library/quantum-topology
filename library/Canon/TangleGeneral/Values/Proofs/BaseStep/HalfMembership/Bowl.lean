import Canon.TangleGeneral.Values.Proofs.Hemispheres.GaussLabel
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Glue
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Split

/-!
# Bowls over a plane

A profile on the plane of the last two directions, plus a positive multiple of the square of the
distance in the sphere coordinates before them, cuts out a bowl.  It is a tangle labelled in the
half around the lower pole over boxes whose earlier windows lie off it, in which its middle is off
the windows of the first direction of the plane and moves in that direction over those of the
second, and whose horizontal middle points lie below.  Zigzags and the lower hemisphere are bowls.

## Main definitions

* `TangleGeneral.Values.Bowl l`: a profile and a gain; it is read with `m` coordinates before the
  plane, for any `m`.
* `TangleGeneral.Values.Bowl.IsClear`: the conditions on the boxes.
* `TangleGeneral.Values.Bowl.simplex`: the labelled tangle.

## Main results

* `TangleGeneral.Values.Bowl.simplex_mem_halfSub`: **bowls are tangles of the lower half.**
* `TangleGeneral.Values.Bowl.reindex_simplex`, `spatial_simplex_congr`: naturality.
-/

open CategoryTheory Simplicial Opposite Set Metric HigherBord HigherTangle TangleGeneral.Labels
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable (c m : ℕ)

/-- The sphere coordinates before the plane. -/
abbrev bowlAxis (k : Fin m) : Fin (c + 1 + (m + 1)) :=
  sphereAxis c k.castSucc.castSucc

/-- The first direction of the plane. -/
abbrev spaceAxis : Fin (c + 1 + (m + 1)) :=
  sphereAxis c (Fin.last m).castSucc

/-- The second direction of the plane. -/
abbrev timeAxis : Fin (c + 1 + (m + 1)) :=
  sphereAxis c (Fin.last (m + 1))

/-- A profile on the plane and a gain in the sphere coordinates before it, with parameters. -/
structure Bowl (l : ℕ) where
  /-- The profile. -/
  profile : (ℝ × ℝ) × (Fin (l + 1) → ℝ) → ℝ
  /-- The gain. -/
  gain : (Fin (l + 1) → ℝ) → ℝ
  /-- The profile is smooth. -/
  contDiff_profile : ContDiff ℝ ∞ profile
  /-- The gain is smooth. -/
  contDiff_gain : ContDiff ℝ ∞ gain
  /-- The gain is positive. -/
  gain_pos : ∀ s : ExtSimplex l, 0 < gain s.1

namespace Bowl

variable {c m} {l n : ℕ} (B : Bowl l)

/-- The equation of a bowl. -/
def eqn (c m : ℕ) (q : (Fin (c + 1 + (m + 1)) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  B.profile ((q.1 (spaceAxis c m), q.1 (timeAxis c m)), q.2) +
    B.gain q.2 * ∑ k, q.1 (bowlAxis c m k) ^ 2

/-- It is smooth. -/
theorem contDiff_eqn : ContDiff ℝ ∞ (B.eqn c m) := by
  have h₁ := B.contDiff_profile
  have h₂ := B.contDiff_gain
  unfold eqn
  fun_prop

/-- The derivative of the profile along a direction of the plane. -/
def slope (v p : ℝ × ℝ) (s : Fin (l + 1) → ℝ) : ℝ :=
  fderiv ℝ B.profile (p, s) (v, 0)

/-- The middle of a point in the plane. -/
abbrev middle (q : (Fin (c + 1 + (m + 1)) → ℝ) × ExtSimplex l) : ℝ × ℝ :=
  (q.1 (spaceAxis c m), q.1 (timeAxis c m))

/-- The gradient: twice the gain times the coordinates, then the slopes of the profile. -/
theorem gradient_eqn (q : (Fin (c + 1 + (m + 1)) → ℝ) × ExtSimplex l) :
    (∀ k, gradient (B.eqn c m) q (bowlAxis c m k) =
        B.gain q.2.1 * (2 * q.1 (bowlAxis c m k))) ∧
      gradient (B.eqn c m) q (spaceAxis c m) = B.slope (1, 0) (middle q) q.2.1 ∧
      gradient (B.eqn c m) q (timeAxis c m) = B.slope (0, 1) (middle q) q.2.1 := by
  have hP : HasFDerivAt B.profile (fderiv ℝ B.profile (middle q, q.2.1)) (middle q, q.2.1) :=
    (B.contDiff_profile.differentiable (by simp) _).hasFDerivAt
  have hG : HasFDerivAt B.gain (fderiv ℝ B.gain q.2.1) q.2.1 :=
    (B.contDiff_gain.differentiable (by simp) _).hasFDerivAt
  let p : Fin (c + 1 + (m + 1)) →
      (Fin (c + 1 + (m + 1)) → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  have hd : HasFDerivAt (B.eqn c m) _ (q.1, q.2.1) :=
    (HasFDerivAt.comp (g := B.profile) (q.1, q.2.1) hP (((p (spaceAxis c m)).hasFDerivAt.prodMk
      (p (timeAxis c m)).hasFDerivAt).prodMk hasFDerivAt_snd)).add
    ((HasFDerivAt.comp (g := B.gain) (q.1, q.2.1) hG hasFDerivAt_snd).mul
      (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
        (p (bowlAxis c m k)).hasFDerivAt.pow 2))
  simp only [gradient, hd.fderiv]
  have hne : ∀ k : Fin m, bowlAxis c m k ≠ spaceAxis c m ∧ bowlAxis c m k ≠ timeAxis c m :=
    fun k ↦ ⟨Fin.ne_of_val_ne (by simp [sphereAxis]; omega),
      Fin.ne_of_val_ne (by simp [sphereAxis]; omega)⟩
  have hst : spaceAxis c m ≠ timeAxis c m := Fin.ne_of_val_ne (by simp [sphereAxis])
  have hinj : ∀ k k', bowlAxis c m k = bowlAxis c m k' ↔ k = k' := fun k k' ↦
    ⟨fun e ↦ Fin.ext (by simpa [sphereAxis] using e), fun e ↦ e ▸ rfl⟩
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · simp [p, Pi.single_apply, hinj, (hne k).1.symm, (hne k).2.symm]
    exact map_zero _
  · simp [p, slope, middle, hst.symm, fun k ↦ (hne k).1]
  · simp [p, slope, middle, hst, fun k ↦ (hne k).2]

variable {K K' : Fin (c + 1 + (m + 1)) → ℕ} (I : ∀ i, IntSimplex (K i) l)

/-- A point of the plane lies in the spans of its two directions. -/
def InSpan (p : ℝ × ℝ) (s : ExtSimplex l) : Prop :=
  ((I (spaceAxis c m)).a 0 s < p.1 ∧ p.1 < (I (spaceAxis c m)).b (Fin.last _) s) ∧
    (I (timeAxis c m)).a 0 s < p.2 ∧ p.2 < (I (timeAxis c m)).b (Fin.last _) s

/-- The boxes over which a bowl is a tangle of the lower half. -/
structure IsClear : Prop where
  /-- Windows of the first directions of space miss the origin. -/
  fixed : ∀ (i : Fin (c + 1 + (m + 1))), (i : ℕ) < c → ∀ t s,
    ¬((I i).a t s ≤ 0 ∧ 0 ≤ (I i).b t s)
  /-- Windows before the plane lie off the bowl. -/
  outer : ∀ k t s,
    (I (bowlAxis c m k)).b t s ≤ -(3 / 4) ∨ 3 / 4 ≤ (I (bowlAxis c m k)).a t s
  /-- Over the spans the profile is not too low. -/
  small : ∀ p s, InSpan I p s → -B.profile (p, s.1) < 9 / 16 * B.gain s.1
  /-- The middle lies over no window of the first direction. -/
  avoid : ∀ p s, InSpan I p s → ∀ x, (I (spaceAxis c m)).a x s ≤ p.1 →
    p.1 ≤ (I (spaceAxis c m)).b x s → B.profile (p, s.1) ≠ 0
  /-- Over windows of the second it moves in the first. -/
  transverse : ∀ p s, InSpan I p s → ∀ x, (I (timeAxis c m)).a x s ≤ p.2 →
    p.2 ≤ (I (timeAxis c m)).b x s → B.profile (p, s.1) = 0 → B.slope (1, 0) p s.1 ≠ 0
  /-- Its horizontal points lie below. -/
  southern : ∀ p s, InSpan I p s → B.profile (p, s.1) = 0 → B.slope (1, 0) p s.1 = 0 →
    B.slope (0, 1) p s.1 < 0

variable {B I}

/-- Selected windows are clear. -/
theorem IsClear.reindex (h : B.IsClear I) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    B.IsClear fun i ↦ (I i).reindex (g i) := by
  have hs : ∀ p s, InSpan (fun i ↦ (I i).reindex (g i)) p s → InSpan I p s :=
    fun p s ⟨⟨h₁, h₂⟩, h₃, h₄⟩ ↦
      ⟨⟨((I _).a_mono 0 _ (Fin.zero_le _) s).trans_lt h₁,
        h₂.trans_le ((I _).b_mono _ _ (Fin.le_last _) s)⟩,
      ((I _).a_mono 0 _ (Fin.zero_le _) s).trans_lt h₃,
        h₄.trans_le ((I _).b_mono _ _ (Fin.le_last _) s)⟩
  exact ⟨fun i hi t ↦ h.fixed i hi _, fun k t ↦ h.outer k _, fun p s hp ↦ h.small p s (hs p s hp),
    fun p s hp x ↦ h.avoid p s (hs p s hp) _, fun p s hp x ↦ h.transverse p s (hs p s hp) _,
    fun p s hp ↦ h.southern p s (hs p s hp)⟩

variable (h : B.IsClear I) {q : (Fin (c + 1 + (m + 1)) → ℝ) × ExtSimplex l}
  (hq : IsZero I (B.eqn c m) q)

include hq in
/-- The middle of a point lies in the spans. -/
theorem inSpan_middle : InSpan I (middle q) q.2 :=
  ⟨hq.2.2 _, hq.2.2 _⟩

include hq in
/-- On the bowl the profile is minus the gain times the square of the distance. -/
theorem profile_middle :
    B.profile (middle q, q.2.1) = -(B.gain q.2.1 * ∑ k, q.1 (bowlAxis c m k) ^ 2) :=
  eq_neg_of_add_eq_zero_left hq.2.1

include h hq in
/-- The sphere coordinates before the plane are small. -/
theorem abs_lt_of_isZero (k : Fin m) :
    -(3 / 4) < q.1 (bowlAxis c m k) ∧ q.1 (bowlAxis c m k) < 3 / 4 := by
  have h₁ := h.small _ _ (inSpan_middle hq)
  rw [profile_middle hq, neg_neg, mul_comm] at h₁
  have h₂ := lt_of_mul_lt_mul_of_nonneg_right h₁ (B.gain_pos q.2).le
  exact abs_lt_of_sq_lt_sq' ((Finset.single_le_sum
    (f := fun j ↦ q.1 (bowlAxis c m j) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ k)).trans_lt (h₂.trans_eq (by norm_num))) (by norm_num)

include hq in
/-- Where the middle is off the zeros of the profile the gradient has a component before the
plane. -/
theorem exists_bowlAxis_ne (hp : B.profile (middle q, q.2.1) ≠ 0) :
    ∃ k, gradient (B.eqn c m) q (bowlAxis c m k) ≠ 0 := by
  by_contra hne
  push Not at hne
  refine hp ((profile_middle hq).trans ?_)
  have h₀ : ∀ k, q.1 (bowlAxis c m k) = 0 := fun k ↦ by
    have := hne k
    rw [(B.gradient_eqn q).1] at this
    simpa [(B.gain_pos q.2).ne'] using this
  simp [h₀]

variable (B I) in
/-- **The bowl as an equation.** -/
def equation (h : B.IsClear I) : Equation c (m + 1) l K where
  I := I
  eqn := B.eqn c m
  contDiff_eqn := B.contDiff_eqn
  exists_gradient_ne_zero q hq := by
    by_cases hp : B.profile (middle q, q.2.1) = 0
    · by_cases hs : B.slope (1, 0) (middle q) q.2.1 = 0
      · exact ⟨timeAxis c m, Nat.le_add_right c _, (B.gradient_eqn q).2.2.trans_ne
          (h.southern _ _ (inSpan_middle hq) hp hs).ne⟩
      · exact ⟨spaceAxis c m, Nat.le_add_right c _, (B.gradient_eqn q).2.1.trans_ne hs⟩
    · obtain ⟨k, hk⟩ := exists_bowlAxis_ne hq hp
      exact ⟨bowlAxis c m k, Nat.le_add_right c _, hk⟩
  cut q hq i t h₁ h₂ := by
    rcases lt_or_ge (i : ℕ) c with hi | hi
    · have hz := hq.1 ⟨i, hi⟩
      rw [show fixedAxis (n := m + 1) ⟨(i : ℕ), hi⟩ = i from Fin.ext rfl] at hz
      rw [hz] at h₁ h₂
      exact absurd ⟨h₁, h₂⟩ (h.fixed _ hi t q.2)
    obtain ⟨i, rfl⟩ := exists_sphereAxis hi
    induction i using Fin.lastCases with
    | last =>
      by_cases hp : B.profile (middle q, q.2.1) = 0
      · exact ⟨spaceAxis c m, Nat.le_add_right c _, Fin.lt_def.2 (by simp [sphereAxis]),
          (B.gradient_eqn q).2.1.trans_ne (h.transverse _ _ (inSpan_middle hq) t h₁ h₂ hp)⟩
      · obtain ⟨k, hk⟩ := exists_bowlAxis_ne hq hp
        exact ⟨bowlAxis c m k, Nat.le_add_right c _,
          Fin.lt_def.2 (by simp [sphereAxis]), hk⟩
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        obtain ⟨k, hk⟩ := exists_bowlAxis_ne hq (h.avoid _ _ (inSpan_middle hq) t h₁ h₂)
        exact ⟨bowlAxis c m k, Nat.le_add_right c _, Fin.lt_def.2 (by simp [sphereAxis]), hk⟩
      | cast i =>
        obtain ⟨h₃, h₄⟩ := abs_lt_of_isZero h hq i
        rcases h.outer i t q.2 with h' | h' <;> linarith

variable (B I) in
/-- **The bowl labelled by the directions of its gradient.** -/
def simplex (h : B.IsClear I) : LabelledSimplex (pathStart (spherePlane c (m + 1))) K l :=
  (B.equation I h).gaussSimplex

/-- **Selected windows give the bowl over them.** -/
theorem reindex_simplex (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    (B.simplex I h).reindex g = B.simplex _ (h.reindex g) :=
  (B.equation I h).reindex_gaussSimplex g

/-- **Pullbacks of bowls with equal profiles, gains and windows are equal.** -/
theorem spatial_simplex_congr {l' : ℕ} {B' : Bowl l'} {I' : ∀ i, IntSimplex (K i) l'}
    (h' : B'.IsClear I') (f : Fin (n + 1) → Fin (l + 1)) (f' : Fin (n + 1) → Fin (l' + 1))
    (eI : ∀ i, (I i).spatial f = (I' i).spatial f')
    (eP : ∀ p (s : ExtSimplex n),
      B.profile (p, (ExtSimplex.map f s).1) = B'.profile (p, (ExtSimplex.map f' s).1))
    (eG : ∀ s : ExtSimplex n, B.gain (ExtSimplex.map f s).1 = B'.gain (ExtSimplex.map f' s).1) :
    (B.simplex I h).spatial f = (B'.simplex I' h').spatial f' :=
  Equation.gaussSimplex_congr f f' eI fun y s ↦ by
    change B.profile _ + _ * _ = B'.profile _ + _ * _
    rw [eP, eG]

end Bowl

/-- **Bowls are tangles of the lower half.** -/
theorem Bowl.simplex_mem_halfSub {c m : ℕ} {K : (Fin (c + 1 + (m + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {B : Bowl L.unop.len}
    {I : ∀ i, IntSimplex (K.unop i).len L.unop.len} (h : B.IsClear I) :
    (halfSub c (m + 1) (southPole (m + 1))).Mem (K := K) (l := L) (B.simplex I h) := by
  intro q hn
  have hn' : ((B.equation I h).gaussDirection q).1 =
      EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ) := hn.trans (neg_neg _)
  have hq : IsZero I (B.eqn c m) (Equation.point q.1.1 q.1.2) := q.2
  have hw := (B.equation I h).gaussVector_ne_zero hq
  generalize hv : (B.equation I h).gaussVector (Equation.point q.1.1 q.1.2) = w at hw
  have e : w = ‖w‖ • EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ) := by
    rw [← hn']
    simp only [Equation.gaussDirection, hv]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
  have hg : ∀ i, gradient (B.eqn c m) (Equation.point q.1.1 q.1.2) (sphereAxis c i) =
      if i = Fin.last (m + 1) then ‖w‖ else 0 := fun i ↦ by
    change (B.equation I h).gaussVector (Equation.point q.1.1 q.1.2) i = _
    rw [hv, e]
    simp [PiLp.single_apply, norm_smul]
  have hp : B.profile (middle (Equation.point q.1.1 q.1.2), q.1.2.1) = 0 := by
    by_contra hp
    obtain ⟨k, hk⟩ := exists_bowlAxis_ne hq hp
    exact hk ((hg _).trans (if_neg (Fin.castSucc_ne_last _)))
  have hs := (B.gradient_eqn _).2.1.symm.trans
    ((hg (Fin.last m).castSucc).trans (if_neg (Fin.castSucc_ne_last _)))
  have ht := (B.gradient_eqn _).2.2.symm.trans ((hg (Fin.last (m + 1))).trans (if_pos rfl))
  have := h.southern _ _ (inSpan_middle hq) hp hs
  rw [ht] at this
  exact absurd this (not_lt.2 (norm_nonneg w))

end TangleGeneral.Values
