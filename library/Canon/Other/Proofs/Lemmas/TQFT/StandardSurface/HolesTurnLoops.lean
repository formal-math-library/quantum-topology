import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Action
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HolesTurnDiffeo

/-!
# Half turns of consecutive holes on the fundamental group

A half turn about the first `j` holes takes a path which enters their disc from the left through
the near half of the annulus to its right end, and exchanges the two sides of the axis inside.
Hence it takes the loops around and across the first hole to those around and across the `j`-th,
carried back to the base point along the near side.

## Main results

* `Canon.StandardSurface.loopAction_holesTurnDiffeo_switch`: the images of the switches at the
  right of the first hole;
* `Canon.StandardSurface.loopAction_holesTurnDiffeo_x`,
  `Canon.StandardSurface.loopAction_holesTurnDiffeo_s`: the images of the loops of the first hole.
-/

noncomputable section

open Set
open scoped Topology unitInterval Manifold
open Path.Homotopic.Quotient (mk)
open Canon.SurfaceWord Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g i j : ℕ}

/-- A turned lifted point is the lift of the turned point. -/
theorem holesTurnDiffeo_lift (h : i < j) (hj : j ≤ g) (n : ℤ) (b : Bool) {w : ℝ × ℝ}
    (hw : InRegion g w) :
    holesTurnDiffeo g h hj n (lift g b w) = lift g b (holesTurn i j n w) := by
  have hp : plane (lift g b w) = w := by simp [plane, incl_lift b hw]
  refine (lift_plane (b := b) ?_).symm.trans ?_
  · simp [incl_holesTurnDiffeo, incl_lift b hw, ← mul_assoc, Real.sqrt_nonneg]
  · congr 1
    simp [plane, incl_holesTurnDiffeo, incl_lift b hw]

/-- A half turn about the first holes moves no point of the axis left of its disc to the far
side. -/
theorem holesTurn_one_snd_nonpos (h : 0 < j) {x : ℝ} (hx : x ≤ 17 / 10) :
    (holesTurn 0 j 1 (x, 0)).2 ≤ 0 := by
  have hc : 3 ≤ centreBetween 0 j := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast h
    simp [centreBetween]; linarith
  simp only [holesTurn, zero_mul, add_zero]
  refine mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;>
    simp only [holesAngle, Int.cast_one, mul_one]
  · exact mul_nonneg Real.pi_pos.le (sub_nonneg.2 (Real.smoothTransition.le_one _))
  · exact mul_le_of_le_one_right Real.pi_pos.le
      (sub_le_self _ (Real.smoothTransition.nonneg _))

variable (g) in
/-- Where the axis enters the disc that turns rigidly. -/
def turnEntry (τ : Bool) : Surface g := lift g τ (17 / 10, 0)

/-- The entry is on the first segment. -/
theorem inRegion_turnEntry : InRegion g (17 / 10, 0) :=
  inRegion_segment (Nat.zero_le g) (by linarith [g.cast_nonneg (α := ℝ)]) (.inl rfl) (by norm_num)

/-- The points of a quarter that a half turn takes to another quarter. -/
def turnedIn (h : 0 < j) (hj : j ≤ g) (q m : Bool × Bool) : Set (Surface g) :=
  quarter g q ∩ holesTurnDiffeo g h hj 1 ⁻¹' quarter g m

/-- The axis up to the entry turns into the near side. -/
theorem joinedIn_turnedIn_base (h : 0 < j) (hj : j ≤ g) (q : Bool × Bool) :
    JoinedIn (turnedIn h hj q (false, q.2)) (base g) (turnEntry g q.2) := by
  let f : I → ℝ × ℝ := fun t => ((1 - (t : ℝ)) * -(3 * (g : ℝ) + 2) + t * (17 / 10), 0)
  have hf : ∀ t, InRegion g (f t) := fun t => inRegion_segment (Nat.zero_le g)
    (by nlinarith [t.2.1, t.2.2, g.cast_nonneg (α := ℝ)]) (.inl rfl)
    (by push_cast; nlinarith [t.2.1, t.2.2, g.cast_nonneg (α := ℝ)])
  refine ⟨{ toFun := fun t => lift g q.2 (f t)
            continuous_toFun := continuous_lift _ (by fun_prop) hf
            source' := ?_
            target' := by simp [f, turnEntry] }, fun t => ⟨lift_mem (hf t) (by simp [f]), ?_⟩⟩
  · exact (by simp [f, plane] : lift g q.2 (f 0) = lift g q.2 (plane (base g))).trans
      (lift_plane (by simp))
  · show holesTurnDiffeo g h hj 1 (lift g q.2 (f t)) ∈ quarter g (false, q.2)
    have hw := inRegion_plane (holesTurnDiffeo g h hj 1 (lift g q.2 (f t)))
    rw [holesTurnDiffeo_lift h hj 1 q.2 (hf t)]
    refine lift_mem (q := (false, q.2)) ?_ ?_
    · simpa [plane, incl_holesTurnDiffeo, incl_lift _ (hf t)] using hw
    · simpa [sign] using holesTurn_one_snd_nonpos h (x := (f t).1)
        (by simp only [f]; nlinarith [t.2.1, t.2.2, g.cast_nonneg (α := ℝ)])

/-- A curve in the disc turns to the other side of the axis. -/
theorem joinedIn_turnedIn_disc (h : 0 < j) (hj : j ≤ g) (q : Bool × Bool) {f : I → ℝ × ℝ}
    (hf : Continuous f) (hr : ∀ t, InRegion g (f t)) (hs : ∀ t, 0 ≤ sign q.1 * (f t).2)
    (hd : ∀ t, sqDist 0 j (f t) ≤ holesInner 0 j ^ 2) :
    JoinedIn (turnedIn h hj q (!q.1, q.2)) (lift g q.2 (f 0)) (lift g q.2 (f 1)) := by
  refine ⟨{ toFun := fun t => lift g q.2 (f t)
            continuous_toFun := continuous_lift _ hf hr
            source' := rfl
            target' := rfl }, fun t => ⟨lift_mem (hr t) (hs t), ?_, ?_⟩⟩
  · have := hs t
    cases hq : q.1 <;> simp [hq, sign, incl_holesTurnDiffeo, plane, incl_lift _ (hr t),
      holesTurn_of_le h (hd t)] at this ⊢ <;> assumption
  · simp [incl_holesTurnDiffeo, incl_lift _ (hr t), ← mul_assoc, Real.sqrt_nonneg]

/-- The entry and the right of the first hole are joined inside the disc. -/
theorem joinedIn_turnedIn_leftEnd (h : 0 < j) (hj : j ≤ g) (q : Bool × Bool) :
    JoinedIn (turnedIn h hj q (!q.1, q.2)) (turnEntry g q.2) (leftEnd g 1) := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast h
  have hg : 0 < g := h.trans_le hj
  have hseg := joinedIn_turnedIn_disc h hj q
    (f := fun t : I => ((1 - (t : ℝ)) * (17 / 10) + t * 2, 0)) (by fun_prop)
    (fun t => inRegion_segment (Nat.zero_le g)
      (by nlinarith [t.2.1, t.2.2, g.cast_nonneg (α := ℝ)]) (.inl rfl)
      (by push_cast; nlinarith [t.2.1, t.2.2])) (fun t => by simp) fun t => by
      simp only [sqDist, holesInner, centreBetween, Nat.cast_zero]
      nlinarith [t.2.1, t.2.2]
  let f : I → ℝ × ℝ := fun t =>
    (3 - Real.cos (Real.pi * t), sign q.1 * Real.sin (Real.pi * t))
  have hzero : ∀ t, factor g (some ⟨0, hg⟩) !₂[(f t).1, (f t).2, 0] = 0 := fun t => by
    simp [factor, f, mul_pow]
  have hr : ∀ t, InRegion g (f t) := fun t k => by
    rcases eq_or_ne k (some ⟨0, hg⟩) with rfl | hk
    · exact (hzero t).ge
    · exact (factor_pos_of_nonpos (hzero t).le hk.symm).le
  have harc := joinedIn_turnedIn_disc h hj q (f := f) (by fun_prop) hr
    (fun t => by
      simpa [f, ← mul_assoc] using Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2))
    fun t => by
      have := Real.cos_le_one (Real.pi * t); have := Real.neg_one_le_cos (Real.pi * t)
      simp only [sqDist, holesInner, centreBetween, Nat.cast_zero, f, mul_pow, sign_sq, one_mul,
        Real.sin_sq]
      nlinarith
  have e : lift g q.2 (f 1) = leftEnd g 1 := by
    have e0 : profile g !₂[(4 : ℝ), 0, 0] = 0 := by
      refine profile_eq_zero (k := some ⟨0, hg⟩) ?_
      simp [factor]; norm_num
    simp [f, leftEnd, lift, e0]; norm_num [e0]
  rw [e] at harc
  refine JoinedIn.trans (y := lift g q.2 (2, 0)) ?_ ?_
  · simpa [turnEntry] using hseg
  · simpa [f, show (3 : ℝ) - 1 = 2 by norm_num] using harc

/-- The turned entry is on the segment right of the `j`-th hole. -/
theorem holesTurnDiffeo_turnEntry (h : 0 < j) (hj : j ≤ g) (τ : Bool) :
    holesTurnDiffeo g h hj 1 (turnEntry g τ) = lift g τ (3 * (j : ℝ) + 13 / 10, 0) := by
  rw [turnEntry, holesTurnDiffeo_lift h hj 1 τ inRegion_turnEntry, holesTurn_of_le h]
  · congr 2 <;> simp [centreBetween]; ring
  · simp only [sqDist, holesInner, centreBetween, Nat.cast_zero]; nlinarith

/-- The right of the first hole goes to the left of the `j`-th. -/
theorem holesTurnDiffeo_leftEnd (h : 0 < j) (hj : j ≤ g) :
    holesTurnDiffeo g h hj 1 (leftEnd g 1) = rightEnd g (j - 1) := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast h
  rw [leftEnd, holesTurnDiffeo_lift h hj 1 true, holesTurn_of_le h, rightEnd]
  · congr 2 <;> simp [centreBetween, Nat.cast_sub h]; ring
  · simp only [sqDist, holesInner, centreBetween, Nat.cast_zero]; nlinarith
  · exact inRegion_segment (k := 1) (by omega) (by linarith [g.cast_nonneg (α := ℝ)])
      (.inr (by norm_num)) (by norm_num)

/-- A half turn takes some path in a quarter to the right of the first hole to one through the
near side, changing to the opposite quarter at the `j`-th segment. -/
theorem exists_path_holesTurnDiffeo (h : 0 < j) (hj : j ≤ g) (q : Bool × Bool) :
    ∃ γ : Path (base g) (leftEnd g 1), range γ ⊆ quarter g q ∧
      mk ((γ.map (holesTurnDiffeo g h hj 1).continuous).cast
          (holesTurnDiffeo_base h hj 1).symm (holesTurnDiffeo_leftEnd h hj).symm) =
        (FundamentalGroup.toPath (crossing g (!q.1, q.2) (false, q.2) j)).trans
          (ray (rightEnd_mem (j - 1) (!q.1, q.2))) := by
  have h₁ := joinedIn_turnedIn_base h hj q
  have h₂ := joinedIn_turnedIn_leftEnd h hj q
  set R := holesTurnDiffeo g h hj 1
  refine ⟨h₁.somePath.trans h₂.somePath, ?_, ?_⟩
  · rw [Path.trans_range]
    exact union_subset (range_subset_iff.2 fun t => (h₁.somePath_mem t).1)
      (range_subset_iff.2 fun t => (h₂.somePath_mem t).1)
  have eB := holesTurnDiffeo_turnEntry h hj q.2
  set δ₁ := (h₁.somePath.map R.continuous).cast (holesTurnDiffeo_base h hj 1).symm eB.symm
  set δ₂ := (h₂.somePath.map R.continuous).cast eB.symm (holesTurnDiffeo_leftEnd h hj).symm
  have hδ₁ : range δ₁ ⊆ quarter g (false, q.2) :=
    range_subset_iff.2 fun t => (h₁.somePath_mem t).2
  have hδ₂ : range δ₂ ⊆ quarter g (!q.1, q.2) :=
    range_subset_iff.2 fun t => (h₂.somePath_mem t).2
  have hB₁ : _ ∈ quarter g (false, q.2) := hδ₁ ⟨1, δ₁.target⟩
  have hB₂ : _ ∈ quarter g (!q.1, q.2) := hδ₂ ⟨0, δ₂.source⟩
  have hC : crossing g (!q.1, q.2) (false, q.2) j = switch hB₂ hB₁ :=
    switch_eq_of_joinedIn (joinedIn_segment (x := 3 * (j : ℝ) + 13 / 10) hj
      (by linarith [g.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ)]) (.inr (by linarith))
      (by linarith) (!q.1) false q.2) _ _ _ _
  rw [show ((h₁.somePath.trans h₂.somePath).map R.continuous).cast
      (holesTurnDiffeo_base h hj 1).symm (holesTurnDiffeo_leftEnd h hj).symm = δ₁.trans δ₂ from
    Path.ext (funext fun t => by
      show R ((h₁.somePath.trans h₂.somePath) t) = _
      simp only [Path.trans_apply]
      split_ifs <;> rfl),
    Path.Homotopic.Quotient.mk_trans, mk_eq_ray hB₁ hδ₁, hC,
    ← ray_trans_mk hB₂ (rightEnd_mem (j - 1) (!q.1, q.2)) hδ₂]
  simp only [switch, FundamentalGroup.toPath, FundamentalGroup.fromPath,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (ray hB₂).symm]
  simp

/-- The action of a half turn on the switches at the right of the first hole. -/
theorem loopAction_holesTurnDiffeo_switch (h : 0 < j) (hj : j ≤ g) (q q' : Bool × Bool) :
    loopAction (holesTurnDiffeo g h hj 1) (holesTurnDiffeo_base h hj 1)
        (switch (leftEnd_mem 1 q) (leftEnd_mem 1 q')) =
      crossing g (false, q.2) (!q.1, q.2) j *
        crossing g (!q.1, q.2) (!q'.1, q'.2) (j - 1) *
        crossing g (!q'.1, q'.2) (false, q'.2) j := by
  obtain ⟨γ, hγ, e⟩ := exists_path_holesTurnDiffeo h hj q
  obtain ⟨γ', hγ', e'⟩ := exists_path_holesTurnDiffeo h hj q'
  set R := holesTurnDiffeo g h hj 1
  have hc : switch (leftEnd_mem (g := g) 1 q) (leftEnd_mem 1 q') =
      FundamentalGroup.fromPath (mk (γ'.trans γ.symm)) := by
    rw [switch, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      mk_eq_ray _ hγ, mk_eq_ray _ hγ']
  have hp : ((γ'.trans γ.symm).map R.continuous).cast (holesTurnDiffeo_base h hj 1).symm
      (holesTurnDiffeo_base h hj 1).symm =
      ((γ'.map R.continuous).cast (holesTurnDiffeo_base h hj 1).symm
        (holesTurnDiffeo_leftEnd h hj).symm).trans
      ((γ.map R.continuous).cast (holesTurnDiffeo_base h hj 1).symm
        (holesTurnDiffeo_leftEnd h hj).symm).symm :=
    Path.ext (funext fun t => by simp [Path.trans_apply])
  rw [hc, loopAction, FundamentalGroup.mapOfEq_apply]
  refine (congrArg mk hp).trans ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, e, e',
    show crossing g (false, q.2) (!q.1, q.2) j = (crossing g (!q.1, q.2) (false, q.2) j)⁻¹ from
      (switch_inv _ _).symm]
  simp [crossing, switch, FundamentalGroup.mul_def, FundamentalGroup.inv_def,
    FundamentalGroup.toPath, FundamentalGroup.fromPath, symm_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- The half turn on the loop around the first hole. -/
theorem loopAction_holesTurnDiffeo_x (h : 0 < j) (hj : j ≤ g) :
    loopAction (holesTurnDiffeo g h hj 1) (holesTurnDiffeo_base h hj 1) ((loops g).x 0) =
      prefixProd (loops g).x j * (prefixProd (loops g).x (j - 1))⁻¹ := by
  have e : crossing g (true, true) (false, true) 1 =
      switch (leftEnd_mem 1 (true, true)) (leftEnd_mem 1 (false, true)) := by
    refine switch_eq_of_joinedIn ?_ _ _ _ _
    simpa [leftEnd] using joinedIn_segment (g := g) (k := 1) (h.trans_le hj) (x := 4)
      (by linarith [g.cast_nonneg (α := ℝ)]) (.inr (by norm_num)) (by norm_num) true false true
  rw [show (loops g).x 0 = upperLoop g 0 from rfl, upperLoop, crossing_zero, one_mul, e, map_inv,
    loopAction_holesTurnDiffeo_switch h hj, prefixProd_upperLoop, prefixProd_upperLoop]
  rw [show crossing g (false, true) (!true, true) j = 1 from switch_self _,
    show crossing g (!true, true) (!false, true) (j - 1) =
      (crossing g (true, true) (false, true) (j - 1))⁻¹ from (switch_inv _ _).symm]
  group
  rfl

/-- The half turn on the loop across the first hole. -/
theorem loopAction_holesTurnDiffeo_s (h : 0 < j) (hj : j ≤ g) :
    loopAction (holesTurnDiffeo g h hj 1) (holesTurnDiffeo_base h hj 1) ((loops g).s 0) =
      (crossing g (false, true) (false, false) (j - 1))⁻¹ := by
  have e : crossing g (true, true) (true, false) 0 =
      switch (leftEnd_mem 1 (true, true)) (leftEnd_mem 1 (true, false)) := by
    refine switch_eq_of_joinedIn ?_ _ _ _ _
    have := joinedIn_arc (g := g) ⟨0, h.trans_le hj⟩ (x := 4) (by norm_num) true true false
    norm_num [leftEnd] at this ⊢
    exact this
  rw [show (loops g).s 0 = arcLoop g 0 from rfl, arcLoop, e, map_inv,
    loopAction_holesTurnDiffeo_switch h hj]
  simp [crossing]

/-- The half turn on the loop across the first hole, in the loops of the `j`-th. -/
theorem loopAction_holesTurnDiffeo_s_eq (h : 0 < j) (hj : j ≤ g) :
    loopAction (holesTurnDiffeo g h hj 1) (holesTurnDiffeo_base h hj 1) ((loops g).s 0) =
      prefixProd (loops g).y (j - 1) * (loops g).s (j - 1) *
        (prefixProd (loops g).x (j - 1))⁻¹ := by
  rw [loopAction_holesTurnDiffeo_s h hj, prefixProd_upperLoop, prefixProd_lowerLoop (by omega),
    show (loops g).s (j - 1) = arcLoop g (j - 1) from rfl, arcLoop,
    ← eq_inv_mul_of_mul_eq ((crossing_mul (g := g) (true, true) (false, true) (false, false)
      (j - 1)).trans (crossing_mul (true, true) (true, false) (false, false) (j - 1)).symm)
      |>.symm]
  group

end Canon.StandardSurface

end
