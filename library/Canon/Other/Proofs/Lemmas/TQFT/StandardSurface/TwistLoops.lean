import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Twist
import Mathlib.Analysis.Convex.Contractible

/-!
# The action of the twists on the fundamental group of the standard surface

A twist moves a ray of the upper sheet that enters the annulus by a power of the loop going once
round it, and fixes all others. This gives the images of all crossings.
-/

noncomputable section

open Set Filter
open scoped Topology unitInterval Manifold
open Path.Homotopic.Quotient (mk)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g i j : ℕ}

variable (g) in
/-- The points of a quarter that the twist fixes. -/
def fixedIn (i j : ℕ) (n : ℤ) (q : Bool × Bool) : Set (Surface g) :=
  quarter g q ∩ {p | twistMap g i j n p = p}

/-- A curve of the planar domain off the open annulus lifts to fixed points. -/
theorem joinedIn_fixed_lift (h : i < j) (n : ℤ) (s : Bool) {f : I → ℝ × ℝ} (hf : Continuous f)
    (hr : ∀ t, InRegion g (f t)) (hs : ∀ t, 0 ≤ sign s * (f t).2)
    (ho : ∀ t, sqDist i j (f t) ≤ innerRadius i j ^ 2 ∨ outerRadius i j ^ 2 ≤ sqDist i j (f t)) :
    JoinedIn (fixedIn g i j n (s, true)) (lift g true (f 0)) (lift g true (f 1)) :=
  ⟨{ toFun := fun t => lift g true (f t)
     continuous_toFun := continuous_lift true hf hr
     source' := rfl
     target' := rfl }, fun t => ⟨lift_mem (q := (s, true)) (hr t) (hs t),
      twistMap_eq_self h n (Or.inr (by
        convert ho t using 3 <;> simp [plane, incl_lift true (hr t)]))⟩⟩

/-- Points of the axis outside the annulus are joined to the base point by fixed points. -/
theorem joinedIn_fixed_outer (h : i < j) (n : ℤ) (s : Bool) {x : ℝ}
    (hx : |x| ≤ 3 * (g : ℝ) + 2) (hreg : InRegion g (x, 0))
    (ho : outerRadius i j ^ 2 ≤ (x - centreBetween i j) ^ 2) :
    JoinedIn (fixedIn g i j n (s, true)) (base g) (lift g true (x, 0)) := by
  have h1 : JoinedIn (fixedIn g i j n (s, true)) (base g)
      (lift g true (x, sign s * rim g x)) := by
    refine (joinedIn_rim hx s true false).symm.mono fun p hp => ⟨hp.1, ?_⟩
    refine twistMap_eq_self h n (Or.inl ?_)
    simpa [sign] using hp.2.2
  refine h1.trans ?_
  have h0 : 0 ≤ rim g x := Real.sqrt_nonneg _
  have := joinedIn_fixed_lift (g := g) h n s (f := fun t => (x, (1 - (t : ℝ)) * (sign s * rim g x)))
    (by fun_prop) (fun t => ?_) (fun t => ?_) fun t => Or.inr ?_
  · simpa using this
  · have ht : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    refine inRegion_of_le (w := (x, 0)) hreg (by simp; positivity) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg h0,
      show |sign s| = 1 by cases s <;> simp [sign]]
    nlinarith [t.2.1]
  · have ht : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    rw [show sign s * ((1 - (t : ℝ)) * (sign s * rim g x)) =
      (1 - (t : ℝ)) * rim g x * (sign s * sign s) by ring, sign_mul_self, mul_one]
    positivity
  · simp only [sqDist]; nlinarith

/-- The real bounds of the annulus. -/
theorem annulus_bounds :
    centreBetween i j - outerRadius i j = 3 * (i : ℝ) + 5 / 4 ∧
      centreBetween i j - innerRadius i j = 3 * (i : ℝ) + 7 / 4 ∧
      centreBetween i j + innerRadius i j = 3 * (j : ℝ) + 5 / 4 ∧
      centreBetween i j + outerRadius i j = 3 * (j : ℝ) + 7 / 4 := by
  simp only [centreBetween, outerRadius, innerRadius]
  exact ⟨by ring, by ring, by ring, by ring⟩

variable (g) in
/-- The point of the axis where the annulus begins on the left. -/
def outerPoint (i : ℕ) : Surface g := lift g true (3 * (i : ℝ) + 5 / 4, 0)

variable (g) in
/-- The point of the axis where the annulus ends on the left. -/
def innerPoint (i : ℕ) : Surface g := lift g true (3 * (i : ℝ) + 7 / 4, 0)

/-- A segment of the axis inside the inner circle lifts to fixed points. -/
theorem joinedIn_fixed_segment (h : i < j) (n : ℤ) (s : Bool) {l : ℕ} (hl : l ≤ g) {a b : ℝ}
    (ha : a ∈ Icc (3 * (l : ℝ) + 1) (3 * (l : ℝ) + 2))
    (hb : b ∈ Icc (3 * (l : ℝ) + 1) (3 * (l : ℝ) + 2))
    (ha' : a ∈ Icc (3 * (i : ℝ) + 7 / 4) (3 * (j : ℝ) + 5 / 4))
    (hb' : b ∈ Icc (3 * (i : ℝ) + 7 / 4) (3 * (j : ℝ) + 5 / 4)) :
    JoinedIn (fixedIn g i j n (s, true)) (lift g true (a, 0)) (lift g true (b, 0)) := by
  obtain ⟨-, e1, e2, -⟩ := annulus_bounds (i := i) (j := j)
  have := joinedIn_fixed_lift (g := g) h n s (f := fun t => ((1 - (t : ℝ)) * a + t * b, 0))
    (by fun_prop) (fun t => ?_) (fun t => by simp) fun t => Or.inl ?_
  · simpa using this
  · have hc := convex_Icc (3 * (l : ℝ) + 1) (3 * (l : ℝ) + 2) ha hb
        (by linarith [t.2.2] : 0 ≤ 1 - (t : ℝ))
      t.2.1 (by ring)
    simp only [smul_eq_mul] at hc
    have h0 : (0 : ℝ) ≤ 3 * (g : ℝ) + 3 * l := by positivity
    exact inRegion_segment hl (by linarith [hc.1]) (Or.inr hc.1) hc.2
  · have hc := convex_Icc _ _ ha' hb' (by linarith [t.2.2] : 0 ≤ 1 - (t : ℝ)) t.2.1 (by ring)
    simp only [smul_eq_mul] at hc
    simp only [sqDist]
    rw [zero_pow two_ne_zero, add_zero, sq_le_sq, abs_of_pos (radius_lt h).1, abs_le]
    constructor <;> linarith [hc.1, hc.2]

/-- The right ends of the enclosed holes are joined to the inner point by fixed points. -/
theorem joinedIn_fixed_inner (h : i < j) (hj : j ≤ g) (n : ℤ) (s : Bool) {k : ℕ} (hik : i ≤ k)
    (hkj : k < j) :
    JoinedIn (fixedIn g i j n (s, true)) (innerPoint g i) (rightEnd g k) := by
  induction k, hik using Nat.le_induction with
  | base =>
    have hi : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact joinedIn_fixed_segment h n s (l := i) (h.le.trans hj) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
  | succ k hk ih =>
    have hk1 : (k : ℝ) + 2 ≤ j := by exact_mod_cast hkj
    have hk0 : (i : ℝ) ≤ k := by exact_mod_cast hk
    refine (ih (by omega)).trans ?_
    have harc : JoinedIn (fixedIn g i j n (s, true)) (lift g true (3 * (k : ℝ) + 4, 0))
        (rightEnd g k) := by
      have h4 := joinedIn_arc (⟨k, by
          omega⟩ : Fin g) (x := 3 * (k : ℝ) + 4) (by simp; ring_nf; simp)
        s true false
      have e : lift g true (3 * (k : ℝ) + 4,
          sign s * √(1 - (3 * (k : ℝ) + 4 - 3 * (((k : ℕ) : ℝ) + 1)) ^ 2)) =
          lift g true (3 * (k : ℝ) + 4, 0) := by
        congr 2; simp; right; ring_nf; simp
      rw [← e]
      exact h4.mono fun p hp =>
        ⟨hp.1, twistMap_eq_self h n (Or.inl (by simpa [sign] using hp.2.2))⟩
    refine harc.symm.trans ?_
    refine joinedIn_fixed_segment h n s (l := k + 1) (by omega) ?_ ?_ ?_ ?_ <;> push_cast <;>
      constructor <;> linarith

/-- The planar polar coordinates about the centre, kept to the annulus. -/
def polarPlane (i j : ℕ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (centreBetween i j - max (innerRadius i j) (min (outerRadius i j) u.1) * Real.cos u.2,
    -(max (innerRadius i j) (min (outerRadius i j) u.1) * Real.sin u.2))

/-- Polar coordinates land in the closed annulus over the open planar domain. -/
theorem profile_polarPlane_pos (h : i < j) (hj : j ≤ g) (u : ℝ × ℝ) :
    0 < profile g !₂[(polarPlane i j u).1, (polarPlane i j u).2, 0] := by
  obtain ⟨h0, h1⟩ := radius_lt h
  set r := max (innerRadius i j) (min (outerRadius i j) u.1)
  have hd : sqDist i j (polarPlane i j u) = r ^ 2 := by
    simp only [sqDist, polarPlane]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq u.2
  refine profile_pos_of_annulus h hj ?_ ?_ <;> rw [hd]
  · exact pow_le_pow_left₀ h0.le (le_max_left _ _) 2
  · exact pow_le_pow_left₀ (h0.le.trans (le_max_left _ _))
      (max_le h1.le (min_le_left _ _)) 2

/-- Polar coordinates land in the planar region. -/
theorem inRegion_polarPlane (h : i < j) (hj : j ≤ g) (u : ℝ × ℝ) :
    InRegion g (polarPlane i j u) := fun k =>
  (profile_pos_iff.1 (profile_polarPlane_pos h hj u) k).le

/-- Polar coordinates on the upper annulus. -/
def polar (h : i < j) (hj : j ≤ g) : C(ℝ × ℝ, Surface g) :=
  ⟨fun u => lift g true (polarPlane i j u),
    continuous_lift true (by unfold polarPlane; fun_prop) (inRegion_polarPlane h hj)⟩

/-- Polar coordinates are periodic. -/
theorem polar_periodic (h : i < j) (hj : j ≤ g) (r θ : ℝ) (k : ℤ) :
    polar h hj (r, θ + k * (2 * Real.pi)) = polar h hj (r, θ) := by
  simp [polar, polarPlane, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The outer point in polar coordinates. -/
theorem polar_outer (h : i < j) (hj : j ≤ g) (k : ℤ) :
    polar h hj (outerRadius i j, k * (2 * Real.pi)) = outerPoint g i := by
  obtain ⟨h0, h1⟩ := radius_lt h
  have := polar_periodic h hj (outerRadius i j) 0 k
  rw [zero_add] at this
  rw [this]
  simp [polar, polarPlane, outerPoint, max_eq_right h1.le, ← (annulus_bounds (i := i) (j := j)).1]

/-- The inner point in polar coordinates. -/
theorem polar_inner (h : i < j) (hj : j ≤ g) :
    polar h hj (innerRadius i j, 0) = innerPoint g i := by
  obtain ⟨h0, h1⟩ := radius_lt h
  simp [polar, polarPlane, innerPoint, min_eq_right h1.le, ← (annulus_bounds (i := i) (j := j)).2.1]

/-- Paths with lifts in polar coordinates with the same ends are homotopic. -/
theorem homotopic_of_polar (h : i < j) (hj : j ≤ g) {a b : Surface g} (γ δ : Path a b)
    {u v : ℝ × ℝ} (γ' δ' : Path u v) (hγ : ∀ t, polar h hj (γ' t) = γ t)
    (hδ : ∀ t, polar h hj (δ' t) = δ t) : mk γ = mk δ := by
  have := (SimplyConnectedSpace.paths_homotopic γ' δ').map (polar h hj)
  have hu : a = polar h hj u := by simpa using (hγ 0).symm
  have hv : b = polar h hj v := by simpa using (hγ 1).symm
  refine Path.Homotopic.Quotient.eq.2 ?_
  convert this.pathCast hu hv <;> ext t <;> simp [hγ, hδ]

/-- The segment between two points of the plane. -/
def planeSegment (u v : ℝ × ℝ) : Path u v where
  toFun t := (1 - (t : ℝ)) • u + (t : ℝ) • v
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- Going `k` times round the outer circle of the annulus. -/
def circlePath (h : i < j) (hj : j ≤ g) (k : ℤ) : Path (outerPoint g i) (outerPoint g i) where
  toFun t := polar h hj (outerRadius i j, t * (k * (2 * Real.pi)))
  continuous_toFun := by fun_prop
  source' := by simpa using polar_outer h hj 0
  target' := by simpa using polar_outer h hj k

/-- Going round once more. -/
theorem mk_circlePath_add_one (h : i < j) (hj : j ≤ g) (k : ℤ) :
    mk (circlePath h hj (k + 1)) =
      (mk (circlePath h hj k)).trans (mk (circlePath h hj 1)) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  refine homotopic_of_polar h hj _ _
    (planeSegment (outerRadius i j, 0) (outerRadius i j, (k + 1 : ℤ) * (2 * Real.pi)))
    ((planeSegment (outerRadius i j, 0) (outerRadius i j, k * (2 * Real.pi))).trans
      (planeSegment (outerRadius i j, k * (2 * Real.pi))
        (outerRadius i j, (k + 1 : ℤ) * (2 * Real.pi)))) (fun t => ?_) fun t => ?_
  · simp only [planeSegment, circlePath, Path.coe_mk_mk]
    congr 1
    ext <;> simp; ring
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · simp only [planeSegment, circlePath, Path.coe_mk_mk]
      congr 1
      ext <;> simp; ring
    · simp only [planeSegment, circlePath, Path.coe_mk_mk]
      set t' : ℝ := 2 * (t : ℝ) - 1
      rw [show ((1 - t') • ((outerRadius i j, k * (2 * Real.pi)) : ℝ × ℝ) +
          t' • ((outerRadius i j, ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) : ℝ × ℝ)) =
          (outerRadius i j, t' * (((1 : ℤ) : ℝ) * (2 * Real.pi)) + k * (2 * Real.pi)) by
        ext <;> simp <;> ring]
      exact polar_periodic h hj _ _ k

variable (g) in
/-- The loop going once round the annulus, based through a quarter of the upper sheet. -/
def turnLoop (i j : ℕ) (s : Bool) : FundamentalGroup (Surface g) (base g) :=
  crossing g (s, true) (true, true) i * crossing g (true, true) (false, true) j *
    crossing g (false, true) (s, true) i

/-- The outer point is on the axis in the upper quarters. -/
theorem outerPoint_mem (h : i < j) (hj : j ≤ g) (s : Bool) :
    outerPoint g i ∈ quarter g (s, true) := by
  have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast h.trans_le hj
  exact lift_mem (q := (s, true)) (inRegion_segment (k := i) (h.le.trans hj) (by linarith)
    (Or.inr (by linarith)) (by linarith)) (by simp)

/-- The loops round the annulus based through a quarter are powers of the turn loop. -/
theorem ray_circlePath (h : i < j) (hj : j ≤ g) (s : Bool) (k : ℤ) :
    FundamentalGroup.fromPath (((ray (outerPoint_mem h hj s)).trans
      (mk (circlePath h hj k))).trans (ray (outerPoint_mem h hj s)).symm) =
      turnLoop g i j s ^ k := by
  set M : ℤ → FundamentalGroup (Surface g) (base g) := fun k =>
    FundamentalGroup.fromPath (((ray (outerPoint_mem h hj s)).trans
      (mk (circlePath h hj k))).trans (ray (outerPoint_mem h hj s)).symm)
  have hstep : ∀ k, M (k + 1) = M 1 * M k := fun k => by
    simp only [M, FundamentalGroup.mul_def, FundamentalGroup.fromPath,
      mk_circlePath_add_one h hj k, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (ray _).symm]
    simp
  have h1 : M 1 = turnLoop g i j s := by
    have hi : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have hj' : (j : ℝ) ≤ g := by exact_mod_cast hj
    obtain ⟨h0, h1⟩ := radius_lt h
    obtain ⟨e0, -, -, e3⟩ := annulus_bounds (i := i) (j := j)
    set F : Surface g := lift g true (3 * (j : ℝ) + 7 / 4, 0)
    have hFreg : InRegion g (3 * (j : ℝ) + 7 / 4, 0) :=
      inRegion_segment hj (by linarith) (Or.inr (by linarith)) (by linarith)
    have hFm : ∀ b : Bool, F ∈ quarter g (b, true) := fun b =>
      lift_mem (q := (b, true)) hFreg (by simp)
    have hF : polar h hj (outerRadius i j, Real.pi) = F := by
      simp [polar, polarPlane, F, max_eq_right h1.le, ← e3]
    let c₁ : Path (outerPoint g i) F :=
      { toFun := fun t => polar h hj (outerRadius i j, t * Real.pi)
        continuous_toFun := by fun_prop
        source' := by simpa using polar_outer h hj 0
        target' := by simpa using hF }
    let c₂ : Path F (outerPoint g i) :=
      { toFun := fun t => polar h hj (outerRadius i j, Real.pi + t * Real.pi)
        continuous_toFun := by fun_prop
        source' := by simpa using hF
        target' := by
          have := polar_outer h hj 1
          simpa [two_mul, ← add_assoc] using this }
    have hsplit : mk (circlePath h hj 1) = (mk c₁).trans (mk c₂) := by
      rw [← Path.Homotopic.Quotient.mk_trans]
      refine homotopic_of_polar h hj _ _
        (planeSegment (outerRadius i j, 0) (outerRadius i j, 2 * Real.pi))
        ((planeSegment (outerRadius i j, 0) (outerRadius i j, Real.pi)).trans
          (planeSegment (outerRadius i j, Real.pi) (outerRadius i j, 2 * Real.pi)))
        (fun t => ?_) fun t => ?_
      · simp only [planeSegment, circlePath, Path.coe_mk_mk]
        congr 1
        ext <;> simp; ring
      · rw [Path.trans_apply, Path.trans_apply]
        split_ifs <;> simp only [planeSegment, c₁, c₂, Path.coe_mk_mk] <;> congr 1 <;>
          ext <;> simp <;> ring
    have hy : ∀ θ, incl (polar h hj (outerRadius i j, θ)) 1 =
        -(outerRadius i j * Real.sin θ) := fun θ => by
      show incl (lift g true _) 1 = _
      rw [incl_lift true (inRegion_polarPlane h hj _)]
      simp [polarPlane, max_eq_right h1.le]
    have hz : ∀ θ, 0 ≤ incl (polar h hj (outerRadius i j, θ)) 2 := fun θ => by
      show 0 ≤ incl (lift g true _) 2
      rw [incl_lift true (inRegion_polarPlane h hj _)]
      simp [sign, Real.sqrt_nonneg]
    have hc₁ : range c₁ ⊆ quarter g (false, true) := range_subset_iff.2 fun t => by
      refine ⟨?_, by simpa [sign, c₁] using hz (t * Real.pi)⟩
      show 0 ≤ sign false * incl (polar h hj (outerRadius i j, t * Real.pi)) 1
      rw [hy]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 Real.pi_pos.le)
        (mul_le_of_le_one_left Real.pi_pos.le t.2.2)
      simp [sign]
      exact mul_nonneg (h0.trans h1).le this
    have hc₂ : range c₂ ⊆ quarter g (true, true) := range_subset_iff.2 fun t => by
      refine ⟨?_, by simpa [sign, c₂] using hz (Real.pi + t * Real.pi)⟩
      show 0 ≤ sign true * incl (polar h hj (outerRadius i j, Real.pi + t * Real.pi)) 1
      rw [hy, add_comm, Real.sin_add_pi]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 Real.pi_pos.le)
        (mul_le_of_le_one_left Real.pi_pos.le t.2.2)
      simp [sign]
      exact mul_nonneg (h0.trans h1).le this
    have ej : crossing g (true, true) (false, true) j = switch (hFm true) (hFm false) :=
      switch_eq_of_joinedIn (joinedIn_segment hj (by linarith) (Or.inr (by linarith))
        (by linarith) true false true) _ _ _ _
    have ei : ∀ b b' : Bool, crossing g (b, true) (b', true) i =
        switch (outerPoint_mem h hj b) (outerPoint_mem h hj b') := fun b b' =>
      switch_eq_of_joinedIn (joinedIn_segment (h.le.trans hj) (by linarith) (Or.inr (by linarith))
        (by linarith) b b' true) _ _ _ _
    rw [turnLoop, ej, ei, ei]
    simp only [M, switch, FundamentalGroup.mul_def, FundamentalGroup.fromPath, hsplit,
      ← ray_trans_mk (outerPoint_mem h hj false) (hFm false) hc₁,
      ← ray_trans_mk (hFm true) (outerPoint_mem h hj true) hc₂,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (ray (outerPoint_mem h hj false)).symm]
    simp only [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rw [← Path.Homotopic.Quotient.trans_assoc (ray (hFm true)).symm]
    simp
  have h0' : M 0 = 1 := by
    have := hstep 0
    rw [zero_add] at this
    exact mul_eq_left.1 this.symm
  show M k = _
  rw [← h1]
  induction k using Int.induction_on with
  | zero => rw [h0', zpow_zero]
  | succ k ih => rw [hstep, ih, ← zpow_one_add]; ring_nf
  | pred k ih =>
    have := hstep (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    rw [eq_inv_mul_of_mul_eq this.symm, ← zpow_neg_one, ← zpow_add]
    ring_nf

variable (g) in
/-- The loop by which a twist moves a ray. -/
def shift (i j : ℕ) (n : ℤ) (q : Bool × Bool) (k : ℕ) :
    FundamentalGroup (Surface g) (base g) :=
  if q.2 ∧ i ≤ k ∧ k < j then turnLoop g i j q.1 ^ (-n) else 1

/-- A twist fixes the base point. -/
theorem twist_base (h : i < j) (hj : j ≤ g) (n : ℤ) : twist g h hj n (base g) = base g :=
  twistMap_eq_self h n (Or.inl (by simp))

/-- A twist fixes the right ends. -/
theorem twist_rightEnd (h : i < j) (hj : j ≤ g) (n : ℤ) (k : ℕ) :
    twist g h hj n (rightEnd g k) = rightEnd g k :=
  twistMap_eq_self h n (Or.inl (by simpa [sign] using (rightEnd_mem (g := g) k (true, false)).2))

/-- Some path in a quarter to a right end is moved by the shift. -/
theorem exists_path_shift (h : i < j) (hj : j ≤ g) (n : ℤ) (q : Bool × Bool) (k : ℕ) :
    ∃ γ : Path (base g) (rightEnd g k), range γ ⊆ quarter g q ∧
      mk ((γ.map (twist g h hj n).continuous).cast (twist_base h hj n).symm
        (twist_rightEnd h hj n k).symm) =
        (FundamentalGroup.toPath (shift g i j n q k)).trans (ray (rightEnd_mem k q)) := by
  -- a fixed path
  have key : JoinedIn (fixedIn g i j n q) (base g) (rightEnd g k) →
      ¬(q.2 ∧ i ≤ k ∧ k < j) → ∃ γ : Path (base g) (rightEnd g k), range γ ⊆ quarter g q ∧
      mk ((γ.map (twist g h hj n).continuous).cast (twist_base h hj n).symm
        (twist_rightEnd h hj n k).symm) =
        (FundamentalGroup.toPath (shift g i j n q k)).trans (ray (rightEnd_mem k q)) := by
    intro hjn hq
    refine ⟨hjn.somePath, range_subset_iff.2 fun t => (hjn.somePath_mem t).1, ?_⟩
    rw [show ((hjn.somePath.map (twist g h hj n).continuous).cast (twist_base h hj n).symm
        (twist_rightEnd h hj n k).symm) = hjn.somePath from Path.ext (funext fun t =>
          (hjn.somePath_mem t).2), mk_eq_ray (rightEnd_mem k q)
          (range_subset_iff.2 fun t => (hjn.somePath_mem t).1), shift, if_neg hq]
    exact (Path.Homotopic.Quotient.refl_trans _).symm
  obtain ⟨s, τ⟩ := q
  cases τ with
  | false =>
    refine key ?_ (by simp)
    refine (joinedIn_base (rightEnd_mem k (s, false))).mono fun p hp => ⟨hp, ?_⟩
    exact twistMap_eq_self h n (Or.inl (by simpa [sign] using hp.2))
  | true =>
    have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have hj' : (j : ℝ) ≤ g := by exact_mod_cast hj
    obtain ⟨e0, e1, e2, e3⟩ := annulus_bounds (i := i) (j := j)
    obtain ⟨hr0, hr1⟩ := radius_lt h
    by_cases hk : i ≤ k ∧ k < j
    swap
    · refine key ?_ (by simpa using hk)
      rcases Nat.lt_or_ge g k with hgk | hgk
      · rw [rightEnd_eq_base hgk]
        exact JoinedIn.refl ⟨base_mem _, twist_base h hj n⟩
      have hk' : (k : ℝ) ≤ g := by exact_mod_cast hgk
      refine joinedIn_fixed_outer h n s (by rw [abs_of_nonneg (by positivity)]; linarith)
        (inRegion_segment hgk (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (Or.inr (by linarith)) le_rfl) ?_
      rcases Nat.lt_or_ge k i with h' | h'
      · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast h'
        nlinarith
      · have : (j : ℝ) ≤ k := by exact_mod_cast not_lt.1 fun hh => hk ⟨h', hh⟩
        nlinarith
    have hout : JoinedIn (fixedIn g i j n (s, true)) (base g) (outerPoint g i) := by
      refine joinedIn_fixed_outer h n s (by rw [abs_of_nonneg (by positivity)]; linarith)
        (inRegion_segment (h.le.trans hj) (by linarith [Nat.cast_nonneg (α := ℝ) i])
          (Or.inr (by linarith)) (by linarith)) ?_
      rw [← e0]; ring_nf; exact le_rfl
    have hin := joinedIn_fixed_inner h hj n s hk.1 hk.2
    let r : I → ℝ := fun t => (1 - (t : ℝ)) * outerRadius i j + t * innerRadius i j
    have hr : ∀ t, innerRadius i j ≤ r t ∧ r t ≤ outerRadius i j := fun t => by
      simp only [r]; constructor <;> nlinarith [t.2.1, t.2.2]
    let radial : Path (outerPoint g i) (innerPoint g i) :=
      { toFun := fun t => polar h hj (r t, 0)
        continuous_toFun := by fun_prop
        source' := by simpa [r] using polar_outer h hj 0
        target' := by simpa [r] using polar_inner h hj }
    let spiral : Path (outerPoint g i) (innerPoint g i) :=
      (radial.map (twist g h hj n).continuous).cast (hout.target_mem.2).symm
        (hin.source_mem.2).symm
    have hspiral : mk spiral = (mk (circlePath h hj (-n))).trans (mk radial) := by
      rw [← Path.Homotopic.Quotient.mk_trans]
      have hang : Continuous fun t : I =>
          (r t, angle i j n (centreBetween i j - r t, 0)) := by
        unfold angle sqDist; fun_prop
      have hd : 0 < outerRadius i j ^ 2 - innerRadius i j ^ 2 := by nlinarith
      let γ' : Path ((outerRadius i j, n * (2 * Real.pi)) : ℝ × ℝ) (innerRadius i j, 0) :=
        { toFun := fun t => (r t, angle i j n (centreBetween i j - r t, 0))
          continuous_toFun := hang
          source' := by
            have := Real.smoothTransition.one
            simp [r, angle, sqDist, div_self hd.ne', this]; ring
          target' := by simp [r, angle, sqDist] }
      refine homotopic_of_polar h hj _ _ γ'
        ((planeSegment (outerRadius i j, n * (2 * Real.pi)) (outerRadius i j, 0)).trans
          (planeSegment (outerRadius i j, 0) (innerRadius i j, 0))) (fun t => ?_) fun t => ?_
      · show polar h hj (r t, _) = twistMap g i j n (polar h hj (r t, 0))
        have hz : 0 < incl (polar h hj (r t, 0)) 2 := by
          show 0 < incl (lift g true _) 2
          rw [incl_lift true (inRegion_polarPlane h hj _)]
          simpa [sign] using profile_polarPlane_pos h hj (r t, 0)
        rw [twistMap, if_pos hz]
        show lift g true _ = lift g true _
        congr 1
        rw [show plane (polar h hj (r t, 0)) = polarPlane i j (r t, 0) by
          show (incl (lift g true _) 0, incl (lift g true _) 1) = _
          rw [incl_lift true (inRegion_polarPlane h hj _)]; simp]
        simp [polarPlane, turn, min_eq_right (hr t).2, max_eq_right (hr t).1]; ring
      · rw [Path.trans_apply, Path.trans_apply]
        split_ifs <;> simp only [planeSegment, circlePath, radial, r, Path.coe_mk_mk]
        · set u : ℝ := 2 * (t : ℝ)
          rw [show ((1 - u) • ((outerRadius i j, n * (2 * Real.pi)) : ℝ × ℝ) +
              u • ((outerRadius i j, 0) : ℝ × ℝ)) =
              (outerRadius i j, u * (((-n : ℤ) : ℝ) * (2 * Real.pi)) + n * (2 * Real.pi)) by
            ext <;> simp <;> ring]
          exact polar_periodic h hj _ _ n
        · congr 1
          ext <;> simp
    refine ⟨(hout.somePath.trans radial).trans hin.somePath, ?_, ?_⟩
    · simp only [Path.trans_range, union_subset_iff]
      refine ⟨⟨range_subset_iff.2 fun t => (hout.somePath_mem t).1, range_subset_iff.2 fun t => ?_⟩,
        range_subset_iff.2 fun t => (hin.somePath_mem t).1⟩
      exact lift_mem (q := (s, true)) (inRegion_polarPlane h hj _) (by simp [polarPlane])
    · rw [show ((((hout.somePath.trans radial).trans hin.somePath).map
          (twist g h hj n).continuous).cast (twist_base h hj n).symm
            (twist_rightEnd h hj n k).symm) =
          (hout.somePath.trans spiral).trans hin.somePath from Path.ext (funext fun t => ?_)]
      · simp only [Path.Homotopic.Quotient.mk_trans, hspiral]
        rw [shift, if_pos (show (s, true).2 = true ∧ i ≤ k ∧ k < j from ⟨rfl, hk⟩), ← ray_circlePath
            h hj s (-n),
          mk_eq_ray (outerPoint_mem h hj s) (range_subset_iff.2 fun t => (hout.somePath_mem t).1)]
        have hrad : range radial ⊆ quarter g (s, true) := range_subset_iff.2 fun t =>
          lift_mem (q := (s, true)) (inRegion_polarPlane h hj _) (by simp [polarPlane])
        rw [← ray_trans_mk hin.source_mem.1 (rightEnd_mem k (s, true))
            (γ := hin.somePath) (range_subset_iff.2 fun t => (hin.somePath_mem t).1),
          ← ray_trans_mk (outerPoint_mem h hj s) hin.source_mem.1 hrad]
        simp [FundamentalGroup.toPath, FundamentalGroup.fromPath,
          Path.Homotopic.Quotient.trans_assoc]
        rw [← Path.Homotopic.Quotient.trans_assoc (ray (outerPoint_mem h hj s)).symm]
        simp
      · show twist g h hj n (((hout.somePath.trans radial).trans hin.somePath) t) = _
        simp only [Path.trans_apply]
        split_ifs
        · exact (hout.somePath_mem _).2
        · rfl
        · exact (hin.somePath_mem _).2

/-- A map fixing the base point and a point of two quarters acts on their switch by the loops by
which it moves paths to that point. -/
theorem mapOfEq_switch {f : C(Surface g, Surface g)} (hf : f (base g) = base g) {p : Surface g}
    (hfp : f p = p) {q q' : Bool × Bool} (hp : p ∈ quarter g q) (hp' : p ∈ quarter g q')
    {γ γ' : Path (base g) p} (hγ : range γ ⊆ quarter g q) (hγ' : range γ' ⊆ quarter g q')
    {a a' : FundamentalGroup (Surface g) (base g)}
    (e : mk ((γ.map f.continuous).cast hf.symm hfp.symm) =
      (FundamentalGroup.toPath a).trans (ray hp))
    (e' : mk ((γ'.map f.continuous).cast hf.symm hfp.symm) =
      (FundamentalGroup.toPath a').trans (ray hp')) :
    FundamentalGroup.mapOfEq f hf (switch hp hp') = a⁻¹ * switch hp hp' * a' := by
  have hc : switch hp hp' = FundamentalGroup.fromPath (mk (γ'.trans γ.symm)) := by
    rw [switch, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      mk_eq_ray hp hγ, mk_eq_ray hp' hγ']
  conv_lhs => rw [hc]
  rw [FundamentalGroup.mapOfEq_apply]
  have hp : (((γ'.trans γ.symm).map f.continuous).cast hf.symm hf.symm) =
      ((γ'.map f.continuous).cast hf.symm hfp.symm).trans
      ((γ.map f.continuous).cast hf.symm hfp.symm).symm :=
    Path.ext (funext fun t => by simp [Path.trans_apply])
  refine (congrArg mk hp).trans ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, e, e', switch]
  simp [FundamentalGroup.mul_def, FundamentalGroup.inv_def, FundamentalGroup.toPath,
    FundamentalGroup.fromPath, symm_trans, Path.Homotopic.Quotient.trans_assoc]

/-- The image of a crossing under a twist. -/
theorem mapOfEq_twist_crossing (h : i < j) (hj : j ≤ g) (n : ℤ) (q q' : Bool × Bool) (k : ℕ) :
    FundamentalGroup.mapOfEq ⟨twist g h hj n, (twist g h hj n).continuous⟩ (twist_base h hj n)
      (crossing g q q' k) =
      (shift g i j n q k)⁻¹ * crossing g q q' k * shift g i j n q' k := by
  obtain ⟨γ, hγ, e⟩ := exists_path_shift h hj n q k
  obtain ⟨γ', hγ', e'⟩ := exists_path_shift h hj n q' k
  exact mapOfEq_switch (f := ⟨twist g h hj n, (twist g h hj n).continuous⟩) (twist_base h hj n)
    (twist_rightEnd h hj n k) (rightEnd_mem k q) (rightEnd_mem k q') hγ hγ' e e'

end Canon.StandardSurface

end
