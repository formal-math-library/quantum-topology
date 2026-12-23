/-
The surface of handles seen from above, in charts at its handles.
-/
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceHandles
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.CrossingSigns
import Canon.Trisection.Proofs.Evaluation.Plumbing
import Canon.Trisection.Proofs.Flat.HandleSheets

/-!
# The surface of handles seen from above

The surface of a closed braid word is seen from above without its far cap and without the part of
every handle over the rectangle about the lower half of the hole.  In the charts given by the
handle coordinates a link on what is seen is plumbed: the plane is below, the arches are above.

## Main definitions

* `HandleCalculus.Flat.IsVisible`: the points of the surface seen from above.
* `HandleCalculus.Flat.charts`: the charts at the handles.

## Main results

* `HandleCalculus.Flat.IsVisible.fderiv_up_neg`: the function decreases upwards there.
* `HandleCalculus.Flat.isPlumbed_of_isVisible`: links seen from above are plumbed.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.Link (planeCross)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} (w : BraidWord (n + 1))

/-- A point of the surface seen from above: neither on the far cap nor in a handle over the
rectangle about the lower half of the hole. -/
def IsVisible (p : E3) : Prop :=
  surfaceFun w p = 0 ∧ ‖p‖ ^ 2 < 2 ∧ ∀ (k : Fin (codeWord w).length) (q : ℝ × ℝ × ℝ),
    |q.1| ≤ 5 / 8 → q.2.2 + q.2.1 ^ 2 ∈ Icc (1 / 16 : ℝ) 1 →
      bump q.1 q.2.1 q.2.2 = q.2.2 → p ≠ handlePoint w k q

/-- The first two coordinates of a point of a handle do not see its height. -/
theorem handlePoint_apply_of_ne_two (k : Fin (codeWord w).length) (x y h h' : ℝ) {i : Fin 3}
    (hi : i ≠ 2) : handlePoint w k (x, y, h) i = handlePoint w k (x, y, h') i := by
  fin_cases i <;> first | exact absurd rfl hi | simp [handlePoint, StrandSystem.sweep]

/-- A point over the shadow of a point of a handle has the same coordinates but the height. -/
theorem eq_handlePoint_of_shadow {p : E3} {k : Fin (codeWord w).length} {x y : ℝ}
    (h0 : p 0 = handlePoint w k (x, y, 0) 0) (h1 : p 1 = handlePoint w k (x, y, 0) 1) :
    p = handlePoint w k (x, y, p 2 / handleScale) := by
  ext i
  fin_cases i
  · exact h0.trans (handlePoint_apply_of_ne_two w k x y _ _ (by decide))
  · exact h1.trans (handlePoint_apply_of_ne_two w k x y _ _ (by decide))
  · show p 2 = handlePoint w k _ 2
    rw [apply_two_handlePoint]
    field_simp [handleScale_pos.ne']

/-- In a window the handle coordinates are small. -/
theorem abs_add_abs_lt_of_mem_handleWindow {k : Fin (codeWord w).length} {p : E3}
    (h : p ∈ handleWindow w k) :
    |(handleCoords w k p).1| + |(handleCoords w k p).2.1| < 4 := by
  obtain ⟨-, ht, hr, -⟩ := h
  rw [abs_lt] at ht hr
  simp only [handleCoords]
  rcases abs_cases ((timeOffset w k p + handleSign (codeWord w) k * radialOffset w k p) / 2) with
    ⟨e, -⟩ | ⟨e, -⟩ <;>
  rcases abs_cases ((radialOffset w k p - handleSign (codeWord w) k * timeOffset w k p) / 2) with
    ⟨e', -⟩ | ⟨e', -⟩ <;>
  rw [e, e'] <;>
  rcases eq_or_eq_neg_of_sq_eq_sq (handleSign (codeWord w) k) 1
    (by rw [handleSign_sq, one_pow]) with hε | hε <;>
  rw [hε] <;> linarith

variable {w} {p : E3}

/-- A point of the surface off the plane, not on the far cap, is in a handle near the arch. -/
theorem exists_handlePoint_of_ne_zero (hf : surfaceFun w p = 0) (hp : ‖p‖ ^ 2 < 2)
    (h : p 2 ≠ 0) : ∃ k q, p = handlePoint w k q ∧ |q.1| < 5 / 8 ∧ |q.2.1| < 2 ∧ |q.2.2| < 4 := by
  obtain ⟨k, hk⟩ : ∃ k, handleBump w k p ≠ 0 := by
    by_contra! hc
    exact h (by linarith [surfaceFun_eq_neg w hp.le hc])
  obtain ⟨hpos, -⟩ := bounds_of_handleBump_ne_zero w k hk
  rw [handleBump, if_pos hpos] at hk
  exact ⟨k, handleCoords w k p, (handlePoint_handleCoords w k hpos).symm,
    not_le.1 fun h' => hk (bump_eq_zero_of_large (.inl h')),
    not_le.1 fun h' => hk (bump_eq_zero_of_large (.inr (.inl h'))),
    not_le.1 fun h' => hk (bump_eq_zero_of_large (.inr (.inr h')))⟩

/-- In a window the derivative upwards is the one in the coordinates of the handle. -/
theorem fderiv_up_eq {k : Fin (codeWord w).length} {x y h d : ℝ}
    (he : p = handlePoint w k (x, y, h)) (hsum : |x| + |y| < 4) (hk : p ∈ handleWindow w k)
    (hder : HasDerivAt (fun h' => bump x y h' - h') d h) :
    fderiv ℝ (surfaceFun w) p (EuclideanSpace.single 2 1) = d := by
  have hγ : HasDerivAt (fun s : ℝ => p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 2 1) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add p).congr_deriv (one_smul _ _)
  have hd := ((contDiff_surfaceFun w).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hγ (by simp)
  have ht : Tendsto (fun s : ℝ => p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (𝓝 0) (𝓝 p) :=
    by simpa using hγ.continuousAt.tendsto
  have hline : HasDerivAt (fun s : ℝ => h + s / handleScale) (1 / handleScale) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const _).const_add _
  have hd' : HasDerivAt
      (fun s : ℝ => handleScale * (bump x y (h + s / handleScale) - (h + s / handleScale))) d 0 :=
    ((hder.comp_of_eq (0 : ℝ) hline (by simp)).const_mul handleScale).congr_deriv (by
      field_simp [handleScale_pos.ne'])
  refine hd.unique (hd'.congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually ((isOpen_handleWindow w k).mem_nhds hk)] with s hs
  have e : p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) =
      handlePoint w k (x, y, h + s / handleScale) := by
    rw [eq_handlePoint_of_shadow w (p := p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (k := k) (x := x) (y := y)]
    · congr 3
      simp [he, apply_two_handlePoint]
      field_simp [handleScale_pos.ne']
    all_goals
      simp [he, handlePoint_apply_of_ne_two w k x y h 0]
  show surfaceFun w (p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = _
  rw [surfaceFun_of_mem_handleWindow w hs, e]
  rw [(handleCoords_handlePoint w k
    ⟨by linarith [abs_nonneg y], by linarith [abs_nonneg x]⟩).2]

namespace IsVisible

/-- Seen from above, a point with small coordinates at a handle is a shown point of it. -/
theorem isShown (hp : IsVisible w p) {k : Fin (codeWord w).length} {q : ℝ × ℝ × ℝ}
    (he : p = handlePoint w k q) (hq : |q.1| + |q.2.1| < 4) : IsShown q := by
  have hH : |q.2.2| < 5 := by
    have h2 : p 2 = handleScale * q.2.2 := he ▸ apply_two_handlePoint w k q
    rcases eq_or_ne (p 2) 0 with h0 | h0
    · rw [h0, eq_comm, mul_eq_zero, or_iff_right handleScale_pos.ne'] at h2
      rw [h2, abs_zero]
      norm_num
    · obtain ⟨j, r, hr, -, -, hrh⟩ := exists_handlePoint_of_ne_zero hp.1 hp.2.1 h0
      have e : p 2 = handleScale * r.2.2 := hr ▸ apply_two_handlePoint w j r
      rw [← mul_left_cancel₀ handleScale_pos.ne' (e.symm.trans h2)]
      linarith
  have hf := hp.1
  rw [he, surfaceFun_handlePoint w k ⟨hq, hH⟩, mul_eq_zero, sub_eq_zero,
    or_iff_right handleScale_pos.ne'] at hf
  exact ⟨hf, fun h => hp.2.2 k q h.1 h.2 hf he⟩

/-- Upwards the function decreases: the visible surface is nowhere vertical. -/
theorem fderiv_up_neg (hp : IsVisible w p) :
    fderiv ℝ (surfaceFun w) p (EuclideanSpace.single 2 1) < 0 := by
  have hγ : HasDerivAt (fun s : ℝ => p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 2 1) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add p).congr_deriv (one_smul _ _)
  have hd := ((contDiff_surfaceFun w).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hγ (by simp)
  have ht : Tendsto (fun s : ℝ => p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (𝓝 0) (𝓝 p) :=
    by simpa using hγ.continuousAt.tendsto
  by_cases hk : ∃ k, p ∈ handleWindow w k
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨x, y, h, hc⟩ : ∃ x y h, handleCoords w k p = (x, y, h) := ⟨_, _, _, rfl⟩
    have he : p = handlePoint w k (x, y, h) := hc ▸ (handlePoint_handleCoords w k hk.1).symm
    have hsum : |x| + |y| < 4 := by simpa [hc] using abs_add_abs_lt_of_mem_handleWindow w hk
    obtain ⟨d, hd0, hder⟩ := (hp.isShown he hsum).exists_deriv_neg
    exact (fderiv_up_eq he hsum hk hder).trans_lt hd0
  · push Not at hk
    refine lt_of_eq_of_lt (hd.unique (((hasDerivAt_id' (0 : ℝ)).const_add (p 2)).fun_neg
      |>.congr_of_eventuallyEq ?_)) (by norm_num : (-1 : ℝ) < 0)
    have h2 : ∀ᶠ z in 𝓝 p, ‖z‖ ^ 2 < 2 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hp.2.1
    filter_upwards [ht.eventually (eventually_all.2 fun k =>
      handleBump_eventually_eq_zero w k (hk k)), ht.eventually h2] with s hs hs2
    show surfaceFun w (p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = _
    rw [surfaceFun_eq_neg w hs2.le hs]
    simp

end IsVisible

variable (w) {N : ℕ} (σ : Fin N → Fin (codeWord w).length)

/-- The shadow of the plane at a handle, in coordinates whose first axis runs along the meridian
and whose second one runs along the rim. -/
def shadowMap (k : Fin (codeWord w).length) (z : ℝ × ℝ) : ℝ × ℝ :=
  (handlePoint w k (5 / 8 * z.2, -z.1 / 4, 0) 0, handlePoint w k (5 / 8 * z.2, -z.1 / 4, 0) 1)

/-- The coordinates of a shadow at a handle. -/
def shadowInv (k : Fin (codeWord w).length) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-4 * (handleCoords w k !₂[z.1, z.2, 0]).2.1, 8 / 5 * (handleCoords w k !₂[z.1, z.2, 0]).1)

theorem point_shadowMap (k : Fin (codeWord w).length) (z : ℝ × ℝ) :
    !₂[(shadowMap w k z).1, (shadowMap w k z).2, (0 : ℝ)] =
      handlePoint w k (5 / 8 * z.2, -z.1 / 4, 0) := by
  ext i
  fin_cases i <;> simp [shadowMap, apply_two_handlePoint]

theorem shadowInv_shadowMap (k : Fin (codeWord w).length) {z : ℝ × ℝ}
    (h : |z.1| < 3 ∧ |z.2| < 3) : shadowInv w k (shadowMap w k z) = z := by
  rw [shadowInv, point_shadowMap, (handleCoords_handlePoint w k (q := (5 / 8 * z.2, -z.1 / 4, 0))
    ⟨?_, ?_⟩).2]
  · exact Prod.ext (by simp; ring) (by simp; ring)
  all_goals
    simp only [abs_mul, abs_div, abs_neg]
    norm_num
    linarith [abs_nonneg z.1, abs_nonneg z.2]

theorem abs_lt_of_mem_openSquare {r : ℝ} {z : ℝ × ℝ} (h : z ∈ openSquare r) :
    |z.1| < r ∧ |z.2| < r :=
  ⟨abs_lt.2 h.1, abs_lt.2 h.2⟩

theorem abs_le_of_mem_closedSquare {r : ℝ} {z : ℝ × ℝ} (h : z ∈ closedSquare r) :
    |z.1| ≤ r ∧ |z.2| ≤ r :=
  ⟨abs_le.2 h.1, abs_le.2 h.2⟩

theorem isOpen_image_shadowMap (k : Fin (codeWord w).length) :
    IsOpen (shadowMap w k '' openSquare 3) := by
  have hc : ContinuousOn (fun z => shadowInv w k z)
      {z : ℝ × ℝ | 0 < alongRay w k !₂[z.1, z.2, 0]} := by
    intro z hz
    have h : ContinuousAt (fun z : ℝ × ℝ => handleCoords w k !₂[z.1, z.2, (0 : ℝ)]) z :=
      ((contDiffAt_handleCoords w k hz).continuousAt).comp
        (f := fun z : ℝ × ℝ => (!₂[z.1, z.2, 0] : E3)) (by fun_prop)
    exact ((h.snd.fst.const_mul (-4 : ℝ)).prodMk (h.fst.const_mul (8 / 5 : ℝ))).continuousWithinAt
  have ho := hc.isOpen_inter_preimage
    ((isOpen_alongRay_pos w k).preimage (by fun_prop))
    (isOpen_Ioo.prod isOpen_Ioo : IsOpen (openSquare 3))
  convert ho using 1
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, by rwa [mem_preimage, shadowInv_shadowMap w k (abs_lt_of_mem_openSquare hq)]⟩
    show 0 < alongRay w k _
    rw [point_shadowMap]
    obtain ⟨h1, h2⟩ := abs_lt_of_mem_openSquare hq
    refine (handleCoords_handlePoint w k ⟨?_, ?_⟩).1 <;>
      simp only [abs_mul, abs_div, abs_neg] <;> norm_num <;>
      linarith [abs_nonneg q.1, abs_nonneg q.2]
  · rintro ⟨hpos, hq⟩
    refine ⟨_, hq, ?_⟩
    obtain ⟨x, y, h, hc⟩ : ∃ x y h, handleCoords w k !₂[z.1, z.2, (0 : ℝ)] = (x, y, h) :=
      ⟨_, _, _, rfl⟩
    have he := handlePoint_handleCoords w k (p := !₂[z.1, z.2, (0 : ℝ)]) hpos
    rw [hc] at he
    simp only [shadowInv, hc, shadowMap, show (5 : ℝ) / 8 * (8 / 5 * x) = x by ring,
      show -(-4 * y) / 4 = y by ring]
    rw [← handlePoint_apply_of_ne_two w k x y h 0 (by decide),
      ← handlePoint_apply_of_ne_two w k x y h 0 (by decide), he]
    simp

theorem contDiff_shadowMap (k : Fin (codeWord w).length) : ContDiff ℝ ∞ (shadowMap w k) := by
  have h := (contDiff_handlePoint w k).comp
    (show ContDiff ℝ ∞ fun z : ℝ × ℝ => (5 / 8 * z.2, -z.1 / 4, (0 : ℝ)) by fun_prop)
  exact (contDiff_euclidean.1 h 0).prodMk (contDiff_euclidean.1 h 1)

theorem planeCross_shadowMap (k : Fin (codeWord w).length) (z : ℝ × ℝ) :
    0 < planeCross (fderiv ℝ (shadowMap w k) z (1, 0)) (fderiv ℝ (shadowMap w k) z (0, 1)) := by
  have : NeZero w.length := ⟨by have := k.isLt; have := length_codeWord w; omega⟩
  set P := toStrip w ((k : ℕ) : ℤ) (5 / 8 * z.2, -z.1 / 4, 0)
  have key : ∀ a : ℝ × ℝ, fderiv ℝ (shadowMap w k) z a =
      (stripVelocity w P (handleScale * (5 / 8 * a.2 + handleSign (codeWord w) k * (a.1 / 4)),
          handleScale * (handleSign (codeWord w) k * (5 / 8 * a.2) - a.1 / 4), 0) 0,
        stripVelocity w P (handleScale * (5 / 8 * a.2 + handleSign (codeWord w) k * (a.1 / 4)),
          handleScale * (handleSign (codeWord w) k * (5 / 8 * a.2) - a.1 / 4), 0) 1) := fun a => by
    have hl : HasDerivAt (fun s : ℝ => z + s • a) a 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z).congr_deriv (one_smul _ _)
    have h1 : HasDerivAt (fun s : ℝ => (z + s • a).1) a.1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    have h2 : HasDerivAt (fun s : ℝ => (z + s • a).2) a.2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    have hq := hasDerivAt_stripPoint_comp w (hasDerivAt_toStrip w (k := ((k : ℕ) : ℤ))
      ((h2.const_mul (5 / 8)).prodMk ((h1.fun_neg.div_const 4).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)))))
    simp only [← handlePoint_eq, codeStep_natCast, zero_smul, add_zero] at hq
    have hi : ∀ i : Fin 3, HasDerivAt
        (fun s : ℝ => handlePoint w k (5 / 8 * (z + s • a).2, -(z + s • a).1 / 4, 0) i)
        (stripVelocity w P (handleScale * (5 / 8 * a.2 + handleSign (codeWord w) k * (a.1 / 4)),
          handleScale * (handleSign (codeWord w) k * (5 / 8 * a.2) - a.1 / 4), 0) i) 0 := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq).congr_deriv (by
        simp only [PiLp.proj_apply, mul_zero, P]
        ring_nf)
    exact (((contDiff_shadowMap w k).differentiable (by simp)
      z).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ((hi 0).prodMk (hi 1))
  rw [key, key]
  have hL := word_length_pos w k
  have he := handleSign_mul_self w k
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * (P.1 / w.length))
  simp only [planeCross, stripVelocity, mul_zero, zero_div, add_zero, zero_add, zero_sub,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpos : 0 < Real.exp (-P.2.1) ^ 2 * (2 * Real.pi / w.length) * handleScale ^ 2 :=
    mul_pos (mul_pos (pow_pos (Real.exp_pos _) 2) (div_pos (by positivity) hL))
      (pow_pos handleScale_pos 2)
  refine lt_of_lt_of_eq (mul_pos hpos (show (0 : ℝ) < 5 / 16 by norm_num)) ?_
  linear_combination
    (-(5 / 32) * (1 + handleSign (codeWord w) k * handleSign (codeWord w) k)) *
        (Real.exp (-P.2.1) ^ 2 * (2 * Real.pi / w.length) * handleScale ^ 2) * hcs -
      5 / 32 * (Real.exp (-P.2.1) ^ 2 * (2 * Real.pi / w.length) * handleScale ^ 2) * he

theorem shadowMap_mem_window (k : Fin (codeWord w).length) {z : ℝ × ℝ}
    (h : |z.1| ≤ 2 ∧ |z.2| ≤ 2) :
    !₂[(shadowMap w k z).1, (shadowMap w k z).2, (0 : ℝ)] ∈ handleWindow w k := by
  rw [point_shadowMap]
  refine handlePoint_mem_handleWindow w k ⟨?_, by norm_num⟩
  simp only [abs_mul, abs_div, abs_neg]
  norm_num
  linarith

/-- The charts at the handles `σ`, with the level half-way up to the arches. -/
def charts (hσ : Injective σ) : PlumbingCharts N where
  map i := shadowMap w (σ i)
  inv i := shadowInv w (σ i)
  level _ := handleScale / 2
  depth _ := handleScale
  depth_pos _ := handleScale_pos
  contDiff_map i := contDiff_shadowMap w (σ i)
  isOpen_image i := isOpen_image_shadowMap w (σ i)
  contDiffOn_inv i := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := abs_lt_of_mem_openSquare hq
    have hpos : 0 < alongRay w (σ i) !₂[(shadowMap w (σ i) q).1, (shadowMap w (σ i) q).2, 0] := by
      rw [point_shadowMap]
      refine (handleCoords_handlePoint w (σ i) ⟨?_, ?_⟩).1 <;>
        simp only [abs_mul, abs_div, abs_neg] <;> norm_num <;>
        linarith [abs_nonneg q.1, abs_nonneg q.2]
    have h : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => handleCoords w (σ i) !₂[z.1, z.2, (0 : ℝ)])
        (shadowMap w (σ i) q) :=
      (contDiffAt_handleCoords w (σ i) hpos).comp _ (f := fun z : ℝ × ℝ =>
        (!₂[z.1, z.2, 0] : E3)) (contDiff_euclidean.2 fun l => by
          fin_cases l <;> simp <;> fun_prop).contDiffAt
    exact ((contDiffAt_const.mul h.snd.fst).prodMk
      (contDiffAt_const.mul h.fst)).contDiffWithinAt
  inv_map i q hq := shadowInv_shadowMap w (σ i) (abs_lt_of_mem_openSquare hq)
  det_pos i q _ := planeCross_shadowMap w (σ i) q
  disjoint i i' hne := disjoint_left.2 fun z ⟨a, ha, ea⟩ ⟨b, hb, eb⟩ => by
    have h1 := shadowMap_mem_window w (σ i) (abs_le_of_mem_closedSquare ha)
    have h2 := shadowMap_mem_window w (σ i') (abs_le_of_mem_closedSquare hb)
    rw [ea] at h1
    rw [eb] at h2
    exact disjoint_left.1 (disjoint_handleWindow w (σ i) (hσ.ne hne)) h1 h2

variable {w σ}

/-- Over a square, a point is a point of the handle with the same coordinates. -/
theorem exists_of_mem_over {hσ : Injective σ} {i : Fin N} {r : ℝ} (hr : r < 3) {x : E3}
    (hx : x ∈ (charts w σ hσ).over i r) :
    |((charts w σ hσ).coord i x).1| ≤ r ∧ |((charts w σ hσ).coord i x).2| ≤ r ∧
      x = handlePoint w (σ i) (5 / 8 * ((charts w σ hσ).coord i x).2,
        -((charts w σ hσ).coord i x).1 / 4, x 2 / handleScale) := by
  obtain ⟨z, hz, he⟩ := hx
  obtain ⟨h1, h2⟩ := abs_le_of_mem_closedSquare hz
  have hc : (charts w σ hσ).coord i x = z := by
    show shadowInv w (σ i) (x 0, x 1) = z
    rw [← he]
    exact shadowInv_shadowMap w (σ i) ⟨by linarith, by linarith⟩
  rw [hc]
  exact ⟨h1, h2, eq_handlePoint_of_shadow w (congrArg Prod.fst he).symm
    (congrArg Prod.snd he).symm⟩

/-- A point of a handle over the square `r`. -/
theorem mem_over_of_eq {hσ : Injective σ} {i : Fin N} {r : ℝ} {x : E3} {a b h : ℝ}
    (he : x = handlePoint w (σ i) (a, b, h)) (ha : |a| ≤ 5 / 8 * r) (hb : |b| ≤ r / 4) :
    x ∈ (charts w σ hσ).over i r := by
  rw [abs_le] at ha hb
  refine ⟨(-4 * b, 8 / 5 * a), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
  show shadowMap w (σ i) _ = (x 0, x 1)
  simp only [shadowMap, show (5 : ℝ) / 8 * (8 / 5 * a) = a by ring,
    show -(-4 * b) / 4 = b by ring, he]
  exact Prod.ext (handlePoint_apply_of_ne_two w (σ i) a b 0 h (i := 0) (by decide))
    (handlePoint_apply_of_ne_two w (σ i) a b 0 h (i := 1) (by decide))

/-- Links seen from above are plumbed. -/
theorem isPlumbed_of_isVisible (hσ : Bijective σ) (M : Canon.Link)
    (hM : ∀ j t, IsVisible w (M.curve j t)) : IsPlumbed (charts w σ hσ.1) M := by
  set P := charts w σ hσ.1 with hP
  have hlev : ∀ i, P.level i = handleScale / 2 := fun _ => rfl
  have hdep : ∀ i, P.depth i = handleScale := fun _ => rfl
  have hs := handleScale_pos
  -- over a square of half side two the heights are zero or high
  have key : ∀ i j t, M.curve j t ∈ P.over i 2 →
      (M.curve j t 2 = 0 ∨ (handleScale * (3 / 4) < M.curve j t 2 ∧
        |(P.coord i (M.curve j t)).2| < 1)) ∧
      (M.curve j t 2 = 0 → |(P.coord i (M.curve j t)).2| ≤ 1 →
        |(P.coord i (M.curve j t)).1| < 1) := by
    intro i j t hx
    obtain ⟨h1, h2, he⟩ := exists_of_mem_over (by norm_num) hx
    set u := (P.coord i (M.curve j t)).1
    set v := (P.coord i (M.curve j t)).2
    set z := M.curve j t 2
    rw [abs_le] at h1 h2
    have hw : |(-u / 4)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hxv : |5 / 8 * v| ≤ 5 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hsh := (hM j t).isShown he (by dsimp only; linarith)
    refine ⟨(hsh.eq_zero_or_high hw).imp (fun h => ?_) fun h => ⟨?_, ?_⟩, fun hz hv => ?_⟩
    · exact (div_eq_zero_iff.1 h).resolve_right hs.ne'
    · have h' := h.1
      simp only [lt_div_iff₀ hs] at h'
      linarith
    · have h' := h.2
      simp only [abs_mul] at h'
      norm_num at h'
      linarith
    · have h' := hsh.abs_lt_quarter hw (by simp [hz]) (by
        dsimp only
        rw [abs_mul]
        norm_num
        linarith)
      simp only [abs_div, abs_neg] at h'
      norm_num at h'
      linarith
  constructor
  · intro j t h0
    set γ := M.curve j
    have hd : HasDerivAt γ (deriv γ t) t :=
      ((M.smooth j).differentiable (by simp) t).hasDerivAt
    have hl : ∀ l : Fin 3, HasDerivAt (fun s => γ s l) (deriv γ t l) t := fun l =>
      (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t hd
    have he := ((hl 0).prodMk (hl 1)).deriv.symm.trans h0
    have hv : deriv γ t = deriv γ t 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      ext l
      fin_cases l
      · simpa using congrArg Prod.fst he
      · simpa using congrArg Prod.snd he
      · simp
    have hz : fderiv ℝ (surfaceFun w) (γ t) (deriv γ t) = 0 :=
      (((contDiff_surfaceFun w).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t
        hd).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (.of_forall fun s => (hM j s).1))
    rw [hv, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left (hM j t).fderiv_up_neg.ne] at hz
    exact M.deriv_ne_zero j t (hv.trans (by rw [hz, zero_smul]))
  · intro i j t hx
    rw [hlev]
    rcases (key i j t hx).1 with h | ⟨h, -⟩
    · rw [h]; linarith
    · intro e; linarith
  · intro i j t hx hlt
    rw [hlev] at hlt
    rw [hlev, hdep]
    rcases (key i j t hx).1 with h | ⟨h, -⟩ <;> linarith
  · intro i j t hx hlt
    rw [hlev] at hlt
    obtain ⟨h, h'⟩ := key i j t hx
    refine h' (h.resolve_right fun h => ?_)
    linarith [h.1]
  · intro i j t hx hlt _
    rw [hlev] at hlt
    refine ((key i j t hx).1.resolve_left fun h => ?_).2
    linarith
  · refine fun i => ⟨true, fun j t hx _ hv => iff_of_true ?_ rfl⟩
    rw [hlev]
    rcases (key i j t hx).1 with h | ⟨-, h⟩ <;> linarith
  · intro j j' t t' he hne
    have e0 : M.curve j t 0 = M.curve j' t' 0 := congrArg Prod.fst he
    have e1 : M.curve j t 1 = M.curve j' t' 1 := congrArg Prod.snd he
    have hne' : M.curve j t ≠ M.curve j' t' := fun e => hne (M.eq_imp j j' t t' e)
    have hz : M.curve j t 2 ≠ M.curve j' t' 2 := fun e => hne' (by
      ext l
      fin_cases l
      exacts [e0, e1, e])
    obtain ⟨k, x, y, hx, hy, hk, hk'⟩ : ∃ k x y, |x| < 5 / 8 ∧ |y| < 2 ∧
        M.curve j t = handlePoint w k (x, y, M.curve j t 2 / handleScale) ∧
        M.curve j' t' = handlePoint w k (x, y, M.curve j' t' 2 / handleScale) := by
      have step : ∀ a b : E3, a 0 = b 0 → a 1 = b 1 → IsVisible w a → a 2 ≠ 0 →
          ∃ k x y, |x| < 5 / 8 ∧ |y| < 2 ∧ a = handlePoint w k (x, y, a 2 / handleScale) ∧
            b = handlePoint w k (x, y, b 2 / handleScale) := by
        intro a b ha hb hva h2
        obtain ⟨k, ⟨x, y, h⟩, hk, hx, hy, -⟩ :=
          exists_handlePoint_of_ne_zero hva.1 hva.2.1 h2
        refine ⟨k, x, y, hx, hy, eq_handlePoint_of_shadow w ?_ ?_,
          eq_handlePoint_of_shadow w ?_ ?_⟩ <;>
        simp only [← ha, ← hb] <;> rw [hk] <;>
          exact handlePoint_apply_of_ne_two w k x y h 0 (by decide)
      by_cases h2 : M.curve j t 2 = 0
      · obtain ⟨k, x, y, hx, hy, h, h'⟩ :=
          step _ _ e0.symm e1.symm (hM j' t') fun h => hz (h2.trans h.symm)
        exact ⟨k, x, y, hx, hy, h', h⟩
      · exact step _ _ e0 e1 (hM j t) h2
    obtain ⟨i, rfl⟩ := hσ.2 k
    have hsum : |x| + |y| < 4 := by linarith
    rcases ((hM j t).isShown hk hsum).eq_or_over ((hM j' t').isShown hk' hsum) rfl rfl with
      h | ⟨h1, h2, h⟩
    · exact absurd (hk.trans ((congrArg _ h).trans hk'.symm)) hne'
    refine ⟨i, mem_over_of_eq hk (by linarith) (by linarith), ?_⟩
    rw [hlev]
    simp only [div_eq_zero_iff, hs.ne', or_false, lt_div_iff₀ hs] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact iff_of_true (by linarith) (by linarith)
    · exact iff_of_false (by linarith) (by linarith)

end HandleCalculus.Flat

end
