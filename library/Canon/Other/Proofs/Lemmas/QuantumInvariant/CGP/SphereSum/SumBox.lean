import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Basic
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.MovedPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CollaredPicture
import Canon.Other.Proofs.Skein.ModelBox
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The box in the capped ball

A motion of space carries the cube into the ball of radius four over the unit ball, and
the vertical lines in the middle plane away from the middle onto radial lines. Pulled back by it a
radial row
in the collar is a straight row below the cube.

## Main definitions

* `Canon.ballBox`: the map of space.

## Main results

* `Canon.exists_motion_ballBox`
* `Canon.closedBall_one_subset_ballBox`, `Canon.ballBox_mem_ball`
* `Canon.Skein.IsRadialRow.isStraightRow`, `Canon.Skein.IsRadialRow.isStraightRow_top`
* `Canon.Skein.IsRadialRow.isCollared`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The width of the box at a height: the distance to the middle from the distance three eighths
on, and at least that near the middle. -/
def ballBoxWidth (y : ℝ) : ℝ :=
  √(y ^ 2 + 21 / 100 * Real.smoothTransition ((9 / 64 - y ^ 2) * (576 / 17)))

lemma sq_ballBoxWidth (y : ℝ) : ballBoxWidth y ^ 2 =
    y ^ 2 + 21 / 100 * Real.smoothTransition ((9 / 64 - y ^ 2) * (576 / 17)) :=
  Real.sq_sqrt (by
    have := Real.smoothTransition.nonneg ((9 / 64 - y ^ 2) * (576 / 17))
    positivity)

/-- Near the middle the width makes up for the height. -/
lemma le_sq_ballBoxWidth_add_sq (y : ℝ) : 21 / 100 ≤ ballBoxWidth y ^ 2 + y ^ 2 := by
  rw [sq_ballBoxWidth]
  have := Real.smoothTransition.nonneg ((9 / 64 - y ^ 2) * (576 / 17))
  rcases le_total (y ^ 2) (1 / 9) with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    nlinarith
  · nlinarith

lemma abs_le_ballBoxWidth (y : ℝ) : |y| ≤ ballBoxWidth y := by
  refine Real.abs_le_sqrt (le_add_of_nonneg_right ?_)
  have := Real.smoothTransition.nonneg ((9 / 64 - y ^ 2) * (576 / 17))
  positivity

lemma le_ballBoxWidth (y : ℝ) : 1 / 4 ≤ ballBoxWidth y := by
  have h0 : 0 ≤ ballBoxWidth y := Real.sqrt_nonneg _
  nlinarith [le_sq_ballBoxWidth_add_sq y, abs_le_ballBoxWidth y, sq_abs y, abs_nonneg y]

lemma ballBoxWidth_pos (y : ℝ) : 0 < ballBoxWidth y :=
  lt_of_lt_of_le (by norm_num) (le_ballBoxWidth y)

lemma contDiff_ballBoxWidth : ContDiff ℝ ∞ ballBoxWidth := by
  refine ContDiff.sqrt ((contDiff_id.pow 2).add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const)))) fun y ↦ ?_
  exact (Real.sqrt_pos.1 (ballBoxWidth_pos y)).ne'

lemma ballBoxWidth_eq {y : ℝ} (hy : 3 / 8 ≤ |y|) : ballBoxWidth y = |y| := by
  rw [ballBoxWidth, Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs y]), mul_zero,
    add_zero, Real.sqrt_sq_eq_abs]

lemma ballBoxWidth_le {y : ℝ} (hy : |y| ≤ 16 / 15) : ballBoxWidth y ≤ 16 / 15 := by
  rcases le_total (3 / 8) |y| with h | h
  · rwa [ballBoxWidth_eq h]
  · nlinarith [sq_ballBoxWidth y, Real.smoothTransition.le_one ((9 / 64 - y ^ 2) * (576 / 17)),
      sq_abs y, abs_nonneg y]

/-- The box: the cube with its width bent towards the top and the bottom, scaled. -/
def ballBox (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[11 / 5 * (v 0 * ballBoxWidth (v 1)), 11 / 5 * v 1, 11 / 5 * v 2]

/-- The box is the end of a motion of space. -/
theorem exists_motion_ballBox : ∃ Φ : AmbientIsotopy, Φ.toFun 1 = ballBox := by
  set a : ℝ → ℝ := fun u => 1 + Real.smoothTransition u * (6 / 5)
  set w : ℝ → ℝ → ℝ := fun u y => 1 + Real.smoothTransition u * (ballBoxWidth y - 1)
  have ha : ∀ u, 0 < a u := fun u => by
    have := Real.smoothTransition.nonneg u
    simp only [a]
    positivity
  have hw : ∀ u y, 0 < w u y := fun u y => by
    simp only [w]
    nlinarith [le_ballBoxWidth y, Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u]
  have hwc : ContDiff ℝ ∞ (uncurry w) := by
    simp only [w, uncurry_def]
    exact contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((contDiff_ballBoxWidth.comp contDiff_snd).sub contDiff_const))
  have hac : ContDiff ℝ ∞ fun p : ℝ × E3 => a p.1 :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 i := fun i =>
    (contDiff_piLp_apply (p := 2) (i := i)).comp contDiff_snd
  refine ⟨⟨fun u v => !₂[a u * (v 0 * w u (v 1)), a u * v 1, a u * v 2],
    fun u v => !₂[v 0 / a u / w u (v 1 / a u), v 1 / a u, v 2 / a u], ?_, ?_, fun u v => ?_,
    fun u v => ?_, fun v => ?_⟩, ?_⟩
  · refine contDiff_piLp 2 |>.2 fun i => ?_
    fin_cases i
    exacts [hac.mul ((hc 0).mul (hwc.comp (contDiff_fst.prodMk (hc 1)))), hac.mul (hc 1),
      hac.mul (hc 2)]
  · refine contDiff_piLp 2 |>.2 fun i => ?_
    fin_cases i
    exacts [((hc 0).div hac fun p => (ha _).ne').div (hwc.comp (contDiff_fst.prodMk
      ((hc 1).div hac fun p => (ha _).ne'))) fun p => (hw _ _).ne',
      (hc 1).div hac fun p => (ha _).ne', (hc 2).div hac fun p => (ha _).ne']
  · have := (ha u).ne'
    have := (hw u (v 1)).ne'
    ext i
    fin_cases i <;> simp [mul_div_cancel_left₀, *]
  · have := (ha u).ne'
    have := (hw u (v 1 / a u)).ne'
    ext i
    fin_cases i <;> simp [*] <;> field_simp
  · ext i
    fin_cases i <;> simp [a, w, Real.smoothTransition.zero]
  · funext v
    simp [a, w, ballBox, Real.smoothTransition.one]
    norm_num

lemma norm_ballBox_sq (v : E3) : ‖ballBox v‖ ^ 2 =
    121 / 25 * ((v 0 * ballBoxWidth (v 1)) ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  simp [ballBox, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  ring

/-- The cube with the column below it goes into the ball of radius four. -/
theorem ballBox_mem_ball {v : E3} (h0 : |v 0| ≤ 1)
    (h1 : v 1 ∈ Icc (-(16 / 15) : ℝ) (16 / 15)) (h2 : |v 2| ≤ 1) : ballBox v ∈ ball (0 : E3) 4 := by
  rw [mem_ball_zero_iff]
  have h := norm_ballBox_sq v
  have hw : (v 0 * ballBoxWidth (v 1)) ^ 2 ≤ (16 / 15) ^ 2 := by
    rw [mul_pow]
    calc v 0 ^ 2 * ballBoxWidth (v 1) ^ 2 ≤ 1 * (16 / 15) ^ 2 := by
          gcongr
          · exact (sq_le_one_iff_abs_le_one _).2 h0
          · exact (ballBoxWidth_pos _).le
          · exact ballBoxWidth_le (abs_le.2 h1)
      _ = _ := one_mul _
  nlinarith [norm_nonneg (ballBox v), (sq_le_one_iff_abs_le_one _).2 h2,
    mul_nonneg (sub_nonneg.2 h1.1) (sub_nonneg.2 h1.2)]

/-- The box covers the unit ball. -/
theorem closedBall_one_subset_ballBox :
    closedBall (0 : E3) 1 ⊆ ballBox '' Skein.modelBox := by
  intro w hw
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  refine ⟨Φ.invFun 1 w, ?_, hΦ ▸ Φ.right_inv 1 w⟩
  set v := Φ.invFun 1 w
  have hv : ballBox v = w := hΦ ▸ Φ.right_inv 1 w
  have h := norm_ballBox_sq v
  rw [hv] at h
  have hn : ‖w‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.1 hw, norm_nonneg w]
  intro i
  by_contra hlt
  have h1 : 1 ≤ v i ^ 2 := by nlinarith [sq_abs (v i), abs_nonneg (v i), not_lt.1 hlt]
  have hw2 : v i ^ 2 * ballBoxWidth (v 1) ^ 2 ≥ 1 * ballBoxWidth (v 1) ^ 2 := by gcongr
  fin_cases i <;> simp at h1 hw2 <;>
    nlinarith [sq_nonneg (v 0 * ballBoxWidth (v 1)), sq_nonneg (v 1), sq_nonneg (v 2),
      le_sq_ballBoxWidth_add_sq (v 1)]

/-- Low in the middle plane the box carries vertical lines onto radial lines. -/
theorem ballBox_radial (x : ℝ) {y : ℝ} (hy : y ≤ -(3 / 8)) :
    ballBox !₂[x, y, 0] = (11 / 5 * -y) • !₂[x, -1, 0] := by
  have hw : ballBoxWidth y = -y := by
    rw [ballBoxWidth_eq (le_trans (by linarith) (neg_le_abs y)), abs_of_nonpos (by linarith)]
  ext i
  fin_cases i <;> simp [ballBox, hw]
  ring

/-- The differential of the box below the height `-3/8`. -/
theorem fderiv_ballBox {v : E3} (hv : v 1 < -(3 / 8)) (u : E3) :
    fderiv ℝ ballBox v u =
      !₂[-(11 / 5) * (u 0 * v 1 + v 0 * u 1), 11 / 5 * u 1, 11 / 5 * u 2] := by
  have hd : DifferentiableAt ℝ ballBox v := by
    obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
    rw [← hΦ]
    exact ((Φ.smooth_at 1).differentiable (by simp)) v
  have he : ∀ᶠ z in nhds v,
      ballBox z = !₂[-(11 / 5) * (z 0 * z 1), 11 / 5 * z 1, 11 / 5 * z 2] := by
    filter_upwards [((EuclideanSpace.proj (1 : Fin 3)).continuous.continuousAt (x := v)).eventually
      (Iio_mem_nhds (show (EuclideanSpace.proj (1 : Fin 3)) v < -(3 / 8) from hv))] with z hz
    have hz' : z 1 < -(3 / 8) := hz
    rw [ballBox, ballBoxWidth_eq (le_trans (by linarith) (neg_le_abs (z 1))),
      abs_of_nonpos (show z 1 ≤ 0 by linarith)]
    congr 1
    funext i
    fin_cases i <;> simp
  have hp : ∀ i : Fin 3, HasFDerivAt (fun z : E3 => z i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ) v :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have key : ∀ i : Fin 3, fderiv ℝ ballBox v u i =
      fderiv ℝ (fun z => (!₂[-(11 / 5) * (z 0 * z 1), 11 / 5 * z 1, 11 / 5 * z 2] : E3) i) v u :=
    fun i => by
    rw [← Filter.EventuallyEq.fderiv_eq (he.mono fun z hz => congrArg (fun q : E3 => q i) hz)]
    exact (DFunLike.congr_fun ((EuclideanSpace.proj i).hasFDerivAt.comp v hd.hasFDerivAt).fderiv
      u).symm
  ext i
  rw [key]
  fin_cases i
  · refine (DFunLike.congr_fun (((hp 0).mul (hp 1)).const_mul _).fderiv u).trans ?_
    simp
    ring
  · refine (DFunLike.congr_fun ((hp 1).const_mul _).fderiv u).trans ?_
    simp
  · refine (DFunLike.congr_fun ((hp 2).const_mul _).fderiv u).trans ?_
    simp

namespace Skein

open RibbonTangle (IsEnd)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A picture that the box carries onto a radial row in the collar goes on straight below the
cube and a little into it. -/
theorem IsRadialRow.isStraightRow {P Q : SpacePicture κ Coupon} {t : List (TangleEnd κ)}
    {x : Fin t.length → ℝ} (h : IsRadialRow P t x)
    (hdir : ∀ d ∈ Q.ribbons, d.direction.proj = d.framed.proj)
    (hQ : (Q.restrict (ballBox ⁻¹' collarShell)).map ballBox = P) {b : ℝ}
    (hb : b ≤ -(24 / 25)) : IsStraightRow Q t x (-(16 / 15)) b := by
  have hcol : ∀ z ∈ columnBox (-(16 / 15)) b, ballBox z ∈ collarShell := fun z hz => by
    obtain ⟨h0, h2, h1⟩ := hz
    refine ⟨?_, mem_ball_zero_iff.1 (ballBox_mem_ball h0 ⟨h1.1, by linarith [h1.2]⟩ h2)⟩
    have := norm_ballBox_sq z
    nlinarith [norm_nonneg (ballBox z), sq_nonneg (z 0 * ballBoxWidth (z 1)), sq_nonneg (z 2),
      mul_nonneg (show 0 ≤ -(24 / 25) - z 1 by linarith [h1.2])
        (show 0 ≤ 24 / 25 - z 1 by linarith [h1.2])]
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  have hinj : Injective ballBox := hΦ ▸ Φ.injective_at 1
  refine ⟨h.strictMono, h.abs_lt, ?_, fun j y hy => ?_, fun d hd hU => ?_⟩
  · refine eq_empty_of_forall_notMem fun c hc => ?_
    obtain ⟨hc, p, hp⟩ := hc
    exact eq_empty_iff_forall_notMem.1 h.coupons _
      (hQ ▸ ⟨c, ⟨hc, p, hcol _ hp⟩, rfl⟩ : (ballBox ∘ c.1, c.2) ∈ P.coupons)
  · have hv : (!₂[x j, y, 0] : E3) ∈ columnBox (-(16 / 15)) b :=
      ⟨by simpa using (h.abs_lt j).le, by simp, by simpa using hy⟩
    have hy' : y ≤ -(3 / 8) := hy.2.trans (hb.trans (by norm_num))
    have hm := h.covered j (11 / 5 * -y) (by linarith [hy.2, hb])
      (ballBox_radial (x j) hy' ▸ hcol _ hv)
    rw [← hQ, ← ballBox_radial (x j) hy'] at hm
    obtain ⟨_, ⟨d, ⟨hd, -⟩, rfl⟩, he⟩ := hm
    exact ⟨d, hd, hinj he⟩
  · obtain ⟨⟨z, w⟩, ⟨z', u⟩, c⟩ := d
    obtain rfl : z' = z := hdir _ hd
    obtain ⟨u, rfl⟩ : ∃ u' : E3, (u' : TangentSpace (𝓡 3) z') = u := ⟨u, rfl⟩
    obtain ⟨w, rfl⟩ : ∃ w' : E3, (w' : TangentSpace (𝓡 3) z') = w := ⟨w, rfl⟩
    change z' ∈ _ at hU
    have hz : z' 1 < -(3 / 8) := lt_of_le_of_lt hU.2.2.2 (by linarith)
    have hz0 : ballBoxWidth (z' 1) = -z' 1 := by
      rw [ballBoxWidth_eq (le_trans (by linarith) (neg_le_abs (z' 1))),
        abs_of_nonpos (show z' 1 ≤ 0 by linarith)]
    have hP : (tangentMap (𝓡 3) (𝓡 3) ballBox ⟨z', w⟩, tangentMap (𝓡 3) (𝓡 3) ballBox ⟨z', u⟩, c) ∈
        P.ribbons := hQ ▸ ⟨_, ⟨hd, hcol z' hU⟩, rfl⟩
    obtain ⟨-, j, s, k, hs, he, hleft, ⟨hcolour, hsign⟩, hdirc⟩ := h.straight _ hP
    change ballBox z' = s • !₂[x j, -1, 0] at he
    have e0 := congrArg (fun q : E3 => q 0) he
    have e1 := congrArg (fun q : E3 => q 1) he
    have e2 := congrArg (fun q : E3 => q 2) he
    simp [ballBox, hz0] at e0 e1 e2
    have hx : z' 0 = x j := by
      have : s ≠ 0 := hs.ne'
      rw [show s = -(11 / 5 * z' 1) by linarith] at e0
      exact mul_right_cancel₀ (b := -(11 / 5 * z' 1)) (by linarith) (by linarith)
    have hdu : (tangentMap (𝓡 3) (𝓡 3) ballBox ⟨z', u⟩).2 = fderiv ℝ ballBox z' u := by
      show mfderiv (𝓡 3) (𝓡 3) ballBox z' u = _
      rw [mfderiv_eq_fderiv]
      rfl
    have hdw : (tangentMap (𝓡 3) (𝓡 3) ballBox ⟨z', w⟩).2 = fderiv ℝ ballBox z' w := by
      show mfderiv (𝓡 3) (𝓡 3) ballBox z' w = _
      rw [mfderiv_eq_fderiv]
      rfl
    have hc : ∀ i, coord i (tangentMap (𝓡 3) (𝓡 3) ballBox ⟨z', u⟩) =
        (fderiv ℝ ballBox z' u) i := fun i => congrArg (fun q : E3 => q i) hdu
    have hcw : ∀ i, coord i (tangentMap (𝓡 3) (𝓡 3) ballBox ⟨z', w⟩) =
        (fderiv ℝ ballBox z' w) i := fun i => congrArg (fun q : E3 => q i) hdw
    simp only [RibbonPoint.direction] at hdirc hleft hsign
    have hk := hdirc
    rw [hdu] at hk
    have k0 := congrArg (fun q : E3 => q 0) hk
    have k1 := congrArg (fun q : E3 => q 1) hk
    have k2 := congrArg (fun q : E3 => q 2) hk
    simp [fderiv_ballBox hz] at k0 k1 k2
    obtain ⟨hl2, hlc⟩ := hleft
    simp only [hc, hcw, RibbonPoint.direction, RibbonPoint.framed] at hl2 hlc hsign
    simp [fderiv_ballBox hz] at hl2 hlc hsign
    have hu0 : u 0 = 0 := by
      rw [show k = -(11 / 5 * u 1) by linarith, hx] at k0
      exact (mul_eq_zero.1 (show u 0 * z' 1 = 0 by linarith)).resolve_right (by linarith)
    refine ⟨j, hx, e2, ⟨hl2, ?_⟩, ⟨hcolour, ?_⟩, hu0, k2⟩
    · show 0 < u 0 * w 1 - u 1 * w 0
      rw [hu0] at hlc ⊢
      nlinarith
    · show bif (t.get j).2 then 0 < u 1 else u 1 < 0
      simp only [List.get_eq_getElem]
      cases hb : t[(j : ℕ)].2 <;> simp [hb] at hsign ⊢ <;> linarith

/-- Where the box goes into the collar, the picture keeps within radial lines below the middle. -/
lemma IsRadialRow.point_of_ribbon {P Q : SpacePicture κ Coupon} {t : List (TangleEnd κ)}
    {x : Fin t.length → ℝ} (h : IsRadialRow P t x)
    (hQ : (Q.restrict (ballBox ⁻¹' collarShell)).map ballBox = P)
    {d : RibbonPoint κ (𝓡 3) E3} (hd : d ∈ Q.ribbons)
    (hs : ballBox d.framed.proj ∈ collarShell) :
    d.framed.proj 1 < 0 ∧ d.framed.proj 2 = 0 ∧
      ∃ j, d.framed.proj 0 * ballBoxWidth (d.framed.proj 1) = x j * -(d.framed.proj 1) := by
  obtain ⟨-, j, s, -, hs', he, -⟩ := h.straight _ (hQ ▸ ⟨d, ⟨hd, hs⟩, rfl⟩ :
    (tangentMap (𝓡 3) (𝓡 3) ballBox d.framed, tangentMap (𝓡 3) (𝓡 3) ballBox d.direction,
      d.colour) ∈ P.ribbons)
  change ballBox d.framed.proj = s • !₂[x j, -1, 0] at he
  have e0 := congrArg (fun q : E3 => q 0) he
  have e1 := congrArg (fun q : E3 => q 1) he
  have e2 := congrArg (fun q : E3 => q 2) he
  simp [ballBox] at e0 e1 e2
  refine ⟨by linarith, e2, j, ?_⟩
  rw [show s = -(11 / 5 * d.framed.proj 1) by linarith] at e0
  linarith

/-- Above the cube a picture that the box carries onto a radial row is empty. -/
theorem IsRadialRow.isStraightRow_top {P Q : SpacePicture κ Coupon} {t : List (TangleEnd κ)}
    {x : Fin t.length → ℝ} (h : IsRadialRow P t x)
    (hQ : (Q.restrict (ballBox ⁻¹' collarShell)).map ballBox = P)
    (xe : Fin ([] : List (TangleEnd κ)).length → ℝ) :
    IsStraightRow Q [] xe 1 (21 / 20) := by
  have hcol : ∀ z ∈ columnBox 1 (21 / 20), ballBox z ∈ collarShell := fun z hz => by
    obtain ⟨h0, h2, h1⟩ := hz
    refine ⟨?_, mem_ball_zero_iff.1 (ballBox_mem_ball h0 ⟨by linarith [h1.1], by
      linarith [h1.2]⟩ h2)⟩
    have := norm_ballBox_sq z
    nlinarith [norm_nonneg (ballBox z), sq_nonneg (z 0 * ballBoxWidth (z 1)), sq_nonneg (z 2),
      mul_nonneg (show 0 ≤ z 1 - 1 by linarith [h1.1]) (show 0 ≤ z 1 + 1 by linarith [h1.1])]
  refine ⟨fun j => j.elim0, fun j => j.elim0, eq_empty_of_forall_notMem fun c hc => ?_,
    fun j => j.elim0, fun d hd hU => ?_⟩
  · obtain ⟨hc, p, hp⟩ := hc
    exact eq_empty_iff_forall_notMem.1 h.coupons _
      (hQ ▸ ⟨c, ⟨hc, p, hcol _ hp⟩, rfl⟩ : (ballBox ∘ c.1, c.2) ∈ P.coupons)
  · linarith [(h.point_of_ribbon hQ hd (hcol _ hU)).1, hU.2.2.1]

/-- A graph that the box carries onto a radial row in the collar is collared along the cube. -/
theorem IsRadialRow.isCollared {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) E3}
    {P : SpacePicture κ Coupon} {t : List (TangleEnd κ)} {x : Fin t.length → ℝ}
    (h : IsRadialRow P t x)
    (hQ : ((RibbonPicture.ofGraph T.1).restrict (ballBox ⁻¹' collarShell)).map ballBox = P) :
    RibbonTangle.IsCollared id T (1 / 25) := by
  have hdir := RibbonPicture.direction_proj T.1
  have hrow := h.isStraightRow hdir hQ le_rfl
  have hface : ∀ z ∈ closedBox, z ∉ modelBox → ballBox z ∈ collarShell := fun z hz hz' => by
    refine ⟨not_le.1 fun h2 => hz' ?_, mem_ball_zero_iff.1 (ballBox_mem_ball (hz 0)
      ⟨(by linarith [(abs_le.1 (hz 1)).1]), (by linarith [(abs_le.1 (hz 1)).2])⟩ (hz 2))⟩
    obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
    obtain ⟨u, hu, he⟩ := closedBall_one_subset_ballBox
      (mem_closedBall_zero_iff.2 h2 : ballBox z ∈ _)
    rwa [← (hΦ ▸ Φ.injective_at 1 : Injective ballBox) he]
  refine RibbonTangle.isCollared_iff.2 ⟨by norm_num, ?_, ?_⟩
  · rintro d hd z hz (he : d.framed.proj = z)
    subst he
    refine ⟨?_, ?_, ?_, fun hle => ?_⟩
    all_goals
      by_cases hm : d.framed.proj ∈ modelBox
    · exact hm 0
    · obtain ⟨h1, -, j, hj⟩ := h.point_of_ribbon hQ hd (hface _ hz hm)
      have hg := (neg_le_abs _).trans (abs_le_ballBoxWidth (d.framed.proj 1))
      have hab : |d.framed.proj 0| * ballBoxWidth (d.framed.proj 1) =
          |x j| * -(d.framed.proj 1) := by
        rw [← abs_of_pos (a := ballBoxWidth _) (ballBoxWidth_pos _),
          ← abs_mul, hj, abs_mul, abs_of_pos (by linarith : 0 < -(d.framed.proj 1))]
      nlinarith [h.abs_lt j, abs_nonneg (d.framed.proj 0), le_ballBoxWidth (d.framed.proj 1)]
    · exact hm 2
    · rw [(h.point_of_ribbon hQ hd (hface _ hz hm)).2.1]
      norm_num
    · exact (_root_.abs_lt.1 (hm 1)).2
    · linarith [(h.point_of_ribbon hQ hd (hface _ hz hm)).1]
    all_goals
      obtain ⟨j, -, h2, hleft, hend, -⟩ := hrow.straight d hd
        ⟨hz 0, hz 2, by linarith [(abs_le.1 (hz 1)).1], hle.trans (by norm_num)⟩
      refine ⟨h2, (d.direction.2 : E3), (d.framed.2 : E3), by rw [mfderiv_id]; rfl,
        by rw [mfderiv_id]; rfl, fun hz1 => ?_,
        hleft.1, hleft.2⟩
      have h1 := hend.2
      have hz1' : coord 1 d.direction = 0 := hz1
      rw [hz1'] at h1
      simp at h1
  · rintro c hc p z hz (he : c.1 p = z)
    subst he
    have hout : ballBox (c.1 p) ∉ collarShell := fun hm =>
      eq_empty_iff_forall_notMem.1 h.coupons _
        (hQ ▸ ⟨c, ⟨hc, p, hm⟩, rfl⟩ : (ballBox ∘ c.1, c.2) ∈ P.coupons)
    have hm : c.1 p ∈ modelBox := by_contra fun hm => hout (hface _ hz hm)
    refine ⟨hm, not_le.1 fun hle => hout ⟨?_, mem_ball_zero_iff.1 (ballBox_mem_ball (hz 0)
      ⟨(by linarith [(abs_le.1 (hz 1)).1]), (by linarith [(abs_le.1 (hz 1)).2])⟩ (hz 2))⟩⟩
    have := norm_ballBox_sq (c.1 p)
    nlinarith [norm_nonneg (ballBox (c.1 p)), sq_nonneg (c.1 p 0 * ballBoxWidth (c.1 p 1)),
      sq_nonneg (c.1 p 2), mul_nonneg (show 0 ≤ -(24 / 25) - c.1 p 1 by linarith)
        (show 0 ≤ 24 / 25 - c.1 p 1 by linarith)]

end Skein

end Canon

end
