import Canon.Other.Proofs.Lemmas.Analysis.IncreasingFixedOutside
import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Manifold.PlanarDiffeomorphism
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.RadialCoupon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SphereGraphValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.TurnChart

/-!
# The second coupon shifted off the pole

A motion of the sphere, at rest about the first ball, shifts the coupon in the middle of the second
ball along the rays of its legs off the pole, to the place that is, seen in the coordinates of the
box of the first ball, an upright rectangle below the middle one. Vertical lines of one box go to
vertical lines of the other.

## Main results

* `Canon.exists_couponShift`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An increasing change of the line, at rest off `[-3/5, 8/5]`, that is `v` on `[-2/5, 2/5]`. -/
private lemma exists_change {v : ℝ → ℝ} (hv : ContDiffOn ℝ ∞ v (Iio 1))
    (hpos : ∀ t ∈ Icc (-(2 / 5) : ℝ) (2 / 5), 0 < deriv v t) (hlo : -(3 / 5) < v (-(2 / 5)))
    (hhi : v (2 / 5) < 8 / 5) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ (∀ t, 0 < deriv A t) ∧
      (∀ t ∉ Ioo (-(3 / 5) : ℝ) (8 / 5), A t = t) ∧
      ∀ t ∈ Icc (-(2 / 5) : ℝ) (2 / 5), A t = v t := by
  obtain ⟨H, hH, hH', -, hHv⟩ := exists_extension_deriv_pos isOpen_Iio (by norm_num)
    (fun t (ht : t ∈ Icc (-(2 / 5) : ℝ) (2 / 5)) => show t < 1 by linarith [ht.2]) hv hpos
  have hid : ∀ x : ℝ, 0 < deriv id x := fun x => by simp
  obtain ⟨G, hG, hG', hGl, hGr⟩ := exists_increasing_join
    (show (-(3 / 5) : ℝ) < -(2 / 5) by norm_num)
    contDiff_id hH hid hH' (by rw [hHv ⟨le_rfl, by norm_num⟩]; exact hlo)
  obtain ⟨A, hA, hA', hAl, hAr⟩ := exists_increasing_join (show (2 / 5 : ℝ) < 8 / 5 by norm_num)
    hG contDiff_id hG' hid
    (by rw [hGr _ (by norm_num), hHv ⟨by norm_num, le_rfl⟩]; exact hhi)
  refine ⟨A, hA, hA', fun t ht => ?_, fun t ht => ?_⟩
  · rcases not_and_or.1 ht with h | h <;> rw [not_lt] at h
    · rw [hAl t (h.trans (by norm_num)), hGl t h, id]
    · exact hAr t h
  · rw [hAl t ht.2, hGr t ht.1, hHv ht]

/-- The weight across: one up to `1/10`, zero from `1/4`. -/
private def shiftWeight (t : ℝ) : ℝ := Real.smoothTransition (20 * (1 / 16 - t ^ 2))

private lemma shiftWeight_eq_one {t : ℝ} (h : |t| ≤ 1 / 10) : shiftWeight t = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [abs_le.1 h, sq_abs t, abs_nonneg t])

private lemma shiftWeight_eq_zero {t : ℝ} (h : 1 / 4 ≤ |t|) : shiftWeight t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t])

/-- Twice the share of the half in the division by `1 + x²`. -/
private def halfShare (x : ℝ) : ℝ := 2 * x ^ 2 / (1 + x ^ 2)

variable {A B : ℝ → ℝ}

/-- The height after the shift. -/
private def shiftHeight (A B : ℝ → ℝ) (v : E3) : ℝ :=
  v 1 + shiftWeight (v 0) * shiftWeight (v 2) *
    ((1 - halfShare (v 0)) * A (v 1) + halfShare (v 0) * B (v 1) - v 1)

/-- The shift in the coordinates of the box. -/
private def boxShift (A B : ℝ → ℝ) (v : E3) : E3 := !₂[v 0, shiftHeight A B v, v 2]

private lemma contDiff_shiftHeight (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (shiftHeight A B) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E3 => v i := fun i => contDiff_piLp_apply (p := 2)
  have hw : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E3 => shiftWeight (v i) := fun i =>
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub ((hc i).pow 2)))
  have hs : ContDiff ℝ ∞ fun v : E3 => halfShare (v 0) :=
    (contDiff_const.mul ((hc 0).pow 2)).div (contDiff_const.add ((hc 0).pow 2))
      fun v => (by positivity : (1 : ℝ) + v 0 ^ 2 ≠ 0)
  exact (hc 1).add (((hw 0).mul (hw 2)).mul ((((contDiff_const.sub hs).mul (hA.comp (hc 1))).add
    (hs.mul (hB.comp (hc 1)))).sub (hc 1)))

private lemma hasDerivAt_shiftHeight (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (x z y : ℝ) :
    HasDerivAt (fun y => shiftHeight A B !₂[x, y, z])
      (1 + shiftWeight x * shiftWeight z *
        ((1 - halfShare x) * deriv A y + halfShare x * deriv B y - 1)) y := by
  have h : ∀ {F : ℝ → ℝ}, ContDiff ℝ ∞ F → HasDerivAt F (deriv F y) y := fun hF =>
    (hF.differentiable (by simp) y).hasDerivAt
  refine HasDerivAt.congr_of_eventuallyEq ((hasDerivAt_id y).add
    ((((h hA).const_mul (1 - halfShare x)).add ((h hB).const_mul (halfShare x))).sub
      (hasDerivAt_id y) |>.const_mul (shiftWeight x * shiftWeight z))) (.of_forall fun t => ?_)
  simp [shiftHeight]

private lemma deriv_shiftHeight_pos (hA : ∀ t, 0 < deriv A t) (hB : ∀ t, 0 < deriv B t)
    (x z y : ℝ) : 0 < 1 + shiftWeight x * shiftWeight z *
      ((1 - halfShare x) * deriv A y + halfShare x * deriv B y - 1) := by
  rcases le_or_gt (1 / 4) |x| with hx | hx
  · simp [shiftWeight_eq_zero hx]
  have hs0 : 0 ≤ halfShare x := by rw [halfShare]; positivity
  have hs1 : halfShare x < 1 := by
    rw [halfShare, div_lt_one (by positivity)]
    nlinarith [abs_lt.1 hx]
  have h0 : 0 ≤ shiftWeight x * shiftWeight z :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h1 : shiftWeight x * shiftWeight z ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have hpos : 0 < (1 - halfShare x) * deriv A y + halfShare x * deriv B y :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hA y)) (mul_nonneg hs0 (hB y).le)
  rcases h1.lt_or_eq with h | h
  · nlinarith [mul_nonneg h0 hpos.le]
  · rw [h]; linarith

private lemma vec_eta (v : E3) : (!₂[v 0, v 1, v 2] : E3) = v := by
  ext i
  fin_cases i <;> simp

/-- The shift is a diffeomorphism of space, at rest off a box. -/
private lemma boxShift_spec (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hA' : ∀ t, 0 < deriv A t) (hB' : ∀ t, 0 < deriv B t)
    (hAo : ∀ t ∉ Ioo (-(3 / 5) : ℝ) (8 / 5), A t = t)
    (hBo : ∀ t ∉ Ioo (-(3 / 5) : ℝ) (8 / 5), B t = t) :
    ContDiff ℝ ∞ (boxShift A B) ∧ Bijective (boxShift A B) ∧
      (∀ v, Injective (fderiv ℝ (boxShift A B) v)) ∧
      ∀ v : EuclideanSpace ℝ (Fin 3),
        ¬(|v 0| ≤ 1 / 4 ∧ v 1 ∈ Icc (-(3 / 5) : ℝ) (8 / 5) ∧ |v 2| ≤ 1 / 4) →
          boxShift A B v = v := by
  have hfix : ∀ v : E3, ¬(|v 0| ≤ 1 / 4 ∧ v 1 ∈ Icc (-(3 / 5) : ℝ) (8 / 5) ∧ |v 2| ≤ 1 / 4) →
      boxShift A B v = v := fun v hv => by
    refine Eq.trans (congrArg (fun y : ℝ => (!₂[v 0, y, v 2] : E3)) ?_) (vec_eta v)
    by_cases h0 : |v 0| ≤ 1 / 4
    swap
    · simp [shiftHeight, shiftWeight_eq_zero (not_le.1 h0).le]
    by_cases h2 : |v 2| ≤ 1 / 4
    swap
    · simp [shiftHeight, shiftWeight_eq_zero (not_le.1 h2).le]
    have h1 : v 1 ∉ Ioo (-(3 / 5) : ℝ) (8 / 5) := fun h => hv ⟨h0, Ioo_subset_Icc_self h, h2⟩
    simp only [shiftHeight, hAo _ h1, hBo _ h1]
    ring
  have hsm : ContDiff ℝ ∞ (boxShift A B) := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E3 => v i := fun i => contDiff_piLp_apply (p := 2)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [hc 0, contDiff_shiftHeight hA hB, hc 2]
  have hmono : ∀ x z : ℝ, StrictMono fun y => shiftHeight A B !₂[x, y, z] := fun x z =>
    strictMono_of_hasDerivAt_pos (hasDerivAt_shiftHeight hA hB x z)
      (deriv_shiftHeight_pos hA' hB' x z)
  refine ⟨hsm, ⟨fun v w e => ?_, fun w => ?_⟩, fun v => ?_, hfix⟩
  · have h0 : v 0 = w 0 := by simpa [boxShift] using congrArg (fun q : E3 => q 0) e
    have h2 : v 2 = w 2 := by simpa [boxShift] using congrArg (fun q : E3 => q 2) e
    have h1 := congrArg (fun q : E3 => q 1) e
    simp only [boxShift] at h1
    have ev : (!₂[w 0, v 1, w 2] : E3) = v := by rw [← h0, ← h2]; exact vec_eta v
    have h1' : shiftHeight A B !₂[w 0, v 1, w 2] = shiftHeight A B !₂[w 0, w 1, w 2] := by
      rw [ev, vec_eta]; simpa using h1
    rw [← vec_eta w, ← (hmono (w 0) (w 2)).injective h1', ev]
  · set c := |w 1| + 2
    have hc : ∀ y, 2 ≤ |y| → shiftHeight A B !₂[w 0, y, w 2] = y := fun y hy => by
      have h := congrArg (fun q : E3 => q 1) (hfix !₂[w 0, y, w 2] fun h => by
        obtain ⟨-, ⟨h1, h2⟩, -⟩ := h
        have h1' : |y| ≤ 8 / 5 := abs_le.2 ⟨by simp at h1; linarith, by simp at h2; linarith⟩
        linarith)
      simpa [boxShift] using h
    have habs := abs_nonneg (w 1)
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc (a := -c) (b := c) (by linarith)
      ((continuous_iff_continuousAt.2 fun y =>
        (hasDerivAt_shiftHeight hA hB (w 0) (w 2) y).continuousAt).continuousOn)
      (show w 1 ∈ Icc (shiftHeight A B !₂[w 0, -c, w 2]) (shiftHeight A B !₂[w 0, c, w 2]) by
        rw [hc (-c) (by rw [abs_neg, abs_of_nonneg] <;> linarith),
          hc c (by rw [abs_of_nonneg] <;> linarith)]
        exact ⟨by linarith [neg_abs_le (w 1)], by linarith [le_abs_self (w 1)]⟩)
    refine ⟨!₂[w 0, y, w 2], Eq.trans ?_ (vec_eta w)⟩
    simp [boxShift, hy]
  · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have hd := (hsm.differentiable (by simp) v).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => boxShift A B (v + t • u)) 0 0 :=
      hu ▸ hd.hasLineDerivAt u
    have hco : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => boxShift A B (v + t • u) i) 0 0 := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hline).congr_deriv
        (map_zero _)
    have hlin : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => v i + t * u i) (u i) 0 := fun i => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (v i)
    have h0 : u 0 = 0 := (hlin 0).unique ((hco 0).congr_of_eventuallyEq
      (.of_forall fun t => by simp [boxShift]))
    have h2 : u 2 = 0 := (hlin 2).unique ((hco 2).congr_of_eventuallyEq
      (.of_forall fun t => by simp [boxShift]))
    have h1 := ((hasDerivAt_shiftHeight hA hB (v 0) (v 2) (v 1 + 0 * u 1)).comp 0 (hlin 1)).unique
      ((hco 1).congr_of_eventuallyEq (.of_forall fun t => by
        simp only [boxShift, comp_apply]
        simp
        congr 1
        ext i
        fin_cases i <;> simp [h0, h2]))
    rw [mul_eq_zero, or_iff_right (deriv_shiftHeight_pos hA' hB' _ _ _).ne'] at h1
    ext i
    fin_cases i
    exacts [h0, h1, h2]

/-- The turn carries the radial lines of one box to those of the other. -/
private lemma sphereTurn_ballBox {x y : ℝ} (hy : 3 / 8 ≤ y)
    (hy' : 3 / 8 ≤ 100 / 121 / (y * (1 + x ^ 2))) :
    sphereTurn (ballBox !₂[x, y, 0]) = ballBox !₂[x, -(100 / 121 / (y * (1 + x ^ 2))), 0] := by
  have h1 := ballBox_leg x (σ := 1) (Or.inl rfl) hy
  rw [one_mul] at h1
  rw [h1, ballBox_radial x (by linarith), sphereTurn, map_smul, smul_smul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, neg_neg]
  have hn : ‖(!₂[x, 1, 0] : E3)‖ ^ 2 = 1 + x ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    ring
  have hm : ModifiedStrand.mirror (!₂[x, 1, 0] : E3) = !₂[x, -1, 0] := by
    ext i
    fin_cases i <;> simp [ModifiedStrand.mirror_apply_o]
  have hy0 : y ≠ 0 := by linarith
  rw [hn, hm]
  congr 1
  field_simp
  ring

/-- **The shift of the second coupon.** A motion of the sphere at rest about the first ball, and
heights `η`, so that in the coordinates of the box of the first ball the vertical lines from the
middle of the box of the second ball on are carried onto vertical lines, increasingly, and the
coupon in the middle affinely onto the heights from `-4/5` to `-3/5`. -/
theorem exists_couponShift :
    ∃ (D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree) (η : ℝ × ℝ → ℝ),
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D ∧
      (∀ v, ‖v‖ < 21 / 20 → D (toSphereThree v) = toSphereThree v) ∧
      (∀ x y, |x| ≤ 1 / 20 → y ∈ Icc (-(2 / 5) : ℝ) (2 / 5) → η (x, y) = y / 4 - 7 / 10) ∧
      ∀ x y, |x| ≤ 1 / 20 → y ∈ Ico (-(2 / 5) : ℝ) (19 / 10) →
        DifferentiableAt ℝ η (x, y) ∧ 0 < fderiv ℝ η (x, y) (0, 1) ∧
        η (x, y) ∈ Icc (-(4 / 5) : ℝ) (-(3 / 8)) ∧
        ∀ᶠ q in 𝓝 (x, y), D (toSphereThree (ballBox !₂[q.1, η q, 0])) =
          turnChart (ballBox !₂[q.1, q.2, 0]) := by
  set v : ℝ → ℝ := fun t => 100 / 121 / (7 / 10 - t / 4) with hvdef
  have hvne : ∀ t ∈ Iio (1 : ℝ), 7 / 10 - t / 4 ≠ 0 := fun t ht => by
    linarith [mem_Iio.1 ht]
  have hvs : ContDiffOn ℝ ∞ v (Iio 1) :=
    contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_id.div_const _)) hvne
  have hvd : ∀ t ∈ Icc (-(2 / 5) : ℝ) (2 / 5), 0 < deriv v t ∧
      ∀ c : ℝ, deriv (fun t => c * v t) t = c * deriv v t := fun t ht => by
    have ht1 : t ∈ Iio (1 : ℝ) := mem_Iio.2 (by linarith [ht.2])
    have hd := (hasDerivAt_const t (100 / 121 : ℝ)).div
      (((hasDerivAt_id t).div_const 4).const_sub (7 / 10)) (hvne t ht1)
    refine ⟨?_, fun c => (hd.differentiableAt.hasDerivAt.const_mul c).deriv⟩
    rw [show v = (fun _ => (100 / 121 : ℝ)) / fun x => 7 / 10 - id x / 4 from rfl, hd.deriv]
    exact div_pos (by simp) (sq_pos_of_ne_zero (hvne t ht1))
  obtain ⟨A, hA, hA', hAo, hAv⟩ := exists_change hvs (fun t ht => (hvd t ht).1)
    (by norm_num [hvdef]) (by norm_num [hvdef])
  obtain ⟨B, hB, hB', hBo, hBv⟩ := exists_change (v := fun t => 1 / 2 * v t)
    (contDiffOn_const.mul hvs)
    (fun t ht => by rw [(hvd t ht).2]; exact mul_pos (by norm_num) (hvd t ht).1)
    (by norm_num [hvdef]) (by norm_num [hvdef])
  obtain ⟨hsm, hbij, hinj, hrest⟩ := boxShift_spec hA hB hA' hB' hAo hBo
  -- the shift in the second ball
  obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
  have hΦi : ∀ w, ballBox (Φ.invFun 1 w) = w := fun w => hΦ ▸ Φ.right_inv 1 w
  have hΦl : ∀ w, Φ.invFun 1 (ballBox w) = w := fun w => hΦ ▸ Φ.left_inv 1 w
  have hbd : Differentiable ℝ ballBox := hΦ ▸ (Φ.smooth_at 1).differentiable (by simp)
  have hid' : Differentiable ℝ (Φ.invFun 1) := (Φ.smooth_inv_at 1).differentiable (by simp)
  have hbinj : ∀ w, Injective (fderiv ℝ ballBox w) := fun w => by
    have e := ((hid' _).hasFDerivAt.comp w (hbd w).hasFDerivAt).unique
      ((funext hΦl : Φ.invFun 1 ∘ ballBox = id) ▸ hasFDerivAt_id w)
    exact LeftInverse.injective fun u => DFunLike.congr_fun e u
  have hiinj : ∀ w, Injective (fderiv ℝ (Φ.invFun 1) w) := fun w => by
    have e := ((hbd _).hasFDerivAt.comp w (hid' w).hasFDerivAt).unique
      ((funext hΦi : ballBox ∘ Φ.invFun 1 = id) ▸ hasFDerivAt_id w)
    exact LeftInverse.injective fun u => DFunLike.congr_fun e u
  set g : E3 → E3 := fun w => ballBox (boxShift A B (Φ.invFun 1 w)) with hgdef
  have hgs : ContDiff ℝ ∞ g := (hΦ ▸ Φ.smooth_at 1 : ContDiff ℝ ∞ ballBox).comp
    (hsm.comp (Φ.smooth_inv_at 1))
  set K := ballBox '' {v : E3 | |v 0| ≤ 1 / 4 ∧ v 1 ∈ Icc (-(3 / 5) : ℝ) (8 / 5) ∧ |v 2| ≤ 1 / 4}
  have hgb : Bijective g :=
    ((hΦ ▸ (⟨Φ.injective_at 1, fun w => ⟨_, Φ.right_inv 1 w⟩⟩ : Bijective (Φ.toFun 1)) :
      Bijective ballBox).comp hbij).comp
        ⟨LeftInverse.injective hΦi, fun w => ⟨_, hΦl w⟩⟩
  have hgd : ∀ w, Bijective (mfderiv (𝓡 3) (𝓡 3) g w) := fun w => by
    have e : HasFDerivAt g ((fderiv ℝ ballBox (boxShift A B (Φ.invFun 1 w))).comp
        ((fderiv ℝ (boxShift A B) (Φ.invFun 1 w)).comp (fderiv ℝ (Φ.invFun 1) w))) w :=
      (hbd _).hasFDerivAt.comp w
        ((hsm.differentiable (by simp) _).hasFDerivAt.comp w (hid' w).hasFDerivAt)
    have hi : Injective (fderiv ℝ g w) := by
      rw [e.fderiv]
      exact (hbinj _).comp ((hinj _).comp (hiinj _))
    rw [mfderiv_eq_fderiv]
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ g w).toLinearMap) hi⟩
  have hcont : ∀ i : Fin 3, Continuous fun v : E3 => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hKc : IsCompact K := by
    refine IsCompact.image ?_ hbd.continuous
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le (hcont 0).abs continuous_const).inter
        ((isClosed_Icc.preimage (hcont 1)).inter
        (isClosed_le (hcont 2).abs continuous_const))
    · refine (isBounded_closedBall (x := (0 : E3)) (r := 3)).subset fun v hv => ?_
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
      simp [Fin.sum_univ_three]
      nlinarith [abs_le.1 hv.1, hv.2.1.1, hv.2.1.2, abs_le.1 hv.2.2]
  obtain ⟨Ψ, -, hΨ, -, hΨo⟩ := exists_diffeomorph_extend (P := ℝ) (I := 𝓡 3) (J := 𝓡 3)
    (.of_continuous_injective_isOpenMap isLocalDiffeomorph_turnChart.contMDiff.continuous
      turnChart_injective isLocalDiffeomorph_turnChart.isOpenMap)
    isLocalDiffeomorph_turnChart.contMDiff
    (fun p => ((isLocalDiffeomorph_turnChart p).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (g := fun _ => g) (hgs.contMDiff.comp contMDiff_snd) (fun _ => hgb) (fun _ => hgd) hKc
    fun _ w hw => by
      show ballBox (boxShift A B (Φ.invFun 1 w)) = w
      rw [hrest _ fun h => hw ⟨_, h, hΦi w⟩, hΦi]
  set D := (Ψ 0).symm
  have hD : ∀ p, D (turnChart (g p)) = turnChart p := fun p => by
    rw [← hΨ 0 p]
    exact (Ψ 0).symm_apply_apply _
  have hDo : ∀ y ∉ turnChart '' K, D y = y := fun y hy => by
    conv_lhs => rw [← hΨo 0 y hy]
    exact (Ψ 0).symm_apply_apply _
  have hK4 : ∀ w ∈ K, ‖w‖ ^ 2 < (19 / 5) ^ 2 := by
    rintro _ ⟨v, ⟨h0, h1, h2⟩, rfl⟩
    rw [norm_ballBox_sq]
    have hw : v 0 ^ 2 * ballBoxWidth (v 1) ^ 2 ≤ 1 / 16 * (8 / 5) ^ 2 := by
      refine mul_le_mul (by nlinarith [abs_le.1 h0, sq_abs (v 0)]) ?_ (sq_nonneg _) (by norm_num)
      rw [sq_ballBoxWidth]
      rcases le_or_gt (3 / 8) |v 1| with h | h
      · rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs (v 1)])]
        nlinarith [h1.1, h1.2]
      · nlinarith [sq_abs (v 1), abs_nonneg (v 1),
          Real.smoothTransition.le_one ((9 / 64 - v 1 ^ 2) * (576 / 17))]
    rw [mul_pow]
    nlinarith [h1.1, h1.2, abs_le.1 h2]
  have hDsmall : ∀ v, ‖v‖ < 21 / 20 → D (toSphereThree v) = toSphereThree v := fun v hv => by
    refine hDo _ fun ⟨w, hw, e⟩ => ?_
    rcases eq_or_ne w 0 with rfl | hw0
    · exact toSphereThree_ne_northPole v (e.symm.trans turnChart_zero)
    rw [turnChart_eq hw0] at e
    have h := congrArg norm (toSphereThree_injective e)
    rw [norm_sphereTurn, div_eq_iff (norm_ne_zero_iff.2 hw0)] at h
    nlinarith [hK4 w hw, norm_nonneg w, norm_nonneg v]
  have hDor : IsOrientationPreserving (ManifoldOrientation.sphere 3)
      (ManifoldOrientation.sphere 3) D := by
    have hnhds : ∀ᶠ y in 𝓝 (toSphereThree (0 : E3)), D y = y := by
      have hU : IsOpen (toSphereThree '' ball (0 : E3) (21 / 20)) :=
        (show IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toSphereThree from fun x =>
          CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).isOpenMap _ isOpen_ball
      filter_upwards [hU.mem_nhds ⟨0, by simp, rfl⟩]
      rintro _ ⟨v, hv, rfl⟩
      exact hDsmall v (mem_ball_zero_iff.1 hv)
    have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
    exact fun y => ((preservesOrientationAt_id _).congr (f' := D) hnhds).of_isPreconnected
      (s := univ) isPreconnected_univ
      (fun p _ => (D.contMDiff.of_le (by simp)).contMDiffAt)
      (fun p _ => bijective_differential (D.isLocalDiffeomorph p) (by simp)) (mem_univ _)
      (mem_univ y)
  set h : ℝ × ℝ → ℝ := fun q => shiftHeight A B !₂[q.1, q.2, 0] * (1 + q.1 ^ 2)
  set η : ℝ × ℝ → ℝ := fun q => -(100 / 121 / h q)
  have hh : ContDiff ℝ ∞ h := by
    refine ((contDiff_shiftHeight hA hB).comp (contDiff_euclidean.2 fun i => ?_)).mul
      (contDiff_const.add (contDiff_fst.pow 2))
    fin_cases i
    exacts [contDiff_fst, contDiff_snd, contDiff_const]
  have hsh : ∀ {x : ℝ}, |x| ≤ 1 / 10 → ∀ y, h (x, y) =
      ((1 - halfShare x) * A y + halfShare x * B y) * (1 + x ^ 2) := fun {x} hx y => by
    simp [h, shiftHeight, shiftWeight_eq_one hx,
      shiftWeight_eq_one (show |(0 : ℝ)| ≤ 1 / 10 by norm_num)]
  refine ⟨D, η, hDor, hDsmall, fun x y hx hy => ?_, fun x y hx hy => ?_⟩
  · have hne := hvne y (mem_Iio.2 (by linarith [hy.2]))
    simp only [η]
    rw [hsh (by linarith) y, hAv y hy, hBv y hy]
    simp only [halfShare, hvdef]
    field_simp
    ring
  have hx1 : |x| ≤ 1 / 10 := by linarith
  obtain ⟨hxl, hxr⟩ := abs_le.1 hx
  have hs : halfShare x ∈ Icc (0 : ℝ) (1 / 100) := by
    rw [halfShare]
    exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith⟩
  have hAm := strictMono_of_deriv_pos hA'
  have hBm := strictMono_of_deriv_pos hB'
  have hlo : (100 / 121) / (4 / 5) * 1 ≤ h (x, y) := by
    have e : ((1 - halfShare x) * A (-(2 / 5)) + halfShare x * B (-(2 / 5))) * (1 + x ^ 2) =
        (100 / 121) / (4 / 5) * 1 := by
      rw [hAv _ ⟨le_rfl, by norm_num⟩, hBv _ ⟨le_rfl, by norm_num⟩]
      simp only [halfShare, hvdef]
      field_simp
      ring
    rw [hsh hx1, ← e]
    refine mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (hAm.monotone hy.1)
      (by linarith [hs.2])) (mul_le_mul_of_nonneg_left (hBm.monotone hy.1) hs.1)) (by positivity)
  have hhi : h (x, y) ≤ 2 := by
    have hA2 : A y ≤ 19 / 10 := by
      rw [← hAo (19 / 10) (by norm_num)]
      exact hAm.monotone hy.2.le
    have hB2 : B y ≤ 19 / 10 := by
      rw [← hBo (19 / 10) (by norm_num)]
      exact hBm.monotone hy.2.le
    rw [hsh hx1]
    calc ((1 - halfShare x) * A y + halfShare x * B y) * (1 + x ^ 2)
        ≤ 19 / 10 * (1 + x ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hA2 (show 0 ≤ 1 - halfShare x by linarith [hs.2]),
            mul_le_mul_of_nonneg_left hB2 hs.1]
      _ ≤ 2 := by nlinarith
  have hne : h (x, y) ≠ 0 := by linarith
  have hdh : DifferentiableAt ℝ h (x, y) := hh.differentiable (by simp) _
  have hdη : DifferentiableAt ℝ η (x, y) := by
    have e : η = fun q => -(100 / 121 * (h q)⁻¹) := funext fun q => by rw [← div_eq_mul_inv]
    rw [e]
    exact (((hdh.inv hne).const_mul (100 / 121 : ℝ))).neg
  refine ⟨hdη, ?_, ⟨?_, ?_⟩, ?_⟩
  · have hsec : HasDerivAt (fun t => h (x, t))
        ((1 + shiftWeight x * shiftWeight 0 *
          ((1 - halfShare x) * deriv A y + halfShare x * deriv B y - 1)) * (1 + x ^ 2)) y :=
      (hasDerivAt_shiftHeight hA hB x 0 y).mul_const (1 + x ^ 2)
    have hη' := ((hasDerivAt_const y (100 / 121 : ℝ)).div hsec hne).neg
    have hη := hdη.hasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    rw [hη.unique hη']
    have := deriv_shiftHeight_pos hA' hB' x 0 y
    rw [neg_pos, zero_mul, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 (by positivity)) (sq_pos_of_ne_zero hne)
  · simp only [η, neg_le_neg_iff]
    rw [div_le_iff₀ (by linarith)]
    linarith
  · simp only [η, neg_le_neg_iff]
    rw [le_div_iff₀ (by linarith)]
    linarith
  · have hsmall : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, y), |q.1| < 1 / 10 ∧
        3 / 8 * (11 / 10) < h q ∧ h q < 21 / 10 := by
      refine ((continuous_fst.abs.tendsto (x, y)).eventually_lt_const
        (show |x| < 1 / 10 by linarith)).and ((hdh.continuousAt.eventually_const_lt ?_).and
          (hdh.continuousAt.eventually_lt_const (by linarith)))
      linarith
    filter_upwards [hsmall] with q ⟨hq, hql, hqh⟩
    set Y := shiftHeight A B !₂[q.1, q.2, 0]
    have hq2 : 1 + q.1 ^ 2 ∈ Icc (1 : ℝ) (11 / 10) := ⟨by nlinarith, by nlinarith [abs_lt.1 hq]⟩
    have hqe : h q = Y * (1 + q.1 ^ 2) := rfl
    have hY : 3 / 8 ≤ Y := by nlinarith [hq2.1, hq2.2]
    have hY' : 3 / 8 ≤ 100 / 121 / (Y * (1 + q.1 ^ 2)) := by
      rw [← hqe, le_div_iff₀ (by linarith)]
      linarith
    have hgp : g (ballBox !₂[q.1, q.2, 0]) = ballBox !₂[q.1, Y, 0] := by
      simp [hgdef, hΦl, boxShift, Y]
    have hne0 : ballBox (!₂[q.1, Y, 0] : E3) ≠ 0 := fun e => by
      have := congrArg (fun w : E3 => w 1) e
      simp [ballBox] at this
      linarith
    rw [← hD (ballBox !₂[q.1, q.2, 0]), hgp, turnChart_eq hne0, sphereTurn_ballBox hY hY']

end Canon

end
