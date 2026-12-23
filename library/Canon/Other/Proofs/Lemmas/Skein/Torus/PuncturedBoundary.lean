import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry
import Canon.Other.Proofs.Lemmas.Skein.Torus.TwoCrossings

/-!
# The product of the two diagonals of the punctured torus

The diagram of two diagonals with two crossings, moved by `(0, π)`, puts the puncture into one of
the two null-homotopic loops of its resolutions. That loop is then the peripheral loop, so
`z x₃ = A² x₁² + A⁻² x₂² - A² - A⁻² + ∂` in the skein algebra of the punctured torus, and with
`x₁ x₂ = A x₃ + A⁻¹ z` the peripheral loop is a polynomial in the three standard curves.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.Torus

/-! ### Moving diagrams and windows by a translation -/

lemma angleMap_add_congr {v w : ℝ × ℝ} (h : angleMap 1 v = angleMap 1 w) (x : ℝ × ℝ) :
    angleMap 1 (v + x) = angleMap 1 (w + x) := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 h
  exact angleMap_one_eq_iff.2 ⟨⟨m, by simp [hm, add_right_comm]⟩,
    n, by simp [hn, add_right_comm]⟩

/-- Translated coordinates of a link are coordinates of a link. -/
lemma IsAngleLink.add_const {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ}
    (h : IsAngleLink V Z) (x : ℝ × ℝ) : IsAngleLink (fun i t => V i t + x) Z := by
  refine ⟨fun i => (h.smooth i).add contDiff_const, h.smooth_height, h.height_mem,
    fun i t => angleMap_add_congr (h.periodic i t) x, h.periodic_height,
    fun i j s t hv hz => h.injective i j s t ?_ hz, fun i t => ?_⟩
  · simpa using angleMap_add_congr hv (-x)
  · rw [deriv_add_const]
    exact h.immersion i t

/-- A window moved by a vector of the plane of angles. -/
def Window.shift (w : Window) (x : ℝ × ℝ) : Window := { w with centre := w.centre + x }

lemma Window.shift_angles (w : Window) (x : ℝ × ℝ) (a b : ℝ) :
    (w.shift x).angles a b = w.angles a b + x := by
  simp only [Window.angles, Window.shift]
  abel

lemma Window.mem_boxSet_shift (w : Window) (x : ℝ × ℝ) (v : ℝ × ℝ) (z : ℝ) :
    (v, z) ∈ (w.shift x).boxSet ↔ (v - x, z) ∈ w.boxSet := by
  simp only [Window.boxSet, mem_ofPred_eq, Window.shift_angles]
  refine exists_congr fun p => and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor <;> intro h
  · simpa [sub_eq_add_neg] using angleMap_add_congr h (-x)
  · simpa using angleMap_add_congr h x

lemma mem_coverSet_add {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} (x v : ℝ × ℝ) (z : ℝ) :
    (v, z) ∈ coverSet (fun i t => V i t + x) Z ↔ (v - x, z) ∈ coverSet V Z := by
  simp only [coverSet, mem_ofPred_eq]
  refine exists_congr fun i => exists_congr fun t => and_congr_left fun _ => ?_
  constructor <;> intro h
  · simpa [sub_eq_add_neg] using angleMap_add_congr h (-x)
  · simpa using angleMap_add_congr h x

/-! ### Skein relations in windows of the punctured torus -/

/-- A window as a map of space into the thickened punctured torus. -/
def liftChart (w : Window) (p : EuclideanSpace ℝ (Fin 3)) : punctured × openUnitInterval :=
  (toPunctured (w.planeMap p).1, (w.planeMap p).2)

lemma puncturedInclusion_comp_liftChart {w : Window}
    (hw : ∀ p, angleMap 1 (w.planeMap p).1 ∈ punctured) :
    puncturedInclusion ∘ liftChart w = w.chart :=
  funext fun p => Prod.ext (coe_toPunctured (hw p)) rfl

lemma contMDiff_liftChart {w : Window} (hw : ∀ p, angleMap 1 (w.planeMap p).1 ∈ punctured) :
    ContMDiff (𝓡 3) torusModel ∞ (liftChart w) :=
  (contMDiff_toPunctured (fun p => (w.contMDiff_planeMap p).fst) hw).prodMk
    fun p => (w.contMDiff_planeMap p).snd

lemma isPositiveEmbedding_liftChart {w : Window}
    (hw : ∀ p, angleMap 1 (w.planeMap p).1 ∈ punctured) :
    IsPositiveEmbedding (thickeningOrientation puncturedOrientation) (liftChart w) :=
  .of_comp (puncturedInclusion_comp_liftChart hw ▸ w.isPositiveEmbedding_chart)
    (contMDiff_liftChart hw) contMDiff_puncturedInclusion puncturedInclusion_injective
    isOrientationPreserving_puncturedInclusion

/-- A link of the torus that avoids the puncture agrees with a model in a window that avoids it
when it does so in the torus. -/
lemma agreesWith_puncturedLink {w : Window} (hw : ∀ p, angleMap 1 (w.planeMap p).1 ∈ punctured)
    {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} (h : IsAngleLink V Z)
    (hp : ∀ i t, angleMap 1 (V i t) ∈ punctured) {S : Set (EuclideanSpace ℝ (Fin 3))}
    {K : Set (TangentBundle torusModel (Torus × openUnitInterval))}
    (hK : AgreesWith w.chart K S (angleLink (1 / 8) (by norm_num) h)) :
    AgreesWith (liftChart w) (tangentMap torusModel torusModel puncturedInclusion ⁻¹' K) S
      (puncturedLink (1 / 8) (by norm_num) h hp) := by
  rw [← puncturedInclusion_comp_liftChart hw] at hK
  exact hK.of_map (contMDiff_liftChart hw) contMDiff_puncturedInclusion
    puncturedInclusion_injective isOrientationPreserving_puncturedInclusion.injective_mfderiv
    (image_support_puncturedLink ..).symm

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- Resolutions in the torus that avoid the puncture after a translation give the skein relation
in the punctured torus. -/
theorem Resolves.mk_punctured {w : Window} {n a b : ℕ} {V : Fin n → ℝ → ℝ × ℝ}
    {Z : Fin n → ℝ → ℝ} {VA : Fin a → ℝ → ℝ × ℝ} {ZA : Fin a → ℝ → ℝ}
    {VB : Fin b → ℝ → ℝ × ℝ} {ZB : Fin b → ℝ → ℝ} {P : Set ((ℝ × ℝ) × ℝ)}
    (hr : Resolves w (coverSet V Z) (coverSet VA ZA) (coverSet VB ZB) P)
    (h : IsAngleLink V Z) (hA : IsAngleLink VA ZA) (hB : IsAngleLink VB ZB) {x : ℝ × ℝ}
    (hw : ∀ p, angleMap 1 ((w.shift x).planeMap p).1 ∈ punctured)
    (hp : ∀ i t, angleMap 1 (V i t + x) ∈ punctured)
    (hpA : ∀ i t, angleMap 1 (VA i t + x) ∈ punctured)
    (hpB : ∀ i t, angleMap 1 (VB i t + x) ∈ punctured) :
    SkeinAlgebra.mk puncturedOrientation R A
        (puncturedLink (1 / 8) (by norm_num) (h.add_const x) hp) =
      (A : R) • SkeinAlgebra.mk puncturedOrientation R A
          (puncturedLink (1 / 8) (by norm_num) (hA.add_const x) hpA) +
        (↑A⁻¹ : R) • SkeinAlgebra.mk puncturedOrientation R A
          (puncturedLink (1 / 8) (by norm_num) (hB.add_const x) hpB) := by
  let P' : Set ((ℝ × ℝ) × ℝ) := {q | (q.1 - x, q.2) ∈ P}
  have hin : ∀ p ∈ modelBox, ∀ {m : ℕ} {U : Fin m → ℝ → ℝ × ℝ} {Y : Fin m → ℝ → ℝ},
      (((w.shift x).angles (p 0) (p 1), Window.height (p 2)) ∈ coverSet (fun i t => U i t + x) Y ↔
        (w.angles (p 0) (p 1), Window.height (p 2)) ∈ coverSet U Y) := fun p _ {m U Y} => by
    rw [mem_coverSet_add, Window.shift_angles, add_sub_cancel_right]
  have hout : ∀ v z, (v, z) ∉ (w.shift x).boxSet → (v - x, z) ∉ w.boxSet := fun v z hb hb' =>
    hb ((w.mem_boxSet_shift x v z).2 hb')
  refine SkeinModule.mk_kauffmanTriple ⟨liftChart (w.shift x), _, isPositiveEmbedding_liftChart hw,
    agreesWith_puncturedLink hw _ hp (Window.agreesWith_angleLink (w := w.shift x) (P := P') _
      (fun p hp => (hin p hp).trans (hr.1 p hp).1)
      fun v z hz hb => (mem_coverSet_add x v z).trans (hr.2 _ z hz (hout v z hb)).1),
    agreesWith_puncturedLink hw _ hpA (Window.agreesWith_angleLink (w := w.shift x) (P := P') _
      (fun p hp => (hin p hp).trans (hr.1 p hp).2.1)
      fun v z hz hb => (mem_coverSet_add x v z).trans (hr.2 _ z hz (hout v z hb)).2.1),
    agreesWith_puncturedLink hw _ hpB (Window.agreesWith_angleLink (w := w.shift x) (P := P') _
      (fun p hp => (hin p hp).trans (hr.1 p hp).2.2)
      fun v z hz hb => (mem_coverSet_add x v z).trans (hr.2 _ z hz (hout v z hb)).2.2)⟩

/-! ### The diagrams avoid the puncture -/

/-- The vector that moves the point `(π, 0)` onto the puncture. -/
def punctureShift : ℝ × ℝ := (0, π)

lemma mem_punctured_shift {v : ℝ × ℝ} (h : (v.1 : Real.Angle) = π → (v.2 : Real.Angle) ≠ 0) :
    angleMap 1 (v + punctureShift) ∈ punctured := fun he => by
  rw [show puncture = angleMap 1 ((π, π) : ℝ × ℝ) by simp [puncture, angleMap]] at he
  obtain ⟨h1, h2⟩ := angleMap_eq_iff_angle.1 he
  refine h (by simpa [punctureShift] using h1) ?_
  simpa [punctureShift, Real.Angle.coe_add] using h2

lemma angle_ne_pi_of_abs_lt {a : ℝ} (h : |a| < π) : (a : Real.Angle) ≠ π := fun he => by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [angle_eq_iff_of_lt (by rw [abs_lt]; constructor <;> linarith)] at he
  linarith

lemma angle_ne_zero_of_lt {a : ℝ} (h : |a| < 2 * π) (ha : a ≠ 0) : (a : Real.Angle) ≠ 0 := by
  rw [← Real.Angle.coe_zero, Ne, angle_eq_iff_of_lt (by rwa [sub_zero])]
  exact ha

lemma exists_eq_pi_add {s : ℝ} (h : (s : Real.Angle) = π) :
    ∃ k : ℤ, s = π + (k : ℝ) * (2 * π) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  exact ⟨k, by linarith⟩

lemma exists_eq_two_pi_mul {s : ℝ} (h : (s : Real.Angle) = 0) :
    ∃ k : ℤ, s = (k : ℝ) * (2 * π) := by
  rw [← Real.Angle.coe_zero] at h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  exact ⟨k, by linarith⟩

lemma double_mem (i : Fin 2) (t : ℝ) :
    angleMap 1 (doubleV i t + punctureShift) ∈ punctured := by
  refine mem_punctured_shift fun h1 h2 => Real.Angle.pi_ne_zero ?_
  fin_cases i <;> simp [doubleV] at h1 h2
  · rw [← h1, h2]
  · rw [← h1, h2]
    simp

lemma wideZigzag_two_pi_mul (k : ℤ) :
    (wideZigzag (k * (2 * π)) : Real.Angle) ≠ π := by
  have hd : |cornerDist 0| < π := by
    rw [abs_of_pos (cornerDist_pos 0)]
    linarith [cornerDist_le (show |(0 : ℝ)| < 1 / 8 by norm_num), one_lt_pi]
  have h0 : wideZigzag 0 = cornerDist 0 := wideZigzag_eq_cornerDist (by simp [Real.pi_pos.le])
  obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' k
  · rw [show ((2 * i : ℤ) : ℝ) * (2 * π) = 0 + (i : ℤ) * (4 * π) by push_cast; ring,
      wideZigzag_periodic.int_mul, h0]
    exact angle_ne_pi_of_abs_lt hd
  · rw [show ((2 * i + 1 : ℤ) : ℝ) * (2 * π) = 0 + 2 * π + (i : ℤ) * (4 * π) by push_cast; ring,
      wideZigzag_periodic.int_mul, wideZigzag_add_two_pi, h0]
    exact angle_ne_pi_of_abs_lt (by rwa [abs_neg])

lemma twist_mem (i : Fin 1) (t : ℝ) :
    angleMap 1 (twistV i t + punctureShift) ∈ punctured := by
  refine mem_punctured_shift fun h1 h2 => ?_
  obtain ⟨k, hk⟩ := exists_eq_two_pi_mul h2
  simp only [twistV] at h1 hk
  exact wideZigzag_two_pi_mul k (hk ▸ h1)

lemma twist_swap_mem (i : Fin 1) (t : ℝ) :
    angleMap 1 ((twistV i t).swap + punctureShift) ∈ punctured := by
  refine mem_punctured_shift fun h1 h2 => Real.Angle.pi_ne_zero ?_
  obtain ⟨k, hk⟩ := exists_eq_pi_add h1
  simp only [twistV, Prod.swap_prod_mk] at h2 hk
  rw [← h2, hk]
  have hπ : wideZigzag π = π := by
    rw [wideZigzag_eq_abs (by rw [abs_of_pos Real.pi_pos]; linarith [one_lt_pi])
      (by rw [abs_of_pos Real.pi_pos]; linarith [one_lt_pi]), abs_of_pos Real.pi_pos]
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
  · rw [show π + ((2 * j : ℤ) : ℝ) * (2 * π) = π + (j : ℤ) * (4 * π) by push_cast; ring,
      wideZigzag_periodic.int_mul, hπ]
  · rw [show π + ((2 * j + 1 : ℤ) : ℝ) * (2 * π) = π + 2 * π + (j : ℤ) * (4 * π) by push_cast; ring,
      wideZigzag_periodic.int_mul, wideZigzag_add_two_pi, hπ, Real.Angle.coe_neg,
      Real.Angle.neg_coe_pi]

lemma zigzag_pi_values (k : ℤ) :
    zigzag Real.pi_pos (k * (2 * π)) = cornerDist 0 ∧
      zigzag Real.pi_pos (π + k * (2 * π)) = π - cornerDist 0 := by
  have hp := periodic_zigzag Real.pi_pos
  have h0 : zigzag Real.pi_pos 0 = cornerDist 0 :=
    zigzag_eq_of_mem _ (by simp; positivity)
  refine ⟨?_, ?_⟩
  · rw [show (k : ℝ) * (2 * π) = 0 + (k : ℤ) * (2 * π) by ring, hp.int_mul, h0]
  · have h := zigzag_add_half Real.pi_pos one_lt_pi 0
    rw [zero_add, h0] at h
    rw [hp.int_mul, h]

lemma pair_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin 2) (t : ℝ) :
    angleMap 1 (pairV u i t + punctureShift) ∈ punctured := by
  refine mem_punctured_shift fun h1 h2 => ?_
  have h2' : ((2 * π * t : ℝ) : Real.Angle) = 0 := by fin_cases i <;> simpa [pairV] using h2
  obtain ⟨k, hk⟩ := exists_eq_two_pi_mul h2'
  have hc : |(1 - u) * cornerDist 0| < π := by
    have h3 := cornerDist_le (show |(0 : ℝ)| < 1 / 8 by norm_num)
    have h4 := cornerDist_pos 0
    rw [abs_of_nonneg (mul_nonneg (by linarith [hu.2]) h4.le)]
    nlinarith [hu.1, one_lt_pi]
  fin_cases i <;> simp [pairV, hk, (zigzag_pi_values k).1] at h1
  · exact angle_ne_pi_of_abs_lt hc h1
  · exact angle_ne_pi_of_abs_lt (a := -((1 - u) * cornerDist 0)) (by rwa [abs_neg])
      (by simpa using h1)

/-- The two horizontal zigzags moved towards the parallels through `(0, π)`. -/
def offsetPairV (u : ℝ) : Fin 2 → ℝ → ℝ × ℝ :=
  ![fun t => (2 * π * t, (1 - u) * zigzag Real.pi_pos (2 * π * t) + u * π),
    fun t => (2 * π * t, -((1 - u) * zigzag Real.pi_pos (2 * π * t) + u * π))]

lemma offsetPairV_zero : offsetPairV 0 = fun i t => (pairV 0 i t).swap := by
  funext i t
  fin_cases i <;> simp [offsetPairV, pairV]

lemma contDiff_offsetPairV (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => offsetPairV p.1 i p.2 := by
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - p.1) * zigzag Real.pi_pos (2 * π * p.2) + p.1 * π :=
    ((contDiff_const.sub contDiff_fst).mul ((contDiff_zigzag Real.pi_pos one_lt_pi).comp
      (contDiff_const.mul contDiff_snd))).add (contDiff_fst.mul contDiff_const)
  fin_cases i
  · exact (contDiff_const.mul contDiff_snd).prodMk hD
  · exact (contDiff_const.mul contDiff_snd).prodMk hD.neg

lemma offsetPair_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin 2) (t : ℝ) :
    angleMap 1 (offsetPairV u i t + punctureShift) ∈ punctured := by
  refine mem_punctured_shift fun h1 h2 => ?_
  have h1' : ((2 * π * t : ℝ) : Real.Angle) = π := by fin_cases i <;> simpa [offsetPairV] using h1
  obtain ⟨k, hk⟩ := exists_eq_pi_add h1'
  set v := (1 - u) * (π - cornerDist 0) + u * π with hv
  have h3 := cornerDist_le (show |(0 : ℝ)| < 1 / 8 by norm_num)
  have h4 := cornerDist_pos 0
  have hv0 : 0 < v := by
    rcases eq_or_lt_of_le hu.1 with rfl | h
    · simp only [v]; linarith [one_lt_pi]
    · have : 0 ≤ (1 - u) * (π - cornerDist 0) :=
        mul_nonneg (by linarith [hu.2]) (by linarith [one_lt_pi])
      linarith [mul_pos h Real.pi_pos]
  have hv1 : v ≤ π := by nlinarith [hu.2]
  fin_cases i <;> simp [offsetPairV, hk, (zigzag_pi_values k).2, ← hv] at h2
  · exact angle_ne_zero_of_lt (by rw [abs_of_pos hv0]; linarith) hv0.ne' h2
  · exact angle_ne_zero_of_lt (by rw [abs_of_pos hv0]; linarith) hv0.ne'
      (by rw [hv, Real.Angle.coe_add, add_comm]; rwa [← neg_add, neg_eq_zero] at h2)

lemma isAngleLink_offsetPair {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsAngleLink (offsetPairV u) (pairZ u) := by
  have hp : ∀ t : ℝ, zigzag Real.pi_pos (2 * π * (t + 1)) = zigzag Real.pi_pos (2 * π * t) :=
    fun t => by rw [mul_add, mul_one, periodic_zigzag Real.pi_pos]
  have hv : ∀ i, ContDiff ℝ ∞ (offsetPairV u i) := fun i =>
    (contDiff_offsetPairV i).comp (contDiff_const.prodMk contDiff_id)
  have key : ∀ s t : ℝ, (∃ m : ℤ, 2 * π * s = 2 * π * t + m * (2 * π)) → ∃ k : ℤ, t = s + k :=
    fun s t ⟨m, hm⟩ => exists_eq_add_of_mul Real.two_pi_pos.ne' hm
  have hne : ∀ s t : ℝ, angleMap 1 (offsetPairV u 0 s) = angleMap 1 (offsetPairV u 1 t) →
      pairZ u 0 s ≠ pairZ u 1 t := fun s t hst he => by
    simp only [pairZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at he
    obtain rfl : u = 0 := by linarith
    rw [offsetPairV_zero] at hst
    exact absurd (((isAngleLink_pair (u := 0) (by norm_num)).swap).injective 0 1 s t hst
      (by simp [pairZ])).1 (by decide)
  refine ⟨hv, fun i => (contDiff_pairZ i).comp (contDiff_const.prodMk contDiff_id),
    (isAngleLink_pair hu).height_mem, Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩,
    (isAngleLink_pair hu).periodic_height, ?_,
    Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩⟩
  · exact angleMap_one_eq_iff.2
      ⟨⟨1, by simp [offsetPairV]; ring⟩, 0, by simp [offsetPairV, hp]⟩
  · exact angleMap_one_eq_iff.2
      ⟨⟨1, by simp [offsetPairV]; ring⟩, 0, by simp [offsetPairV, hp]⟩
  · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact fun s t hst _ => ⟨rfl, key s t (angleMap_one_eq_iff.1 hst).1⟩
    · exact fun s t hst hz => absurd hz (hne s t hst)
    · exact fun s t hst hz => absurd hz.symm (hne t s hst.symm)
    · exact fun s t hst _ => ⟨rfl, key s t (angleMap_one_eq_iff.1 hst).1⟩
  all_goals
    intro h0
    have hd : HasDerivAt (offsetPairV u _) 0 t :=
      h0 ▸ ((hv _).differentiable (by simp) t).hasDerivAt
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    refine Real.two_pi_pos.ne' (HasDerivAt.unique ?_ h1)
    simpa [offsetPairV, Function.comp_def] using (hasDerivAt_id t).const_mul (2 * π)

lemma loopCoord_pair_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    loopCoord u τ ≠ 0 ∨ loopCoord u (τ - π) ≠ 0 := by
  obtain ⟨r, hr, i, h⟩ := exists_quarter (antiperiodic_loopCoord u) τ
  obtain ⟨c1, c2⟩ := loopCoord_cone hu hr
  have hr0 : loopCoord u r ≠ 0 := fun h0 => by linarith
  rcases h with ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨-, a, b⟩ | ⟨-, a, b⟩
  · exact .inl (by rw [a]; exact hr0)
  · exact .inr (by rw [b]; exact hr0)
  · exact .inl (by rw [a, neg_ne_zero]; exact hr0)
  · exact .inr (by rw [b, neg_ne_zero]; exact hr0)

lemma loop_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin 1) (t : ℝ) :
    angleMap 1 (loopV u i t + punctureShift) ∈ punctured := by
  refine mem_punctured_shift fun h1 h2 => ?_
  simp only [loopV] at h1 h2
  rw [Real.Angle.coe_add, add_eq_left] at h1
  have hb : ∀ x, |loopCoord u x| < 2 * π := fun x =>
    (loopCoord_lt_pi hu x).trans (by linarith [Real.pi_pos])
  rcases loopCoord_pair_ne_zero hu (4 * π * t) with h | h
  · exact angle_ne_zero_of_lt (hb _) h h1
  · exact angle_ne_zero_of_lt (hb _) h h2

lemma loop_swap_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin 1) (t : ℝ) :
    angleMap 1 ((loopV u i t).swap + punctureShift) ∈ punctured :=
  mem_punctured_shift fun h1 _ => angle_ne_pi_of_abs_lt (loopCoord_lt_pi hu _) h1

lemma tiltedWindow_mem (c : ℝ) (hc : c = 0 ∨ c = π) (p : EuclideanSpace ℝ (Fin 3)) :
    angleMap 1 (((tiltedWindow c).shift punctureShift).planeMap p).1 ∈ punctured := by
  show angleMap 1 (((tiltedWindow c).shift punctureShift).angles _ _) ∈ punctured
  rw [Window.shift_angles, tiltedWindow_angles]
  obtain ⟨a1, a2⟩ := abs_lt.1 (squash_abs_lt (p 0))
  obtain ⟨b1, b2⟩ := abs_lt.1 (squash_abs_lt (p 1))
  have hπ := Real.pi_gt_three
  refine mem_punctured_shift fun h1 h2 => ?_
  rcases hc with rfl | rfl
  · simp only [zero_add] at h1
    exact angle_ne_pi_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩) h1
  · exact angle_ne_zero_of_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (by intro h; linarith) h2

/-! ### The classes -/

lemma mk_double_punctured :
    puncturedClass A x₃ * puncturedClass A otherResolution =
      SkeinAlgebra.mk puncturedOrientation R A (puncturedLink (1 / 8) (by norm_num)
        ((isAngleLink_double (u := 1) (by norm_num)).add_const punctureShift) double_mem) := by
  rw [SkeinAlgebra.mk_mul_mk]
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (isIsotopic_of_family
    (fun u => (1 - u) / 2 + u / 8) (fun i p => doubleV i p.2 + punctureShift)
    (fun i p => doubleZ p.1 i p.2) (by fun_prop) ?_ ?_ (fun u hu => by nlinarith [hu.1, hu.2])
    (fun u hu => (isAngleLink_double hu).add_const _) (fun u _ i t => double_mem i t) ?_ ?_)
  · exact fun i => (((isAngleLink_double (u := 0) (by norm_num)).smooth i).comp contDiff_snd).add
      contDiff_const
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul (contDiff_const.add
          (((contDiff_periodicBump Real.pi_pos (by linarith [one_lt_pi])).comp
            (contDiff_const.mul contDiff_snd)).div_const 8)))
    · exact ((contDiff_const.sub contDiff_fst).div_const 4).add (contDiff_fst.div_const 2)
  · refine (image_support_stack (image_support_flatLift _ diagonal_ne_puncture)
      (image_support_flatLift _ (diagonalCurve_ne_puncture (by simp)))).trans ?_
    rw [show ((1, Circle.exp π) : Torus) = angleMap 1 ((0, π) : ℝ × ℝ) by simp [angleMap],
      flatLift_curve_angleMap, flatLift_curve_angleMap, support_stack_angleLink, support_angleLink,
      ← (Equiv.neg ℝ).surjective.range_comp (fun t => framedPoint ((1 : ℝ) / 2)
        (((0, π) : ℝ × ℝ) + t • ((2 * π * ((1 : ℤ) : ℝ), 2 * π * ((-1 : ℤ) : ℝ)) : ℝ × ℝ))
        (1 / 2 / 2))]
    ext x
    simp only [mem_union, mem_range, mem_iUnion, Fin.exists_fin_two, doubleV, doubleZ,
      punctureShift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Function.comp_apply, Equiv.neg_apply]
    norm_num [mul_comm, add_comm]
  · rw [image_support_puncturedLink, support_angleLink, support_angleLink]
    norm_num

/-- The vertical zigzags are pushed onto two meridians. -/
lemma mk_pair_punctured :
    SkeinAlgebra.mk puncturedOrientation R A (puncturedLink (1 / 8) (by norm_num)
        ((isAngleLink_pair (u := 0) (by norm_num)).add_const punctureShift)
        (pair_mem (by norm_num))) = puncturedClass A x₂ ^ 2 := by
  rw [sq, SkeinAlgebra.mk_mul_mk]
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (isIsotopic_of_family
    (fun u => (1 - u) / 8 + u / 2) (fun i p => pairV p.1 i p.2 + punctureShift)
    (fun i p => pairZ p.1 i p.2) (by fun_prop) (fun i => (contDiff_pairV i).add contDiff_const)
    contDiff_pairZ (fun u hu => by nlinarith [hu.1, hu.2])
    (fun u hu => (isAngleLink_pair hu).add_const _) (fun u hu => pair_mem hu) ?_ ?_)
  · rw [image_support_puncturedLink, support_angleLink, support_angleLink]
    norm_num
  · refine (image_support_stack (image_support_flatLift _ meridian_ne_puncture)
      (image_support_flatLift _ meridian_ne_puncture)).trans ?_
    rw [flatLift_curve, support_stack_angleLink, support_angleLink,
      ← (Equiv.addRight (1 / 2 : ℝ)).surjective.range_comp,
      ← (Equiv.addRight (1 / 2 : ℝ)).surjective.range_comp (fun t => framedPoint ((1 : ℝ) / 2)
        ((0 : ℝ × ℝ) + t • ((2 * π * ((0 : ℤ) : ℝ), 2 * π * ((1 : ℤ) : ℝ)) : ℝ × ℝ)) (1 / 2 / 2))]
    have hh : ∀ y : ℝ, (y + 1 / 2) * (π * 2) = y * (π * 2) + π := fun y => by ring
    ext x
    simp only [mem_union, mem_range, mem_iUnion, Fin.exists_fin_two, pairV, pairZ, punctureShift,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Function.comp_apply,
      Equiv.coe_addRight]
    norm_num [mul_comm, hh]

/-- The horizontal zigzags are pushed onto two longitudes. -/
lemma mk_offsetPair_punctured :
    SkeinAlgebra.mk puncturedOrientation R A (puncturedLink (1 / 8) (by norm_num)
        ((isAngleLink_offsetPair (u := 0) (by norm_num)).add_const punctureShift)
        (offsetPair_mem (by norm_num))) = puncturedClass A x₁ ^ 2 := by
  rw [sq, SkeinAlgebra.mk_mul_mk]
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (isIsotopic_of_family
    (fun u => (1 - u) / 8 + u / 2) (fun i p => offsetPairV p.1 i p.2 + punctureShift)
    (fun i p => pairZ p.1 i p.2) (by fun_prop)
    (fun i => (contDiff_offsetPairV i).add contDiff_const) contDiff_pairZ
    (fun u hu => by nlinarith [hu.1, hu.2])
    (fun u hu => (isAngleLink_offsetPair hu).add_const _) (fun u hu => offsetPair_mem hu) ?_ ?_)
  · rw [image_support_puncturedLink, support_angleLink, support_angleLink]
    norm_num
  · refine (image_support_stack (image_support_flatLift _ longitude_ne_puncture)
      (image_support_flatLift _ longitude_ne_puncture)).trans ?_
    rw [flatLift_curve, support_stack_angleLink, support_angleLink]
    have h0 : ∀ (c z X : ℝ), framedPoint c (X, π + π) z = framedPoint c (X, 0) z := fun c z X =>
      framedPoint_congr (angleMap_one_eq_iff.2 ⟨⟨0, by simp⟩, 1, by simp; ring⟩)
    ext x
    simp only [mem_union, mem_range, mem_iUnion, Fin.exists_fin_two, offsetPairV, pairZ,
      punctureShift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [mul_comm, h0]

/-- The loop around the shifted centre grown to the peripheral loop. -/
def growingLoop (u t : ℝ) : ℝ × ℝ :=
  (π - Real.cos (2 * π * t) * (1 / 8 + u * (7 / 8)),
    π - Real.sin (2 * π * t) * (1 / 8 + u * (7 / 8)))

lemma growingLoop_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsAngleLink (n := 1) (fun _ => growingLoop u) loopZ ∧
      ∀ (_ : Fin 1) t, angleMap 1 (growingLoop u t) ∈ punctured := by
  set ρ := 1 / 8 + u * (7 / 8) with hρ
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith [hu.1]
  have hρ1 : ρ ≤ 1 := by simp only [ρ]; linarith [hu.2]
  have hπ := Real.pi_gt_three
  have hb : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 →
      ((π - a * ρ : ℝ) : Real.Angle) = ((π - b * ρ : ℝ) : Real.Angle) → a = b :=
    fun {a b} ha hb h => by
    obtain ⟨a1, a2⟩ := abs_le.1 ha
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    rw [angle_eq_iff_of_lt (by rw [abs_lt]; constructor <;> nlinarith)] at h
    exact mul_right_cancel₀ hρ0.ne' (by linarith)
  refine ⟨⟨fun _ => ?_, fun _ => contDiff_const, fun _ _ => by simp [loopZ]; norm_num,
    fun _ t => ?_, fun _ _ => rfl, fun i j s t hst _ => ⟨Subsingleton.elim i j, ?_⟩,
    fun _ t h0 => ?_⟩, fun _ t => ?_⟩
  · exact (contDiff_const.sub ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const)).prodMk (contDiff_const.sub
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))
  · simp only [growingLoop, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · obtain ⟨h1, h2⟩ := angleMap_eq_iff_angle.1 hst
    have hc := hb (abs_cos_le_one _) (abs_cos_le_one _) h1
    have hs := hb (abs_sin_le_one _) (abs_sin_le_one _) h2
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact exists_eq_add_of_mul Real.two_pi_pos.ne' (m := m) (by linarith)
  · have h1 := (((hasDerivAt_id t).const_mul (2 * π)).cos.mul_const ρ).const_sub π
    have h2 := (((hasDerivAt_id t).const_mul (2 * π)).sin.mul_const ρ).const_sub π
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 ((h1.prodMk h2).deriv.symm.trans h0)
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    simp [hρ0.ne', Real.pi_ne_zero] at e1 e2
    simp [e1, e2] at this
  · refine angleMap_mem_punctured fun m n hm hn => ?_
    have hc := hb (abs_cos_le_one (2 * π * t)) (b := 0) (by simp) (by
      rw [zero_mul, sub_zero]
      exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, by
        simp only [growingLoop] at hm; simp only [ρ]; linarith⟩)
    have hs := hb (abs_sin_le_one (2 * π * t)) (b := 0) (by simp) (by
      rw [zero_mul, sub_zero]
      exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨n, by
        simp only [growingLoop] at hn; simp only [ρ]; linarith⟩)
    simpa [hc, hs] using Real.sin_sq_add_cos_sq (2 * π * t)

/-- The loop around `(π, 0)` becomes the peripheral loop. -/
lemma mk_loop_punctured :
    SkeinAlgebra.mk puncturedOrientation R A (puncturedLink (1 / 8) (by norm_num)
        ((isAngleLink_loop (u := 0) (by norm_num)).add_const punctureShift)
        (loop_mem (by norm_num))) = puncturedClass A boundaryLoop := by
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (.trans _ (puncturedLink (1 / 8) (by norm_num)
    ((isAngleLink_loop (u := 1) (by norm_num)).add_const punctureShift) (loop_mem (by norm_num)))
    _ ?_ ?_)
  · refine isIsotopic_of_family (fun _ => 1 / 8) (fun i p => loopV p.1 i p.2 + punctureShift)
      (fun _ _ => 1 / 2) contDiff_const (fun i => (contDiff_loopV i).add contDiff_const)
      (fun _ => contDiff_const) (fun u _ => by norm_num)
      (fun u hu => (isAngleLink_loop hu).add_const _) (fun u hu => loop_mem hu) ?_ ?_
    all_goals exact image_support_puncturedLink ..
  · refine isIsotopic_of_family (fun u => (1 - u) / 8 + u) (fun _ p => growingLoop p.1 p.2)
      (fun _ _ => 1 / 2) (by fun_prop) (fun _ => ?_) (fun _ => contDiff_const)
      (fun u hu => by nlinarith [hu.1, hu.2]) (fun u hu => (growingLoop_mem hu).1)
      (fun u hu => (growingLoop_mem hu).2) ?_ ?_
    · have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 / 8 + p.1 * (7 / 8) :=
        contDiff_const.add (contDiff_fst.mul contDiff_const)
      exact (contDiff_const.sub ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).mul
        hr)).prodMk (contDiff_const.sub
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).mul hr))
    · rw [image_support_puncturedLink]
      simp only [angleLink, FramedLink.support, iUnion_fin_one]
      simp [loopV_one, growingLoop, punctureShift, loopZ, sub_eq_add_neg, add_comm,
        div_eq_mul_inv]
    · rw [boundaryLoop, image_support_flatLift]
      show (⋃ _ : Fin 1, range (SimpleClosedCurve.flatBand _)) =
        ⋃ _ : Fin 1, range fun t => framedPoint ((1 - 1) / 8 + 1) (growingLoop 1 t) (1 / 2)
      rw [iUnion_const, iUnion_const, ← (Equiv.addRight (1 / 2 : ℝ)).surjective.range_comp]
      refine congrArg range (funext fun t => ?_)
      refine Bundle.TotalSpace.ext (Prod.ext ?_ (Subtype.ext ?_)) (heq_of_eq ?_)
      · show loopAroundPuncture (t + 1 / 2) = angleMap 1 (growingLoop 1 t)
        have e : 2 * π * (t + 1 / 2) = 2 * π * t + π := by ring
        rw [loopAroundPuncture, growingLoop, e, Real.cos_add_pi, Real.sin_add_pi]
        norm_num [angleMap, sub_eq_add_neg]
      · exact (coe_toHeight (by norm_num)).symm
      · simp [SimpleClosedCurve.flatBand, framedPoint, equivTangentBundleProd]
        rfl

/-- The loop around `(0, π)` is a trivial circle in the punctured torus. -/
lemma mk_loop_swap_punctured :
    SkeinAlgebra.mk puncturedOrientation R A (puncturedLink (1 / 8) (by norm_num)
        ((isAngleLink_loop (u := 0) (by norm_num)).swap.add_const punctureShift)
        (loop_swap_mem (by norm_num))) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) •
        (1 : SkeinAlgebra puncturedOrientation R A) := by
  have hv : ∀ v, (∃ t, angleMap 1 v = angleMap 1 ((loopV 1 0 t).swap + punctureShift)) ↔
      ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 / 64 ∧ angleMap 1 v = angleMap 1 (0 + a, 2 * π + b) :=
    fun v => by
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨-Real.sin (2 * π * t) / 8, -Real.cos (2 * π * t) / 8, ?_, ht.trans ?_⟩
      · have := Real.sin_sq_add_cos_sq (2 * π * t)
        linarith
      · simp [loopV_one, punctureShift]; congr 1; ext <;> simp; ring
    · rintro ⟨a, b, hab, he⟩
      obtain ⟨θ, rfl, rfl⟩ := exists_circle_param (a := b) (b := a) (by linarith)
      refine ⟨θ / (2 * π), he.trans ?_⟩
      rw [loopV_one, mul_div_cancel₀ _ Real.two_pi_pos.ne']
      simp [punctureShift]; congr 1; ext <;> simp; ring
  obtain ⟨hin, hall⟩ := axisWindow_circle (0, 2 * π)
    (V := fun i t => (loopV 1 i t).swap + punctureShift) hv
  have hw : ∀ p, angleMap 1 ((axisWindow (0, 2 * π)).planeMap p).1 ∈ punctured := fun p => by
    refine angleMap_mem_punctured fun m n hm _ => angle_ne_pi_of_abs_lt
      (a := squash (p 0) * modelScale) ?_ ?_
    · rw [abs_mul, show |modelScale| = 1 / 4 by norm_num [modelScale]]
      linarith [squash_abs_lt (p 0), Real.pi_gt_three]
    · refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, ?_⟩
      simp [Window.planeMap, axisWindow_angles] at hm
      linarith
  have h1 := (isAngleLink_loop (u := 1) (by norm_num)).swap.add_const punctureShift
  refine (SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (isIsotopic_of_family
    (L' := puncturedLink (1 / 8) (by norm_num) h1 (loop_swap_mem (by norm_num)))
    (fun _ => 1 / 8)
    (fun i p => (loopV p.1 i p.2).swap + punctureShift) (fun _ _ => 1 / 2) contDiff_const
    (fun i => ((contDiff_snd.comp (contDiff_loopV i)).prodMk
      (contDiff_fst.comp (contDiff_loopV i))).add contDiff_const)
    (fun _ => contDiff_const) (fun u _ => by norm_num)
    (fun u hu => (isAngleLink_loop hu).swap.add_const _) (fun u hu => loop_swap_mem hu)
    (image_support_puncturedLink ..) (image_support_puncturedLink ..))).trans
    (SkeinModule.mk_trivialCircleExtension ⟨liftChart (axisWindow (0, 2 * π)),
      isPositiveEmbedding_liftChart hw, ?_⟩)
  have hK := agreesWith_puncturedLink hw h1 (loop_swap_mem (by norm_num))
    (Window.agreesWith_angleLink h1 (P := ∅) hin fun v z _ hb =>
      iff_of_false (fun ⟨i, t, hv', hz'⟩ => hb (by
        obtain ⟨p, hp, hp', hpz⟩ := hall i t
        exact ⟨p, hp, hv'.trans hp', hz'.trans hpz⟩)) (notMem_empty _))
  simpa [FramedLink.support, FramedLink.emptyLink] using hK

/-- The curve of slope `(1, 1)` above that of slope `(1, -1)`. -/
theorem x₃_mul_otherResolution :
    puncturedClass A x₃ * puncturedClass A otherResolution =
      ((A : R) ^ 2) • puncturedClass A x₂ ^ 2 + ((↑A⁻¹ : R) ^ 2) • puncturedClass A x₁ ^ 2 -
        ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • 1 + puncturedClass A boundaryLoop := by
  have h1 := resolves_double
  rw [← coverSet_swap] at h1
  have h3 := resolves_twist.mirror
  rw [← coverSet_swap, ← coverSet_swap, ← coverSet_swap, ← offsetPairV_zero] at h3
  have hT := isAngleLink_twist
  have e1 := h1.mk_punctured A (isAngleLink_double (u := 1) (by norm_num)) hT hT.swap
    (tiltedWindow_mem 0 (.inl rfl)) double_mem twist_mem twist_swap_mem
  have e2 := resolves_twist.mk_punctured A hT (isAngleLink_pair (u := 0) (by norm_num))
    (isAngleLink_loop (u := 0) (by norm_num)) (tiltedWindow_mem π (.inr rfl)) twist_mem
    (pair_mem (by norm_num)) (loop_mem (by norm_num))
  have e3 := h3.mk_punctured A hT.swap (isAngleLink_loop (u := 0) (by norm_num)).swap
    (isAngleLink_offsetPair (u := 0) (by norm_num)) (tiltedWindow_mem π (.inr rfl)) twist_swap_mem
    (loop_swap_mem (by norm_num)) (offsetPair_mem (by norm_num))
  rw [mk_double_punctured, e1, e2, e3, mk_pair_punctured, mk_loop_punctured,
    mk_loop_swap_punctured, mk_offsetPair_punctured]
  have hA : (A : R) * (↑A⁻¹ : R) = 1 := A.mul_inv
  match_scalars
  · ring
  · linear_combination hA
  · linear_combination (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) * hA
  · ring

lemma quarterTurnSymmetry_boundaryLoop :
    quarterTurnSymmetry A (puncturedClass A boundaryLoop) = puncturedClass A boundaryLoop :=
  puncturedSymmetry_mk _ _ A _ _ (Equiv.addRight (1 / 4)) fun t => by
    have hb : ∀ s, (boundaryLoop s : Torus) =
        angleMap 1 (π + Real.cos (2 * π * s), π + Real.sin (2 * π * s)) := fun s => by
      show loopAroundPuncture s = _
      simp [loopAroundPuncture, angleMap]
    have e : 2 * π * (t + 1 / 4) = 2 * π * t + π / 2 := by ring
    rw [hb, affineMap_angleMap, hb, Equiv.coe_addRight]
    dsimp only
    rw [e, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact angleMap_one_eq_iff.2 ⟨⟨-1, by simp; ring⟩, 0, by simp⟩

/-- The resolution relation of Bullock and Przytycki for the peripheral loop. -/
theorem otherResolution_mul_x₃ :
    puncturedClass A otherResolution * puncturedClass A x₃ =
      ((A : R) ^ 2) • puncturedClass A x₁ ^ 2 + ((↑A⁻¹ : R) ^ 2) • puncturedClass A x₂ ^ 2 -
        ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • 1 + puncturedClass A boundaryLoop := by
  have h := congrArg (quarterTurnSymmetry A) (x₃_mul_otherResolution (R := R) A)
  simpa only [map_mul, map_add, map_sub, map_smul, map_pow, map_one, quarterTurnSymmetry_x₁,
    quarterTurnSymmetry_x₂, quarterTurnSymmetry_x₃, quarterTurnSymmetry_otherResolution,
    quarterTurnSymmetry_boundaryLoop] using h

/-- The long relation element is minus the sum of the peripheral loop and `A² + A⁻²`. -/
theorem longRelation :
    ((A : R) ^ 2) • puncturedClass A x₁ ^ 2 + ((↑A⁻¹ : R) ^ 2) • puncturedClass A x₂ ^ 2 +
        ((A : R) ^ 2) • puncturedClass A x₃ ^ 2 -
        (A : R) • (puncturedClass A x₁ * puncturedClass A x₂ * puncturedClass A x₃) -
        (2 * ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • 1 =
      -(puncturedClass A boundaryLoop + ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • 1) := by
  rw [x₁_mul_x₂, ← otherResolution, add_mul, smul_mul_assoc, smul_mul_assoc, ← sq,
    otherResolution_mul_x₃]
  match_scalars <;> simp <;> ring

end Canon.Skein.Torus
