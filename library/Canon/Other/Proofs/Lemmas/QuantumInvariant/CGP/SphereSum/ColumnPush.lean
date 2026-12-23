import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.PushedBall
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.BallPicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.WindowColumn

/-!
# Balls pushed into the window column

The unit ball and the rays of a radial row in the first ball are pushed by a motion resting
outside that ball into a high part of the window column, and those in the second ball, seen
through the turn of the collar, into a part below it. A change of radius moves the high part, as
it stands in the column, below the middle one.

## Main definitions

* `Canon.CircleSurgery.columnRadius`: the radius of the column over a height.
* `Canon.CircleSurgery.openColumnImage`: the image of an open part of the column.

## Main results

* `Canon.CircleSurgery.exists_highPush`, `Canon.CircleSurgery.exists_upperPush`
* `Canon.CircleSurgery.exists_columnDrop`, `Canon.CircleSurgery.exists_lowPush`
-/

noncomputable section

open Set Function Metric Real
open scoped Manifold ContDiff

namespace Canon.CircleSurgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The radius of the points of the column over a height. -/
def columnRadius (y : ℝ) : ℝ := 2 * exp (2 * π * windowTime (columnTime y))

/-- The image of the open part of the column between two heights. -/
def openColumnImage (f : ℝ → ℝ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  boxShell ∘ windowColumn f '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b}

lemma norm_boxShell_windowColumn (f : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    ‖boxShell (windowColumn f z)‖ = columnRadius (z 1) := by
  simp [norm_boxShell, windowColumn, columnRadius]

lemma columnRadius_mem (y : ℝ) : columnRadius y ∈ Ioo (2 : ℝ) 3 := by
  simpa [norm_boxShell_windowColumn] using norm_boxShell_windowColumn_mem id !₂[0, y, 0]

lemma strictAnti_columnRadius : StrictAnti columnRadius := fun a b h => by
  have h1 : columnTime b < columnTime a := by
    rw [columnTime, columnTime]
    linarith [exp_lt_exp.2 h]
  have h2 : windowTime (columnTime b) < windowTime (columnTime a) := by
    rw [windowTime, windowTime]
    linarith [(div_lt_div_iff_of_pos_right pi_pos).2 (arctan_strictMono h1)]
  exact mul_lt_mul_of_pos_left
    (exp_lt_exp.2 (mul_lt_mul_of_pos_left h2 two_pi_pos)) two_pos

lemma continuous_columnRadius : Continuous columnRadius := by
  unfold columnRadius windowTime columnTime
  fun_prop

/-- The derivative of the radius of the column in the height is negative. -/
private lemma deriv_columnRadius_neg (y : ℝ) : deriv columnRadius y < 0 := by
  set t := columnTime y
  have ht : HasDerivAt columnTime (-exp y) y := (Real.hasDerivAt_exp y).const_sub _
  have hw : HasDerivAt windowTime (1 / (1 + t ^ 2) / π) t :=
    ((hasDerivAt_arctan _).div_const π).const_add (1 / 2)
  have h : HasDerivAt columnRadius
      (2 * (exp (2 * π * windowTime t) * (2 * π * (1 / (1 + t ^ 2) / π * -exp y)))) y :=
    (((hw.comp y ht).const_mul (2 * π)).exp).const_mul 2
  rw [h.deriv]
  have hp : 0 < 1 / (1 + t ^ 2) / π * exp y := by positivity
  have := exp_pos (2 * π * windowTime t)
  nlinarith [mul_pos this (mul_pos two_pi_pos hp)]

private lemma contDiff_columnRadius : ContDiff ℝ ∞ columnRadius :=
  contDiff_const.mul (contDiff_const.mul (contDiff_const.add ((contDiff_arctan.comp
    (contDiff_const.sub Real.contDiff_exp)).div_const π))).exp

/-- Points of the column over one point across are on one ray. -/
lemma boxShell_windowColumn_smul (f : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 3)) (y : ℝ) :
    boxShell (windowColumn f !₂[z 0, y, z 2]) =
      (columnRadius y / columnRadius (z 1)) • boxShell (windowColumn f z) := by
  have hw : windowPoint (windowColumn f !₂[z 0, y, z 2]) =
      (windowTime (columnTime y), (windowPoint (windowColumn f z)).2) := by
    simp [windowPoint, windowColumn]
  have hz : (windowPoint (windowColumn f z)).1 = windowTime (columnTime (z 1)) := by
    simp [windowPoint, windowColumn]
  simp only [boxShell, polarVec, hw, hz, columnRadius, smul_smul]
  congr 1
  field_simp

/-- A change of radius that rests beyond the radius over the height `203 / 100` and is, on the
column between the heights `3 / 2` and `5`, a change of the heights that lowers those from
`83 / 20` on by two units. -/
theorem exists_columnDrop :
    ∃ (h : AmbientIsotopy) (φ : ℝ → ℝ),
      (∀ s v, columnRadius (203 / 100) ≤ ‖v‖ → h.toFun s v = v) ∧
      (ContDiff ℝ ∞ φ ∧ (∀ y, 0 < deriv φ y) ∧ (∀ y ≤ 203 / 100, φ y = y) ∧
        ∀ y, 83 / 20 ≤ y → φ y = y - 2) ∧
      ∀ (f : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 3)), z 1 ∈ Icc (3 / 2) 5 →
        h.toFun 1 (boxShell (windowColumn f z)) =
          boxShell (windowColumn f !₂[z 0, φ (z 1), z 2]) := by
  obtain ⟨φ, hφ, hφ', hφid, hφt⟩ := exists_increasing_join
    (show (203 / 100 : ℝ) < 83 / 20 by norm_num) contDiff_id
    (show ContDiff ℝ ∞ fun y : ℝ => y - 2 by fun_prop) (fun y => by simp)
    (fun y => by simp) (by norm_num)
  obtain ⟨F, hF, hF', hFs, hFv⟩ := exists_extension_deriv_pos (v := fun y => -columnRadius y)
    (a := 1) (b := 6) isOpen_univ (by norm_num) (subset_univ _)
    contDiff_columnRadius.neg.contDiffOn fun t _ => by
      rw [show (fun y => -columnRadius y) = -columnRadius from rfl, deriv.neg]
      linarith [deriv_columnRadius_neg t]
  have hmono := strictMono_of_deriv_pos hF'
  have hφm := (strictMono_of_deriv_pos hφ').monotone
  let e := (hmono.orderIsoOfSurjective F hFs).toHomeomorph
  have he : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (f' := deriv F) (fun x => (hF' x).ne')
    (fun x => (hF.differentiable (by simp) x).hasDerivAt) hF
  have hd : ∀ r, HasDerivAt e.symm (deriv F (e.symm r))⁻¹ r := fun r =>
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      (hF.differentiable (by simp) _).hasDerivAt (hF' _).ne'
      (Filter.Eventually.of_forall fun y => e.apply_symm_apply y)
  set g : ℝ → ℝ := fun r => -F (φ (e.symm (-r)))
  have hg : ∀ r, HasDerivAt g
      (deriv F (φ (e.symm (-r))) * (deriv φ (e.symm (-r)) * (deriv F (e.symm (-r)))⁻¹)) r :=
    fun r => by
    have h1 := (hd (-r)).comp r (hasDerivAt_neg r)
    have h2 := (hφ.differentiable (by simp) _).hasDerivAt.comp r h1
    exact (((hF.differentiable (by simp) _).hasDerivAt.comp r h2).neg).congr_deriv (by
      simp only [comp_apply]; ring)
  have hinv : ∀ y ∈ Icc (1 : ℝ) 6, e.symm (-columnRadius y) = y := fun y hy => by
    show e.symm (-columnRadius y) = y
    rw [← show F y = -columnRadius y from hFv hy]
    exact e.symm_apply_apply y
  have hgy : ∀ y ∈ Icc (3 / 2 : ℝ) 5, g (columnRadius y) = columnRadius (φ y) := by
    intro y hy
    have h1 : φ (3 / 2) = 3 / 2 := hφid _ (by norm_num)
    have h5 : φ 5 = 5 - 2 := hφt _ (by norm_num)
    show -F (φ (e.symm (-columnRadius y))) = _
    rw [hinv y ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      hFv ⟨by linarith [hφm hy.1], by linarith [hφm hy.2]⟩, neg_neg]
  have hgc : ContDiff ℝ ∞ g := (hF.comp (hφ.comp (he.comp contDiff_neg))).neg
  obtain ⟨h, hh, hh', hhl, hhr⟩ := exists_increasing_join (f := id) (g := g)
    (b := columnRadius 5) (columnRadius_mem 5).1 contDiff_id hgc (fun r => by simp)
    (fun r => by rw [(hg r).deriv]; exact mul_pos (hF' _) (mul_pos (hφ' _) (inv_pos.2 (hF' _))))
    (by rw [hgy 5 ⟨by norm_num, le_rfl⟩]; exact (columnRadius_mem _).1)
  set R := columnRadius (203 / 100)
  have hR : columnRadius 5 < R := strictAnti_columnRadius (by norm_num)
  have hfix : ∀ r ∉ Ioo 2 R, h r = r := fun r hr => by
    rcases not_and_or.1 hr with hr | hr <;> rw [not_lt] at hr
    · exact hhl r hr
    · have hle : e.symm (-r) ≤ 203 / 100 := by
        rw [← hmono.le_iff_le,
          show F (203 / 100) = -R from hFv ⟨by norm_num, by norm_num⟩]
        exact (e.apply_symm_apply (-r)).trans_le (neg_le_neg hr)
      rw [hhr r (by linarith)]
      show -F (φ (e.symm (-r))) = r
      rw [hφid _ hle, id_eq, show F (e.symm (-r)) = -r from e.apply_symm_apply _, neg_neg]
  obtain ⟨G, hG, hout, -, hsmul⟩ := exists_radial_family (0 : EuclideanSpace ℝ (Fin 3)) two_pos
    hh hh' hfix
  simp only [sub_zero, zero_add] at hout hsmul
  obtain ⟨A, hA⟩ := AmbientIsotopy.exists_of_supported (g := G) hG.smooth
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    (fun s v hv => hout s v fun h' => hv (mem_closedBall_zero_iff.2 h'.2.le))
    (fun v => congrFun hG.zero v) hG.injective hG.injective_fderiv
  refine ⟨A, φ, fun s v hv => by rw [hA]; exact hout s v fun h' => h'.2.not_ge hv,
    ⟨hφ, hφ', hφid, hφt⟩, fun f z hz => ?_⟩
  rw [hA, hsmul, norm_boxShell_windowColumn, hhr _ (strictAnti_columnRadius.antitone hz.2),
    hgy _ hz, boxShell_windowColumn_smul]

variable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ s, 0 < deriv f s)

include hf hf' in
lemma isOpen_openColumnImage (a b : ℝ) : IsOpen (openColumnImage f a b) := by
  rw [openColumnImage, image_comp]
  refine (show IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ boxShell from
    isLocalDiffeomorphAt_boxShell).isOpenMap _ ?_
  rw [show windowColumn f '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b} =
    boxSpace ⁻¹' (boxSpace ∘ windowColumn f '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b}) by
      rw [image_comp, boxSpace_injective.preimage_image]]
  refine ((isPositiveEmbedding_boxSpace_windowColumn hf hf').1.isOpenMap _ ?_).preimage
    contDiff_boxSpace.continuous
  have hc (i : Fin 3) : Continuous fun z : E3 => z i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt (hc 0).abs continuous_const).inter ((isOpen_lt (hc 2).abs
    continuous_const).inter (isOpen_Ioo.preimage (hc 1)))

variable {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, f (Skein.Encircled.lane n j) = x j)

include hf hx in
/-- The sector between the rays at the places is in the column. -/
private lemma mem_openColumnImage {a b c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) {s : ℝ}
    (hs : ∃ i j, x i ≤ s ∧ s ≤ x j) {k : ℝ} (hk : 0 < k)
    (hn : ‖k • (!₂[s, -1, 0] : E3)‖ ∈ Icc (columnRadius d) (columnRadius c)) :
    k • (!₂[s, -1, 0] : E3) ∈ openColumnImage f a b := by
  obtain ⟨i, j, hi, hj⟩ := hs
  obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc
    (a := Skein.Encircled.lane n i) (b := Skein.Encircled.lane n j) hf.continuous.continuousOn
    (mem_uIcc.2 (.inl ⟨(hx i).symm ▸ hi, (hx j).symm ▸ hj⟩))
  obtain ⟨y, hy, hye⟩ := intermediate_value_Icc' hcd continuous_columnRadius.continuousOn hn
  have hl : ∀ j, |Skein.Encircled.lane n j| < 3 / 8 := fun j => by
    simp only [Skein.Encircled.lane, abs_mul, abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)]
    linarith [Skein.abs_lanePlace_lt n j]
  refine ⟨!₂[t, y, 0], ⟨?_, by simp, by simp; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩, ?_⟩
  · have := abs_lt.1 (hl i)
    have := abs_lt.1 (hl j)
    rw [mem_uIcc] at ht
    simp only [Matrix.cons_val_zero]
    rw [abs_lt]
    rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]
  · rw [comp_apply, boxShell_windowColumn_mid]
    congr 1
    have hp : (0 : ℝ) < √(1 + f t ^ 2) := sqrt_pos.2 (by positivity)
    have hv : ‖(!₂[f t, -1, 0] : E3)‖ = √(1 + f t ^ 2) := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, add_comm]
    rw [← columnRadius, hye, norm_smul, hv, Real.norm_of_nonneg hk.le]
    field_simp

include hf hf' hx in
/-- The unit ball and the segments of the rays in the first ball pushed into a high part of the
column, with the radii beyond it at rest. -/
theorem exists_highPush [NeZero n] :
    ∃ A : AmbientIsotopy, (∀ s v, columnRadius (43 / 10) ≤ ‖v‖ → A.toFun s v = v) ∧
      (∀ v, ‖v‖ ≤ 1 → A.toFun 1 v ∈ openColumnImage f (17 / 4) (24 / 5)) ∧
      ∀ j, ∀ k : ℝ, 0 < k →
        ‖k • (!₂[x j, -1, 0] : EuclideanSpace ℝ (Fin 3))‖ ∈ Icc 1 (columnRadius (43 / 10)) →
        A.toFun 1 (k • !₂[x j, -1, 0]) ∈ openColumnImage f (17 / 4) (24 / 5) := by
  refine AmbientIsotopy.exists_pushedBall x (-1) (by norm_num) (pa := columnRadius (47 / 10))
    (by linarith [(columnRadius_mem (47 / 10)).1]) (strictAnti_columnRadius (by norm_num))
    (isOpen_openColumnImage hf hf' _ _) fun s hs k hk hn => ?_
  exact mem_openColumnImage hf hx (by norm_num) (by norm_num) (by norm_num) hs hk hn

include hf hf' hx in
/-- The unit ball and the segments of the rays in the second ball pushed, seen through the turn,
into an upper part of the column, with the radii beyond it at rest. -/
theorem exists_upperPush [NeZero n] :
    ∃ A : AmbientIsotopy, (∀ s v, 4 / columnRadius (37 / 10) ≤ ‖v‖ → A.toFun s v = v) ∧
      (∀ v, ‖v‖ ≤ 1 →
        sphereTurn (A.toFun 1 v) ∈ openColumnImage f (16 / 5) (15 / 4)) ∧
      ∀ j, ∀ k : ℝ, 0 < k →
        ‖k • (!₂[x j, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ ∈ Icc 1 (4 / columnRadius (37 / 10)) →
        sphereTurn (A.toFun 1 (k • !₂[x j, 1, 0])) ∈ openColumnImage f (16 / 5) (15 / 4) := by
  obtain ⟨hlo, hlo'⟩ := columnRadius_mem (33 / 10)
  obtain ⟨hhi, -⟩ := columnRadius_mem (37 / 10)
  have hanti := strictAnti_columnRadius (show (33 / 10 : ℝ) < 37 / 10 by norm_num)
  set O := {w : E3 | w ≠ 0 ∧ sphereTurn w ∈ openColumnImage f (16 / 5) (15 / 4)}
  have hO : IsOpen O := by
    show IsOpen (({0}ᶜ : Set E3) ∩ sphereTurn ⁻¹' openColumnImage f (16 / 5) (15 / 4))
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_compl_singleton
      (isOpen_openColumnImage hf hf' _ _)
    exact fun w hw => (mdifferentiableAt_sphereTurn hw).continuousAt.continuousWithinAt
  obtain ⟨A, h0, h1, h2⟩ := AmbientIsotopy.exists_pushedBall x 1 one_ne_zero
    (pa := 4 / columnRadius (33 / 10)) (pb := 4 / columnRadius (37 / 10))
    (by rw [lt_div_iff₀ (by linarith)]; linarith)
    (div_lt_div_of_pos_left four_pos (by linarith) hanti) hO fun s hs k hk hn => by
    set z : E3 := !₂[s, 1, 0]
    have hz : z ≠ 0 := fun e => by simpa [z] using congrArg (fun q : E3 => q 1) e
    have hv : k • z ≠ 0 := smul_ne_zero hk.ne' hz
    refine ⟨hv, ?_⟩
    have e : sphereTurn (k • z) = (4 / ‖k • z‖ ^ 2 * k) • (!₂[s, -1, 0] : E3) := by
      rw [sphereTurn, map_smul, smul_smul]
      congr 1
    have hp := norm_pos_iff.2 hv
    rw [e]
    refine mem_openColumnImage hf hx (c := 33 / 10) (d := 37 / 10) (by norm_num) (by norm_num)
      (by norm_num) hs (by positivity) ?_
    rw [← e, norm_sphereTurn]
    constructor
    · rw [le_div_iff₀ hp, mul_comm, ← le_div_iff₀ (by linarith)]
      exact hn.2
    · rw [div_le_iff₀ hp, mul_comm, ← div_le_iff₀ (by linarith)]
      exact hn.1
  exact ⟨A, h0, fun v hv => (h1 v hv).2, fun j k hk hn => (h2 j k hk hn).2⟩

include hf hf' hx in
/-- The motion into the high part followed by one that lowers this part two units, both at rest
from the radius of the column over the height `203 / 100` on. -/
theorem exists_lowPush [NeZero n] :
    ∃ (A A' : AmbientIsotopy) (φ : ℝ → ℝ),
      (∀ s v, columnRadius (43 / 10) ≤ ‖v‖ → A.toFun s v = v) ∧
      (∀ v, ‖v‖ ≤ 1 → A.toFun 1 v ∈ openColumnImage f (17 / 4) (24 / 5)) ∧
      (∀ j, ∀ k : ℝ, 0 < k →
        ‖k • (!₂[x j, -1, 0] : EuclideanSpace ℝ (Fin 3))‖ ∈ Icc 1 (columnRadius (43 / 10)) →
        A.toFun 1 (k • !₂[x j, -1, 0]) ∈ openColumnImage f (17 / 4) (24 / 5)) ∧
      (∀ s v, columnRadius (203 / 100) ≤ ‖v‖ → A'.toFun s v = v) ∧
      (ContDiff ℝ ∞ φ ∧ (∀ y, 0 < deriv φ y) ∧ (∀ y ≤ 203 / 100, φ y = y) ∧
        ∀ y, 83 / 20 ≤ y → φ y = y - 2) ∧
      ∀ v z, z 1 ∈ Icc (3 / 2) 5 → A.toFun 1 v = boxShell (windowColumn f z) →
        A'.toFun 1 v = boxShell (windowColumn f !₂[z 0, φ (z 1), z 2]) := by
  obtain ⟨A, hA, hb, hr⟩ := exists_highPush hf hf' hx
  obtain ⟨h, φ, hfix, hφ, hh⟩ := exists_columnDrop
  refine ⟨A, A.trans h, φ, hA, hb, hr, fun s v hv => ?_, hφ, fun v z hz e => ?_⟩
  · show h.toFun s (A.toFun s v) = v
    rw [hA s v ((strictAnti_columnRadius (by norm_num)).le.trans hv), hfix s v hv]
  · show h.toFun 1 (A.toFun 1 v) = _
    rw [e, hh f z hz]

end Canon.CircleSurgery

end
