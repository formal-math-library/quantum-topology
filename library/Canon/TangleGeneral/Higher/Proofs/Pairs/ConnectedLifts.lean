import Canon.TangleGeneral.Glued.Proofs.ConnectedLifts
import Canon.TangleGeneral.Higher.Proofs.Pairs.Parameters
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The lifts of a label of caps to the parameters of pairs have one component

From dimension two on the frames over which the last row vanishes have codimension at least two.
So every smooth segment of frames between two planes onto the row is, relative to its ends, moved
off them by a small multiple of one change of the starting frame: the row of a smooth segment,
divided by a weight vanishing at its ends, misses some small vector.  Hence the parameters of pairs
over one label, with their paths, form one component, and a reading of configurations over them
depends only on the configuration.

## Main results

* `TangleGeneral.Higher.exists_rowFrames_triangle`: segments deform to ones onto the row.
* `TangleGeneral.Higher.π₀_mk_eq_pairLabel`: **all lifts of a point have one component.**
-/

open CategoryTheory Opposite Simplicial Limits HomotopicalAlgebra HigherBord HigherCat Set
open SSet.modelCategoryQuillen
open SSet (stdSimplex)
open TangleGeneral.Glued (withPaths withConstPaths pathEndValue)
open scoped unitInterval ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- A step from zero before one quarter to one after three quarters. -/
private def step (v : ℝ) : ℝ :=
  Real.smoothTransition (2 * v - 1 / 2)

private theorem step_of_le {v : ℝ} (h : v ≤ 1 / 4) : step v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem step_of_ge {v : ℝ} (h : 3 / 4 ≤ v) : step v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- Times and weights on a triangle: the time is that of the edge opposite the middle vertex
there, and on the edge opposite the last one it stays in the unit interval. -/
private theorem exists_blend : ∃ A Φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ Φ ∧
    (∀ y, 0 ≤ Φ y ∧ Φ y ≤ 1) ∧ (∀ y, Φ y ≠ 0 → A y ∈ Icc (-2 : ℝ) 3) ∧
    (∀ y, y 1 = 0 → A y = y 2 ∧ Φ y = 0) ∧
    (∀ y, y 0 = 0 → y 1 + y 2 = 1 → A y = 1 ∧ Φ y = 0) ∧
    (∀ y, y 2 = 0 → A y ∈ Icc (0 : ℝ) 1 ∧ Φ y = A y * (1 - A y)) := by
  let P : ℝ → ℝ := fun v ↦ step v * (1 - step v)
  let A : (Fin 3 → ℝ) → ℝ := fun y ↦ y 1 * (step (y 1 + y 2) * (y 1 + y 2)⁻¹) + y 2
  let Φ : (Fin 3 → ℝ) → ℝ := fun y ↦ P (y 1 + y 2) *
    (Real.smoothTransition (y 1 * (y 1 + y 2)⁻¹) *
      Real.smoothTransition (2 - y 1 * (y 1 + y 2)⁻¹))
  have hv : ContDiff ℝ ∞ fun y : Fin 3 → ℝ ↦ y 1 + y 2 :=
    (contDiff_apply ℝ ℝ 1).add (contDiff_apply ℝ ℝ 2)
  have hstep : ∀ y : Fin 3 → ℝ, ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ ↦ step (z 1 + z 2)) y :=
    fun y ↦ (contDiff_step.comp hv).contDiffAt
  have hnear : ∀ y : Fin 3 → ℝ, y 1 + y 2 = 0 → ∀ᶠ z in 𝓝 y, z 1 + z 2 ≤ 1 / 4 := fun y hy ↦
    (hv.continuous.continuousAt.eventually (Iio_mem_nhds (show y 1 + y 2 < 1 / 4 by linarith))).mono
      fun z (hz : z 1 + z 2 < 1 / 4) ↦ hz.le
  have hP : ∀ v : ℝ, 0 ≤ P v ∧ P v ≤ 1 := fun v ↦ by
    have h₀ := Real.smoothTransition.nonneg (2 * v - 1 / 2)
    have h₁ := Real.smoothTransition.le_one (2 * v - 1 / 2)
    exact ⟨mul_nonneg h₀ (sub_nonneg.2 h₁), by simp only [P, step]; nlinarith⟩
  refine ⟨A, Φ, contDiff_iff_contDiffAt.2 fun y ↦ ?_, contDiff_iff_contDiffAt.2 fun y ↦ ?_,
    fun y ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y h₀ h₁ ↦ ?_, fun y hy ↦ ?_⟩
  · refine ((contDiff_apply ℝ ℝ 1).contDiffAt.mul ?_).add (contDiff_apply ℝ ℝ 2).contDiffAt
    by_cases h : y 1 + y 2 = 0
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hnear y h).mono fun z hz ↦ by simp [step_of_le hz])
    · exact (hstep y).mul (hv.contDiffAt.inv h)
  · by_cases h : y 1 + y 2 = 0
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hnear y h).mono fun z hz ↦ by simp [Φ, P, step_of_le hz])
    · have hr := (contDiff_apply ℝ ℝ (1 : Fin 3)).contDiffAt.mul (hv.contDiffAt (x := y).inv h)
      exact ((hstep y).mul (contDiffAt_const.sub (hstep y))).mul
        ((Real.smoothTransition.contDiff.contDiffAt.comp y hr).mul
          (Real.smoothTransition.contDiff.contDiffAt.comp y (contDiffAt_const.sub hr)))
  · have h₀ := Real.smoothTransition.nonneg (y 1 * (y 1 + y 2)⁻¹)
    have h₁ := Real.smoothTransition.le_one (y 1 * (y 1 + y 2)⁻¹)
    have h₂ := Real.smoothTransition.nonneg (2 - y 1 * (y 1 + y 2)⁻¹)
    have h₃ := Real.smoothTransition.le_one (2 - y 1 * (y 1 + y 2)⁻¹)
    exact ⟨mul_nonneg (hP _).1 (mul_nonneg h₀ h₂),
      mul_le_one₀ (hP _).2 (mul_nonneg h₀ h₂) (mul_le_one₀ h₁ h₂ h₃)⟩
  · have hs : 1 / 4 < y 1 + y 2 ∧ y 1 + y 2 < 3 / 4 := by
      refine ⟨lt_of_not_ge fun h ↦ hy ?_, lt_of_not_ge fun h ↦ hy ?_⟩
      · simp [Φ, P, step_of_le h]
      · simp [Φ, P, step_of_ge h]
    have hr : 0 < y 1 * (y 1 + y 2)⁻¹ ∧ y 1 * (y 1 + y 2)⁻¹ < 2 := by
      refine ⟨lt_of_not_ge fun h ↦ hy ?_, lt_of_not_ge fun h ↦ hy ?_⟩
      · simp [Φ, Real.smoothTransition.zero_of_nonpos h]
      · simp [Φ, Real.smoothTransition.zero_of_nonpos (show 2 - y 1 * (y 1 + y 2)⁻¹ ≤ 0 by
          linarith)]
    set r := y 1 * (y 1 + y 2)⁻¹
    have e : A y = r * step (y 1 + y 2) + (y 1 + y 2) * (1 - r) := by
      have : r * (y 1 + y 2) = y 1 := inv_mul_cancel_right₀ (ne_of_gt (by linarith [hs.1])) _
      simp only [A, r]
      linear_combination this
    have h₀ : 0 ≤ step (y 1 + y 2) := Real.smoothTransition.nonneg _
    have h₁ : step (y 1 + y 2) ≤ 1 := Real.smoothTransition.le_one _
    constructor <;> rw [e] <;> nlinarith
  · constructor <;> simp [A, Φ, hy, Real.smoothTransition.zero]
  · have e : step (y 1 + y 2) = 1 := by rw [h₁]; exact step_of_ge (by norm_num)
    refine ⟨?_, by simp [Φ, P, e]⟩
    simp only [A, e]
    rw [h₁, inv_one, mul_one, mul_one, h₁]
  · have hA : A y = step (y 1) := by
      by_cases h : y 1 = 0
      · simp [A, hy, h, step_of_le]
      · simp only [A, hy, add_zero]
        field_simp
    refine ⟨hA ▸ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩
    rw [hA]
    by_cases h : y 1 = 0
    · simp [Φ, P, hy, h, step_of_le]
    · have h1 : Real.smoothTransition (1 : ℝ) = 1 := Real.smoothTransition.one
      simp [Φ, P, hy, h, show (2 : ℝ) - 1 = 1 by norm_num, h1]

/-- The point of a segment at a time. -/
private def timePoint : C(ℝ, ExtSimplex 1) :=
  ⟨fun a ↦ ⟨![1 - a, a], by simp⟩, Continuous.subtype_mk (continuous_pi fun i ↦ by
    fin_cases i <;> simp <;> fun_prop) fun _ ↦ by simp⟩

private theorem timePoint_eq (z : ExtSimplex 1) : timePoint (z.1 1) = z := by
  refine Subtype.ext (funext fun i ↦ ?_)
  have := z.2
  rw [Fin.sum_univ_two] at this
  fin_cases i <;> simp [timePoint]
  linarith

/-- The last row of a frame, in coordinates. -/
private def lastRow :
    ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) →L[ℝ] (Fin (n + 2) → ℝ) :=
  ContinuousLinearMap.pi fun a ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) (Fin.last (k + n))).comp
      (ContinuousLinearMap.apply ℝ (Fin (k + (n + 1)) → ℝ) (Pi.single a 1))

private theorem readRows_zero (x : Fin (k + (n + 1)) → ℝ) :
    readRows (0 : Fin (n + 2)) x 0 = x (Fin.last (k + n)) :=
  readRows_apply ⟨le_rfl, by simp⟩ x _ (by simp; omega)

/-- A frame with a last row is onto the first rows, which are only this one. -/
private theorem isOntoRows_zero {L : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (h : lastRow L ≠ 0) : IsOntoRows (0 : Fin (n + 2)) L := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  refine fun w ↦ ⟨(w 0 / lastRow L a) • Pi.single a 1, fun b hb ↦ ?_⟩
  obtain rfl : b = 0 := le_antisymm hb.1 (Fin.zero_le _)
  rw [readRows_zero, map_smul, Pi.smul_apply, smul_eq_mul]
  exact div_mul_cancel₀ _ ha

/-- Frames onto the first rows have a last row. -/
private theorem lastRow_ne_zero {L : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (h : IsOntoRows (0 : Fin (n + 2)) L) : lastRow L ≠ 0 := fun hL ↦ by
  obtain ⟨τ, hτ⟩ := h (Pi.single 0 1)
  have h₁ := hτ 0 ⟨le_rfl, by simp⟩
  rw [readRows_zero, pi_eq_sum_univ' τ, map_sum, Finset.sum_apply,
    Finset.sum_eq_zero fun b _ ↦ ?_] at h₁
  · simp at h₁
  · rw [map_smul, Pi.smul_apply, show L (Pi.single b 1) (Fin.last (k + n)) = 0 from congrFun hL b,
      smul_zero]

/-- The change of a frame with a given last row and no other. -/
private def rowShift :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ∑ a, (ContinuousLinearMap.proj a).smulRight
    ((ContinuousLinearMap.proj (φ := fun _ ↦ ℝ) a).smulRight
      (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ))

private theorem lastRow_rowShift (c : Fin (n + 2) → ℝ) :
    lastRow (k := k) (rowShift c) = c := by
  funext a
  simp [lastRow, rowShift, Finset.sum_apply, Pi.single_apply, apply_ite]

/-- Paths from planes onto the rows, as families of smooth starts. -/
abbrev rowFrameIncl (k n : ℕ) (p : Fin (n + 2)) :
    (rowFrameSet k (n + 1) p : SSet.{0}) ⟶ (smoothFrameSet k (n + 1) : SSet.{0}) where
  app L := ↾fun x ↦
    ⟨((⟨Subtype.val, continuous_subtype_val⟩ :
        C(RowFrames k (n + 1) p, CapFrames k (n + 1))).comp (smoothPoint x) :
      C(ExtSimplex L.unop.len, CapFrames k (n + 1))), x.2⟩
  naturality _ _ _ := rfl

/-- **Segments of frames between planes onto the row deform relative to the ends to segments of
planes onto the row**, by a triangle with a degenerate side. -/
theorem exists_rowFrames_triangle (z z' : (rowFrameSet k (n + 1) 0 : SSet.{0}) _⦋0⦌)
    (e : (smoothFrameSet k (n + 1) : SSet.{0}) _⦋1⦌)
    (h₁ : (smoothFrameSet k (n + 1) : SSet.{0}).δ 1 e = (rowFrameIncl k n 0).app _ z)
    (h₀ : (smoothFrameSet k (n + 1) : SSet.{0}).δ 0 e = (rowFrameIncl k n 0).app _ z') :
    ∃ (d : (rowFrameSet k (n + 1) 0 : SSet.{0}) _⦋1⦌)
      (τ : (smoothFrameSet k (n + 1) : SSet.{0}) _⦋2⦌),
      (rowFrameSet k (n + 1) 0 : SSet.{0}).δ 1 d = z ∧
      (rowFrameSet k (n + 1) 0 : SSet.{0}).δ 0 d = z' ∧
      (smoothFrameSet k (n + 1) : SSet.{0}).δ 2 τ = (rowFrameIncl k n 0).app _ d ∧
      (smoothFrameSet k (n + 1) : SSet.{0}).δ 1 τ = e ∧
      ∀ s, smoothPoint ((smoothFrameSet k (n + 1) : SSet.{0}).δ 0 τ) s =
        (smoothPoint z' ⟨Pi.single 0 1, by simp⟩).1 := by
  let x : C(ExtSimplex 1, CapFrames k (n + 1)) := smoothPoint e
  obtain ⟨G, hG, hG'⟩ := e.2
  have hpt : ∀ (w : ExtSimplex 0), w = ⟨Pi.single 0 1, by simp⟩ := fun w ↦ Subsingleton.elim _ _
  -- the ends
  have hend : ∀ (i : Fin 2) (v : (rowFrameSet k (n + 1) 0 : SSet.{0}) _⦋0⦌),
      (smoothFrameSet k (n + 1) : SSet.{0}).δ i e = (rowFrameIncl k n 0).app _ v →
      ∀ w, x (ExtSimplex.map i.succAbove w) = (smoothPoint v w).1 := fun i v h w ↦
    congrArg (fun y ↦ smoothPoint y w) h
  have hx₀ : x (timePoint 0) = (smoothPoint z ⟨Pi.single 0 1, by simp⟩).1 := by
    rw [← hend 1 z h₁]
    refine congrArg x ((timePoint_eq _).symm.trans (congrArg timePoint ?_)).symm
    exact ExtSimplex.map_succAbove_val_self 1 _
  have hx₁ : x (timePoint 1) = (smoothPoint z' ⟨Pi.single 0 1, by simp⟩).1 := by
    rw [← hend 0 z' h₀]
    refine congrArg x ((timePoint_eq _).symm.trans (congrArg timePoint ?_)).symm
    exact (ExtSimplex.map_succAbove_val_succAbove 0 _ 0).trans (by simp)
  -- the row of the segment and a vector it misses after weighting
  let start : ℝ → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) := fun a ↦ G (timePoint a).1
  have hstart : ∀ a, start a = startDir (x (timePoint a)) := fun a ↦ hG' _
  have hline : ContDiff ℝ ∞ fun a : ℝ ↦ (timePoint a).1 := contDiff_pi.2 fun i ↦ by
    fin_cases i <;> simp [timePoint] <;> fun_prop
  let ratio : ℝ → Fin (n + 2) → ℝ := fun a ↦ -(a * (1 - a))⁻¹ • lastRow (start a)
  have hbad : Dense (ratio '' Ioo 0 1)ᶜ := by
    refine ContDiffOn.dense_compl_image_of_dimH_lt_finrank (s := Ioo 0 1) ?_ (convex_Ioo 0 1)
      Subset.rfl ?_
    · refine ((((contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn).inv
        fun a ha ↦ (mul_pos ha.1 (sub_pos.2 ha.2)).ne').neg.smul ?_)
      exact ((lastRow.contDiff.comp ((hG.of_le (by simp)).comp (hline.of_le (by simp)))).contDiffOn)
    · refine lt_of_le_of_lt (dimH_mono (subset_univ _)) ?_
      rw [Real.dimH_univ, Module.finrank_fin_fun]
      exact_mod_cast Nat.lt_add_left n (by norm_num : 1 < 2)
  have : CompactSpace (Icc (-2 : ℝ) 3) := isCompact_iff_compactSpace.1 isCompact_Icc
  let B := (inversesAlong (x.comp (timePoint.comp ⟨Subtype.val, continuous_subtype_val⟩ :
    C(Icc (-2 : ℝ) 3, ExtSimplex 1)))).uncurry
  let U : Set (Fin (n + 2) → ℝ) :=
    {c | ‖B‖ * ‖(horizontalIncl k (n + 1)).comp (rowShift c)‖ < 1}
  obtain ⟨c, hcU, hc⟩ := hbad.inter_open_nonempty U
    (isOpen_lt (continuous_const.mul (continuous_norm.comp
      (continuous_const.clm_comp rowShift.continuous))) continuous_const) ⟨0, by simp [U]⟩
  let w := (horizontalIncl k (n + 1)).comp (rowShift (k := k) c)
  obtain ⟨A, Φ, hA, hΦ, hΦ01, hΦA, hmid, hlast, hfirst⟩ := exists_blend
  -- the triangle
  let vec : ExtSimplex 2 × I → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1 + 1)) → ℝ) :=
    fun q ↦ (x (timePoint (A q.1.1))).1 q.2 + (Φ q.1.1 * (1 - (q.2 : ℝ))) • w
  have hval : Continuous fun y : ExtSimplex 2 ↦ y.1 := continuous_subtype_val
  have hvec : Continuous vec := ((continuous_subtype_val.comp (x.continuous.comp
    (timePoint.continuous.comp (hA.continuous.comp (hval.comp continuous_fst))))).eval
      continuous_snd).add
    (((hΦ.continuous.comp (hval.comp continuous_fst)).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd))).smul continuous_const)
  let F : C(ExtSimplex 2, C(I, (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1 + 1)) → ℝ))) :=
    (⟨vec, hvec⟩ : C(ExtSimplex 2 × I, _)).curry
  have hspec : ∀ y, (∀ t, Function.Injective (F y t)) ∧
      (∀ v, F y 0 v (Fin.last (k + (n + 1))) = 0) ∧ F y 1 = lastFrame k (n + 1) := fun y ↦ by
    refine ⟨fun t ↦ ?_, fun v ↦ ?_, ?_⟩
    · show Function.Injective (vec (y, t))
      by_cases h : Φ y.1 = 0
      · simpa [vec, h] using (x (timePoint (A y.1))).2.1 t
      · exact injective_add_of_norm_lt ((x _).2.1 t)
          ((abs_of_nonneg (mul_nonneg (hΦ01 _).1 (sub_nonneg.2 t.2.2))).le.trans
            (mul_le_one₀ (hΦ01 _).2 (sub_nonneg.2 t.2.2) (by linarith [t.2.1])))
          (B.norm_coe_le_norm (⟨_, hΦA _ h⟩, t)) hcU
    · show vec (y, 0) v (Fin.last (k + (n + 1))) = 0
      simp [vec, w, (x (timePoint (A y.1))).2.2.1 v, horizontalIncl_last]
    · show vec (y, 1) = lastFrame k (n + 1)
      simpa [vec] using (x (timePoint (A y.1))).2.2.2
  let τ₀ : C(ExtSimplex 2, CapFrames k (n + 1)) :=
    ⟨fun y ↦ ⟨F y, hspec y⟩, F.continuous.subtype_mk _⟩
  have hsd : ∀ y, startDir (τ₀ y) = start (A y.1) + Φ y.1 • rowShift c := fun y ↦ by
    refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
    show horizontal k (n + 1) (vec (y, 0) v) i = _
    simp [hstart, vec, w, startDir, horizontal, horizontalIncl]
  let τ : (smoothFrameSet k (n + 1) : SSet.{0}) _⦋2⦌ :=
    ⟨τ₀, ⟨fun y ↦ G (timePoint (A y)).1 + Φ y • rowShift c,
      (hG.comp (hline.comp hA)).add (hΦ.smul contDiff_const), fun y ↦ (hsd y).symm⟩⟩
  have hτ : ∀ y : ExtSimplex 2, Φ y.1 = 0 → smoothPoint τ y = x (timePoint (A y.1)) := fun y h ↦
    Subtype.ext (ContinuousMap.ext fun t ↦ show vec (y, t) = _ by simp [vec, h])
  -- its first edge stands over the row
  have hrow : ∀ u : ExtSimplex 1,
      IsOntoRows 0 (startDir (τ₀ (ExtSimplex.map (2 : Fin 3).succAbove u))) := fun u ↦ by
    obtain ⟨⟨hA₀, hA₁⟩, hΦ'⟩ := hfirst _ (ExtSimplex.map_succAbove_val_self (2 : Fin 3) u)
    refine isOntoRows_zero ?_
    rw [hsd, map_add, map_smul, lastRow_rowShift, hΦ', hstart]
    set a := A (ExtSimplex.map (2 : Fin 3).succAbove u).1
    rcases hA₀.eq_or_lt with h | h
    · simpa [← h, hx₀] using lastRow_ne_zero (smoothPoint z _).2
    rcases hA₁.eq_or_lt with h' | h'
    · simpa [h', hx₁] using lastRow_ne_zero (smoothPoint z' _).2
    intro hzero
    refine hc ⟨a, ⟨h, h'⟩, ?_⟩
    show -(a * (1 - a))⁻¹ • lastRow (start a) = c
    rw [hstart, eq_neg_of_add_eq_zero_left hzero, neg_smul_neg, smul_smul,
      inv_mul_cancel₀ (mul_pos h (sub_pos.2 h')).ne', one_smul]
  let d : (rowFrameSet k (n + 1) 0 : SSet.{0}) _⦋1⦌ :=
    ⟨(⟨fun u ↦ ⟨τ₀ (ExtSimplex.map (2 : Fin 3).succAbove u), hrow u⟩,
        (τ₀.continuous.comp (ExtSimplex.continuous_map _)).subtype_mk _⟩ :
      C(ExtSimplex 1, RowFrames k (n + 1) 0)),
      ((smoothFrameSet k (n + 1) : SSet.{0}).δ 2 τ).2⟩
  refine ⟨d, τ, ?_, ?_, ?_, ?_, fun s ↦ ?_⟩
  · refine smoothPoint_ext fun s ↦ Subtype.ext ?_
    show smoothPoint τ (ExtSimplex.map (2 : Fin 3).succAbove
      (ExtSimplex.map (1 : Fin 2).succAbove s)) = (smoothPoint z s).1
    have h := hmid _ (show (ExtSimplex.map (2 : Fin 3).succAbove
      (ExtSimplex.map (1 : Fin 2).succAbove s)).1 1 = 0 from
        (ExtSimplex.map_succAbove_val_succAbove (2 : Fin 3) _ 1).trans
          (ExtSimplex.map_succAbove_val_self (1 : Fin 2) s))
    rw [hτ _ h.2, h.1, ExtSimplex.map_succAbove_val_self, hpt s, hx₀]
  · refine smoothPoint_ext fun s ↦ Subtype.ext ?_
    show smoothPoint τ (ExtSimplex.map (2 : Fin 3).succAbove
      (ExtSimplex.map (0 : Fin 2).succAbove s)) = (smoothPoint z' s).1
    set y := ExtSimplex.map (2 : Fin 3).succAbove (ExtSimplex.map (0 : Fin 2).succAbove s)
    have y₂ : y.1 2 = 0 := ExtSimplex.map_succAbove_val_self _ _
    have y₀ : y.1 0 = 0 := (ExtSimplex.map_succAbove_val_succAbove (2 : Fin 3) _ 0).trans
      (ExtSimplex.map_succAbove_val_self (0 : Fin 2) s)
    have h := hlast _ y₀ (by simpa [Fin.sum_univ_three, y₀] using y.2)
    rw [hτ _ h.2, h.1, hpt s, hx₁]
  · exact smoothPoint_ext fun _ ↦ rfl
  · refine smoothPoint_ext fun s ↦ ?_
    show smoothPoint τ (ExtSimplex.map (1 : Fin 3).succAbove s) = x s
    have h := hmid _ (ExtSimplex.map_succAbove_val_self (1 : Fin 3) s)
    rw [hτ _ h.2, h.1, show (ExtSimplex.map (1 : Fin 3).succAbove s).1 2 = s.1 1 from
      ExtSimplex.map_succAbove_val_succAbove (1 : Fin 3) s 1, timePoint_eq]
  · show smoothPoint τ (ExtSimplex.map (0 : Fin 3).succAbove s) = _
    set y := ExtSimplex.map (0 : Fin 3).succAbove s
    have y₀ : y.1 0 = 0 := ExtSimplex.map_succAbove_val_self _ _
    have h := hlast _ y₀ (by simpa [Fin.sum_univ_three, y₀] using y.2)
    rw [hτ _ h.2, h.1, hx₁]

/-- The points of a constant segment. -/
private theorem smoothPoint_const {E X : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : C(X, E)} (v : (Generation.smoothPart q : SSet.{0}) _⦋0⦌)
    (s : ExtSimplex 1) :
    smoothPoint (SSet.yonedaEquiv (SSet.const v : Δ[1] ⟶ (Generation.smoothPart q : SSet.{0}))) s =
      smoothPoint v (ExtSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom s) :=
  rfl

/-- The points of an included family. -/
private theorem smoothPoint_rowFrameIncl (v : (rowFrameSet k (n + 1) 0 : SSet.{0}) _⦋0⦌)
    (w : ExtSimplex 0) :
    smoothPoint ((rowFrameIncl k n 0).app (op ⦋0⦌) v) w = (smoothPoint v w).1 :=
  rfl

/-- The sheared families are the shear, then the inclusion. -/
private theorem shearedFrames_eq :
    shearedFrames (k := k) (0 : Fin (n + 2)) =
      (rowShear (0 : Fin (n + 2))).map ≫ rowFrameIncl k n 0 :=
  rfl

/-- The shear of the families is a weak equivalence. -/
private theorem isWeakEquivalence_rowShear_map :
    Canon.IsWeakEquivalence (rowShear (k := k) (0 : Fin (n + 2))).map := by
  have h : Canon.IsHomotopic (rowShear (k := k) (0 : Fin (n + 2))).map (𝟙 _) :=
    congrArg Bridge.toMappingComponent (rowShear (k := k) (0 : Fin (n + 2))).mk_map
  exact .of_isHomotopic (g := 𝟙 _) ((Canon.IsHomotopic.of_eq (Category.comp_id _)).trans h)
    ((Canon.IsHomotopic.of_eq (Category.id_comp _)).trans h)

/-- An edge with the points of a vertex is constant. -/
private theorem eq_const_of_smoothPoint (x : (smoothFrameSet k (n + 1) : SSet.{0}) _⦋1⦌)
    (v : (rowFrameSet k (n + 1) 0 : SSet.{0}) _⦋0⦌)
    (h : ∀ s, smoothPoint x s = (smoothPoint v ⟨Pi.single 0 1, by simp⟩).1) :
    SSet.yonedaEquiv.symm x = SSet.const ((rowFrameIncl k n 0).app (op ⦋0⦌) v) := by
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  refine smoothPoint_ext fun s ↦ ?_
  refine Eq.trans ?_ (smoothPoint_const _ _).symm
  refine Eq.trans ?_ (smoothPoint_rowFrameIncl _ _).symm
  refine (h s).trans ?_
  exact congrArg (fun w ↦ (smoothPoint v w).1) (Subsingleton.elim _ _)

/-- The ends of a segment between sheared families. -/
private theorem δ_eq_rowFrameIncl (e : (Δ[1] : SSet.{0}) ⟶ (smoothFrameSet k (n + 1) : SSet.{0}))
    (i : Fin 2) (v : (rowFrameSet k (n + 1) 0 : SSet.{0}) _⦋0⦌)
    (h : stdSimplex.δ i ≫ e =
      SSet.const ((shearedFrames (k := k) (0 : Fin (n + 2))).app (op ⦋0⦌) v)) :
    (smoothFrameSet k (n + 1) : SSet.{0}).δ i (SSet.yonedaEquiv e) =
      (rowFrameIncl k n 0).app _ ((rowShear (0 : Fin (n + 2))).map.app (op ⦋0⦌) v) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, h, SSet.yonedaEquiv_const, shearedFrames_eq,
    NatTrans.comp_app_apply]

/-- An edge of rows between shears is that of an edge between the constant lifts. -/
private theorem exists_edge_of_rows (z z' : (rowFrameSet k (n + 1) 0 : SSet.{0}) _⦋0⦌)
    (d : (rowFrameSet k (n + 1) 0 : SSet.{0}) _⦋1⦌)
    (h₁ : (rowFrameSet k (n + 1) 0 : SSet.{0}).δ 1 d =
      (rowShear (0 : Fin (n + 2))).map.app (op ⦋0⦌) z)
    (h₀ : (rowFrameSet k (n + 1) 0 : SSet.{0}).δ 0 d =
      (rowShear (0 : Fin (n + 2))).map.app (op ⦋0⦌) z') :
    ∃ ξ : Δ[1] ⟶ withPaths (shearedFrames (k := k) (0 : Fin (n + 2))),
      stdSimplex.δ 1 ≫ ξ = SSet.const
        ((withConstPaths (shearedFrames (k := k) (0 : Fin (n + 2)))).app (op ⦋0⦌) z) ∧
      stdSimplex.δ 0 ≫ ξ = SSet.const
        ((withConstPaths (shearedFrames (k := k) (0 : Fin (n + 2)))).app (op ⦋0⦌) z') ∧
      ξ ≫ pathEndValue (shearedFrames (k := k) (0 : Fin (n + 2))) =
        SSet.yonedaEquiv.symm d ≫ rowFrameIncl k n 0 :=
  Glued.exists_edge_of_trivial _ isWeakEquivalence_rowShear_map _ shearedFrames_eq z z' _
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, h₁, SSet.yonedaEquiv_symm_zero])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, h₀, SSet.yonedaEquiv_symm_zero])

/-- **All lifts of one point to the parameters of the first pairs have one component.** -/
theorem π₀_mk_eq_pairLabel {X : SSet.{0}} (q : X ⟶ (smoothFrameSet k (n + 1) : SSet.{0}))
    (a b : (pullback (pairLabel (k := k) (0 : Fin (n + 2))) q : SSet.{0}) _⦋0⦌)
    (hab : (pullback.snd (pairLabel (k := k) (0 : Fin (n + 2))) q).app (op ⦋0⦌) a =
      (pullback.snd (pairLabel (k := k) (0 : Fin (n + 2))) q).app (op ⦋0⦌) b) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  refine Glued.π₀_mk_eq_of_snd (shearedFrames (k := k) (0 : Fin (n + 2))) q
    (Glued.exists_edge_over _ fun z z' e he₁ he₀ ↦ ?_) a b hab
  obtain ⟨d, τ, hd₁, hd₀, hτ₂, hτ₁, hτ₀⟩ := exists_rowFrames_triangle
    ((rowShear (0 : Fin (n + 2))).map.app _ z) ((rowShear (0 : Fin (n + 2))).map.app _ z')
    (SSet.yonedaEquiv e) (δ_eq_rowFrameIncl e 1 z he₁) (δ_eq_rowFrameIncl e 0 z' he₀)
  obtain ⟨ξ, hξ₁, hξ₀, hξ⟩ := exists_edge_of_rows z z' d hd₁ hd₀
  refine ⟨ξ, SSet.yonedaEquiv.symm τ, hξ₁, hξ₀, ?_, ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, hτ₂, ← SSet.yonedaEquiv_symm_comp]
    exact hξ.symm
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, hτ₁, Equiv.symm_apply_apply]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, shearedFrames_eq, NatTrans.comp_app_apply]
    exact eq_const_of_smoothPoint _ _ hτ₀

end TangleGeneral.Higher

end
