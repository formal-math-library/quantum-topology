import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.Window
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SqueezeMaps
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Families

/-!
# Shifting a row inside the box

A chart of space that takes the box onto itself moves the middle of the flat middle plane sideways
by a small amount and fixes the loops. In it a row of strands stands at shifted positions and flat
tangles stay flat, with the same matchings.
-/

noncomputable section

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Encircling

open LineKink (Space framed)

/-- The weight of the shift at a position across the box: one up to a quarter, zero from three
fifths. -/
def shiftWeight (u : ℝ) : ℝ := evenCutoff (1 / 4) (3 / 5) u

/-- The shift of the plane by `d` near the middle, keeping the levels. -/
def shiftPlane (d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + d * shiftWeight p.1, p.2)

/-- The shift of space by `d` near the middle of the middle plane, keeping levels and heights. -/
def rowShift (d : ℝ) (p : Space) : Space :=
  !₂[p 0 + d * evenCutoff (1 / 4) (2 / 5) (p 2) * shiftWeight (p 0), p 1, p 2]

variable {d : ℝ}

/-- The weight changes slowly enough. -/
lemma abs_deriv_shiftWeight_le (u : ℝ) : |deriv shiftWeight u| ≤ 9 := by
  by_cases hu : |u| ≤ 3 / 5
  · have hh : HasDerivAt (fun x : ℝ => ((3 / 5 : ℝ) ^ 2 - x ^ 2) / ((3 / 5) ^ 2 - (1 / 4) ^ 2))
        (-(2 * u) / ((3 / 5) ^ 2 - (1 / 4) ^ 2)) u := by
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      exact (h2.const_sub _).div_const _
    have hT := (((Real.smoothTransition.contDiff (n := ⊤)).differentiable
        (by simp)) _).hasDerivAt.comp
      u hh
    rw [show deriv shiftWeight u = _ from hT.deriv, abs_mul, abs_div, abs_neg, abs_mul, abs_two]
    have h1 := deriv_smoothTransition_le_two
      (((3 / 5 : ℝ) ^ 2 - u ^ 2) / ((3 / 5) ^ 2 - (1 / 4) ^ 2))
    have h0 : 0 ≤ deriv Real.smoothTransition
        (((3 / 5 : ℝ) ^ 2 - u ^ 2) / ((3 / 5) ^ 2 - (1 / 4) ^ 2)) :=
      Real.smoothTransition.monotone.deriv_nonneg
    rw [abs_of_nonneg h0]
    have hden : |((3 / 5 : ℝ) ^ 2 - (1 / 4) ^ 2)| = 119 / 400 := by norm_num
    rw [hden]
    calc deriv Real.smoothTransition _ * (2 * |u| / (119 / 400))
        ≤ 2 * (2 * (3 / 5) / (119 / 400)) := by gcongr
      _ ≤ 9 := by norm_num
  · have he : shiftWeight =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 hu)] with v hv
      exact evenCutoff_of_le_abs (by norm_num) (by norm_num) hv.le
    rw [he.deriv_eq]
    simp

/-- Moving part of the way by the weight is increasing. -/
lemma exists_hasDerivAt_shift {e : ℝ} (he : |e| ≤ 1 / 16) (u : ℝ) :
    ∃ D, 0 < D ∧ HasDerivAt (fun u => u + e * shiftWeight u) D u := by
  refine ⟨1 + e * deriv shiftWeight u, ?_, (hasDerivAt_id u).add
    ((((contDiff_evenCutoff _ _).differentiable (by simp)) u).hasDerivAt.const_mul e)⟩
  have : |e * deriv shiftWeight u| ≤ 1 / 16 * 9 := by
    rw [abs_mul]
    exact mul_le_mul he (abs_deriv_shiftWeight_le u) (abs_nonneg _) (by norm_num)
  linarith [(abs_le.1 this).1]

/-- The weights of a point are at most one. -/
lemma abs_shift_le (hd : |d| ≤ 1 / 16) (z : ℝ) :
    |d * evenCutoff (1 / 4) (2 / 5) z| ≤ 1 / 16 := by
  obtain ⟨h0, h1⟩ := evenCutoff_mem (1 / 4) (2 / 5) z
  rw [abs_mul, abs_of_nonneg h0]
  exact (mul_le_of_le_one_right (abs_nonneg d) h1).trans hd

/-- The shift of space is smooth. -/
lemma contDiff_rowShift (d : ℝ) : ContDiff ℝ ∞ (rowShift d) := by
  have hp : ∀ i, ContDiff ℝ ∞ fun p : Space => p i := contDiff_euclidean.1 contDiff_id
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [(hp 0).add ((contDiff_const.mul ((contDiff_evenCutoff _ _).comp (hp 2))).mul
    ((contDiff_evenCutoff _ _).comp (hp 0))), hp 1, hp 2]

/-- The shift is the identity outside the middle of the middle plane. -/
lemma rowShift_eq_self {p : Space} (h : 3 / 5 ≤ |p 0| ∨ 2 / 5 ≤ |p 2|) : rowShift d p = p := by
  have h' : evenCutoff (1 / 4) (2 / 5) (p 2) * shiftWeight (p 0) = 0 := by
    rcases h with h | h
    · exact mul_eq_zero_of_right _ (evenCutoff_of_le_abs (by norm_num) (by norm_num) h)
    · exact mul_eq_zero_of_left (evenCutoff_of_le_abs (by norm_num) (by norm_num) h) _
  ext i
  fin_cases i <;> simp [rowShift, mul_assoc, h', -one_div]

/-- The shift takes the box onto itself. -/
lemma image_rowShift_modelBox (hd : |d| ≤ 1 / 16) : rowShift d '' modelBox = modelBox := by
  refine subset_antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, hp, rfl⟩
    by_cases h : 3 / 5 ≤ |p 0|
    · rwa [rowShift_eq_self (.inl h)]
    · intro i
      fin_cases i
      · show |p 0 + d * evenCutoff (1 / 4) (2 / 5) (p 2) * shiftWeight (p 0)| < 1
        have h1 := abs_add_le (p 0) (d * evenCutoff (1 / 4) (2 / 5) (p 2) * shiftWeight (p 0))
        have h2 : |d * evenCutoff (1 / 4) (2 / 5) (p 2) * shiftWeight (p 0)| ≤ 1 / 16 := by
          obtain ⟨h0, h1⟩ := evenCutoff_mem (1 / 4) (3 / 5) (p 0)
          rw [abs_mul, shiftWeight, abs_of_nonneg h0]
          exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (abs_shift_le hd _)
        linarith [not_le.1 h]
      exacts [hp 1, hp 2]
  · set g : ℝ → ℝ := fun u => u + d * evenCutoff (1 / 4) (2 / 5) (q 2) * shiftWeight u
    have hz : ∀ u, 3 / 5 ≤ |u| → g u = u := fun u hu => by
      simp [g, shiftWeight, -one_div, evenCutoff_of_le_abs
          (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hu]
    have hg : Continuous g := continuous_id.add
      (continuous_const.mul (contDiff_evenCutoff _ _).continuous)
    obtain ⟨hq0, hq1⟩ := abs_lt.1 (hq 0)
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 1 by norm_num) hg.continuousOn
      (show q 0 ∈ Ioo (g (-1)) (g 1) by
        rw [hz _ (by norm_num), hz _ (by norm_num)]; exact ⟨hq0, hq1⟩)
    refine ⟨!₂[u, q 1, q 2], fun i => ?_, ?_⟩
    · fin_cases i
      exacts [abs_lt.2 hu, hq 1, hq 2]
    · ext i
      fin_cases i
      exacts [hgu, rfl, rfl]

/-- The derivative of the shift along a line is that of the line moved. -/
lemma fderiv_rowShift_eq (d : ℝ) (p v w : Space)
    (h : HasDerivAt (fun t : ℝ => rowShift d (p + t • v)) w 0) :
    fderiv ℝ (rowShift d) p v = w := by
  have hl := (((contDiff_rowShift d).differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p) (by simp)
  rw [one_smul] at hl
  exact hl.unique h

/-- At height zero the shift keeps the vertical. -/
lemma fderiv_rowShift_vertical (d : ℝ) {p : Space} (hp : p 2 = 0) :
    fderiv ℝ (rowShift d) p vertical = vertical := by
  refine fderiv_rowShift_eq d p _ _ (HasDerivAt.congr_of_eventuallyEq
    (f := fun t : ℝ => rowShift d p + t • vertical) (by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add (rowShift d p)) ?_)
  filter_upwards
      [Ioo_mem_nhds (show -(1 / 4 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num)]
    with t ht
  have e1 : evenCutoff (1 / 4) (2 / 5) t = 1 :=
    evenCutoff_of_abs_le (by norm_num) (by norm_num) (abs_lt.2 ht).le
  have e0 : evenCutoff (1 / 4) (2 / 5) 0 = 1 :=
    evenCutoff_of_abs_le (by norm_num) (by norm_num) (by norm_num)
  ext i
  fin_cases i <;> simp [rowShift, vertical, hp, e1, e0, -one_div]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M} {φ : Space → M}
  {C : Set (TangentBundle I M)} {L : FramedLink I M}

/-- The shifted chart is positive. -/
lemma isPositiveEmbedding_comp_rowShift (hφ : IsPositiveEmbedding o φ) (hd : |d| ≤ 1 / 16) :
    IsPositiveEmbedding o (φ ∘ rowShift d) := by
  refine hφ.comp_of_det_pos (contDiff_rowShift d) (fun p q h => ?_) fun p => ?_
  · have h1 : p 1 = q 1 := by simpa [rowShift] using congrArg (fun v : Space => v 1) h
    have h2 : p 2 = q 2 := by simpa [rowShift] using congrArg (fun v : Space => v 2) h
    have hmono : StrictMono fun u => u + d * evenCutoff (1 / 4) (2 / 5) (p 2) * shiftWeight u :=
      strictMono_of_deriv_pos fun u => by
        obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_shift (abs_shift_le hd (p 2)) u
        exact hD'.deriv.symm ▸ hD
    have h0 : p 0 = q 0 := hmono.injective <| by
      simpa [rowShift, h2] using congrArg (fun v : Space => v 0) h
    ext i
    fin_cases i <;> assumption
  · obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_shift (abs_shift_le hd (p 2)) (p 0)
    have hd1 : ∀ c : ℝ, HasDerivAt (fun t : ℝ => c + t) 1 0 := fun c => by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add c
    have e0 : fderiv ℝ (rowShift d) p (EuclideanSpace.single 0 1) = !₂[D, 0, 0] := by
      refine fderiv_rowShift_eq d p _ _ (LineKink.hasDerivAt_of_coords fun i => ?_)
      fin_cases i
      · simpa [rowShift, comp_def] using hD'.comp_of_eq (0 : ℝ) (hd1 (p 0)) (by simp)
      · simpa [rowShift] using hasDerivAt_const (0 : ℝ) (p 1)
      · simpa [rowShift] using hasDerivAt_const (0 : ℝ) (p 2)
    have e1 : fderiv ℝ (rowShift d) p (EuclideanSpace.single 1 1) = !₂[0, 1, 0] := by
      refine fderiv_rowShift_eq d p _ _ (LineKink.hasDerivAt_of_coords fun i => ?_)
      fin_cases i
      · simpa [rowShift] using hasDerivAt_const (0 : ℝ) (rowShift d p 0)
      · simpa [rowShift] using hd1 (p 1)
      · simpa [rowShift] using hasDerivAt_const (0 : ℝ) (p 2)
    have e2 : ∃ c, fderiv ℝ (rowShift d) p (EuclideanSpace.single 2 1) = !₂[c, 0, 1] := by
      refine ⟨d * deriv (evenCutoff (1 / 4) (2 / 5)) (p 2) * shiftWeight (p 0),
        fderiv_rowShift_eq d p _ _ (LineKink.hasDerivAt_of_coords fun i => ?_)⟩
      fin_cases i
      · have h := (((contDiff_evenCutoff (1 / 4) (2 / 5)).differentiable (by simp))
          (p 2)).hasDerivAt.comp_of_eq (0 : ℝ) (hd1 (p 2)) (by simp)
        simpa [rowShift, comp_def] using ((h.const_mul d).mul_const (shiftWeight (p 0))).const_add
          (p 0)
      · simpa [rowShift] using hasDerivAt_const (0 : ℝ) (p 1)
      · simpa [rowShift] using hd1 (p 2)
    obtain ⟨c, e2⟩ := e2
    simp [Matrix.det_fin_three, e0, e1, e2, hD]

/-- As the shift takes the box onto itself, what is held in the shifted chart is held in the box
shifted. -/
lemma holdsInBox_comp_rowShift_iff (hφ : IsPositiveEmbedding o φ) (hd : |d| ≤ 1 / 16)
    {Q : Set (Space × Space)} :
    HoldsInBox (φ ∘ rowShift d) C Q L ↔ HoldsInBox φ C (chartPush (rowShift d) Q) L := by
  have hin : inBox (chartPush (rowShift d) Q) = chartPush (rowShift d) Q :=
    subset_antisymm (fun q hq => hq.1) fun q hq =>
      ⟨hq, (image_rowShift_modelBox hd).subset (fst_mem_of_mem_chartPush hq)⟩
  rw [HoldsInBox, HoldsInBox, image_comp, image_rowShift_modelBox hd, hin,
    image_framed_comp_chart hφ.2.1 (contDiff_rowShift d)]

/-- Shifted flat points are flat, at the shifted places. -/
lemma chartPush_rowShift_planarLift (d : ℝ) (S : Set (ℝ × ℝ)) :
    chartPush (rowShift d) (planarLift S) =
      planarLift (shiftPlane d '' {p ∈ S | |p.1| < 1 ∧ |p.2| < 1}) := by
  have he : evenCutoff (1 / 4) (2 / 5) 0 = 1 :=
    evenCutoff_of_abs_le (by norm_num) (by norm_num) (by norm_num)
  rw [chartPush, inBox_planarLift]
  ext q
  constructor
  · rintro ⟨p, ⟨hS, h2, hv⟩, rfl⟩
    refine ⟨⟨_, hS, ?_⟩, h2, ?_⟩
    · simp [shiftPlane, rowShift, h2, he, -one_div]
    · show fderiv ℝ (rowShift d) p.1 p.2 = vertical
      rw [hv, fderiv_rowShift_vertical d h2]
  · rintro ⟨⟨p, hS, e⟩, h2, hv⟩
    refine ⟨((!₂[p.1, p.2, 0] : Space), vertical), ⟨hS, rfl, rfl⟩, Prod.ext ?_ ?_⟩
    · obtain ⟨a0, a1⟩ := Prod.ext_iff.1 e
      simp only [shiftPlane] at a0 a1
      ext i
      fin_cases i <;> simp [rowShift, he, a0, a1, h2, -one_div]
    · show fderiv ℝ (rowShift d) _ vertical = q.2
      rw [fderiv_rowShift_vertical d rfl, hv]

/-- The shift fixes the loops. -/
lemma chartPush_rowShift_meridianAt (d : ℝ) (t : ℝ) :
    chartPush (rowShift d) (meridianAt t) = inBox (meridianAt t) := by
  refine (image_congr fun q hq => ?_).trans (image_id _)
  obtain ⟨hr, -, -⟩ := axisRadiusSq_of_mem_meridianAt hq.1
  have hev : rowShift d =ᶠ[𝓝 q.1] id := by
    by_cases h : 61 / 100 ≤ |q.1 0|
    · filter_upwards [(isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs)).mem_nhds
        (show (3 / 5 : ℝ) < |q.1 0| by linarith)] with p hp
      exact rowShift_eq_self (.inl hp.le)
    · have hz : (2 / 5 : ℝ) < |q.1 2| := by
        rw [axisRadiusSq] at hr
        nlinarith [sq_abs (q.1 0), sq_abs (q.1 2), abs_nonneg (q.1 0), abs_nonneg (q.1 2),
          not_le.1 h]
      filter_upwards [(isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs)).mem_nhds hz] with p hp
      exact rowShift_eq_self (.inr hp.le)
  exact Prod.ext hev.self_of_nhds (by
    show fderiv ℝ (rowShift d) q.1 q.2 = q.2
    rw [hev.fderiv_eq, fderiv_id]
    rfl)

/-- A looped row at shifted positions is, in the shifted chart, the looped row. -/
theorem holdsInBox_rowShift_loopedRow (hφ : IsPositiveEmbedding o φ) (hd : |d| ≤ 1 / 16) {n : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1 / 4) (τ : Finset ℝ) :
    HoldsInBox (φ ∘ rowShift d) C (loopedRow x τ) L ↔
      HoldsInBox φ C (loopedRow (fun i => x i + d) τ) L := by
  have hw : ∀ i, shiftWeight (x i) = 1 := fun i =>
    evenCutoff_of_abs_le (by norm_num) (by norm_num) (hx i)
  have key : inBox (chartPush (rowShift d) (loopedRow x τ)) =
      inBox (loopedRow (fun i => x i + d) τ) := by
    rw [loopedRow_eq, loopedRow_eq, chartPush_union, inBox_union, inBox_union,
      chartPush_rowShift_planarLift]
    refine congrArg₂ (· ∪ ·) (inBox_planarLift_congr fun p h0 h1 => ?_) ?_
    · constructor
      · rintro ⟨q, ⟨⟨i, hi⟩, -⟩, rfl⟩
        refine ⟨i, ?_⟩
        simp [shiftPlane, hi, hw]
      · rintro ⟨i, hi⟩
        refine ⟨(x i, p.2), ⟨⟨i, rfl⟩, (hx i).trans_lt (by norm_num), h1⟩, ?_⟩
        exact Prod.ext (by simp [shiftPlane, hw, hi]) rfl
    · ext q
      simp only [inBox, chartPush, mem_ofPred_eq, mem_iUnion, exists_prop, mem_image]
      constructor
      · rintro ⟨⟨p, ⟨⟨t, ht, hp⟩, hb⟩, rfl⟩, hq⟩
        have := (chartPush_rowShift_meridianAt d t).subset ⟨p, ⟨hp, hb⟩, rfl⟩
        exact ⟨⟨t, ht, this.1⟩, hq⟩
      · rintro ⟨⟨t, ht, hq⟩, hb⟩
        obtain ⟨p, hp, e⟩ := (chartPush_rowShift_meridianAt d t).superset ⟨hq, hb⟩
        exact ⟨⟨p, ⟨⟨t, ht, hp.1⟩, hp.2⟩, e⟩, hb⟩
  rw [holdsInBox_comp_rowShift_iff hφ hd]
  exact ⟨fun h => h.congr key, fun h => h.congr key.symm⟩

/-- Flat points held in the shifted chart are held in the box at the shifted places. -/
theorem HoldsInBox.of_rowShift_planarLift (hφ : IsPositiveEmbedding o φ) (hd : |d| ≤ 1 / 16)
    {S : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, |p.1| < 1)
    (h : HoldsInBox (φ ∘ rowShift d) C (planarLift S) L) :
    HoldsInBox φ C (planarLift (shiftPlane d '' S)) L := by
  refine ((holdsInBox_comp_rowShift_iff hφ hd).1 h).congr ?_
  rw [chartPush_rowShift_planarLift]
  refine inBox_planarLift_congr fun p _ h1 => ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact mem_image_of_mem _ hq.1
  · rintro ⟨q, hq, rfl⟩
    exact mem_image_of_mem _ ⟨hq, hS q hq, h1⟩

/-- The shifted plane keeps flat points near the axis. -/
lemma abs_shiftPlane_le (hd : |d| ≤ 1 / 16) (p : ℝ × ℝ) :
    |(shiftPlane d p).1| ≤ |p.1| + 1 / 16 := by
  obtain ⟨h0, h1⟩ := evenCutoff_mem (1 / 4) (3 / 5) p.1
  refine (abs_add_le _ _).trans ?_
  gcongr
  rw [abs_mul, shiftWeight, abs_of_nonneg h0]
  exact (mul_le_of_le_one_right (abs_nonneg d) h1).trans hd

/-- A shifted tangle realises the same matching between the shifted ends. -/
theorem _root_.Canon.Skein.IsPlanarTangle.image_shiftPlane {m n : ℕ} {x : Fin m → ℝ}
    {y : Fin n → ℝ} {a b : ℝ} {S : Set (ℝ × ℝ)} {D : PlanarMatching m n} {c : ℕ}
    (h : IsPlanarTangle x y a b S D c) (hd : |d| ≤ 1 / 16) (hx : ∀ i, |x i| ≤ 1 / 4)
    (hy : ∀ j, |y j| ≤ 1 / 4) :
    IsPlanarTangle (fun i => x i + d) (fun j => y j + d) a b (shiftPlane d '' S) D c := by
  have hw : ∀ u : ℝ, |u| ≤ 1 / 4 → u + d * shiftWeight u = u + d := fun u hu => by
    rw [shiftWeight, evenCutoff_of_abs_le (by norm_num) (by norm_num) hu, mul_one]
  have hmono : StrictMono fun u => u + d * shiftWeight u := strictMono_of_deriv_pos fun u => by
    obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_shift hd u
    exact hD'.deriv.symm ▸ hD
  refine h.image ?_ (fun p q e => ?_) (fun i => ?_) (fun j => ?_)
    fun p hp => ⟨hp, fun e => e, fun e => e⟩
  · exact ((continuous_fst.add (continuous_const.mul
      ((contDiff_evenCutoff _ _).continuous.comp continuous_fst))).prodMk continuous_snd)
  · obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
    exact Prod.ext (hmono.injective e0) e1
  · exact Prod.ext (hw _ (hx i)) rfl
  · exact Prod.ext (hw _ (hy j)) rfl

end Canon.Skein.Encircling

end
