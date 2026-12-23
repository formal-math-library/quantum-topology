import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.Landing
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SlidDiagram
import Canon.Other.Proofs.Lemmas.Skein.Splitting.BandSides

/-!
# The slide undone up to the boundary

The inverse of the slide has a limit at every point of the boundary: on each closed interval of
landing places it is the marked point, and elsewhere the point that the limit of the slide carries
there. So it extends to a continuous self map of the surface which collapses these intervals and
is injective off them.

## Main definitions

* `Canon.MarkedSurface.ShiftBoxes.collapse`: the extension.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.continuous_collapse`
* `Canon.MarkedSurface.ShiftBoxes.collapse_eq_marked_iff`
* `Canon.MarkedSurface.ShiftBoxes.eq_of_collapse_eq`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace Canon.Skein.Shift

/-- The least limit of the shift of directions. -/
def shiftLow : ℝ := 1 / 10 - π / 40

/-- The greatest limit of the shift of directions. -/
def shiftHigh : ℝ := 1 / 10 + π / 40

lemma shiftLow_pos : 0 < shiftLow := by
  have := Real.pi_lt_four
  simp only [shiftLow]
  linarith

lemma shiftHigh_le : shiftHigh ≤ 1 / 5 := by
  have := Real.pi_le_four
  simp only [shiftHigh]
  linarith

lemma shiftLow_lt_shiftHigh : shiftLow < shiftHigh := by
  have := Real.pi_pos
  simp only [shiftLow, shiftHigh]
  linarith

lemma shiftAngle_mem_Ioo (r : ℝ) : shiftAngle r ∈ Ioo shiftLow shiftHigh := by
  have h := Real.arctan_mem_Ioo r
  simp only [shiftAngle, shiftLow, shiftHigh]
  constructor <;> linarith [h.1, h.2]

/-- The limit of the sheared height on the edge, above and below the origin. -/
def edgeShift (c y : ℝ) : ℝ := y + edgeBump y * c

lemma continuous_edgeShift (c : ℝ) : Continuous (edgeShift c) :=
  continuous_id.add (contDiff_edgeBump.continuous.mul continuous_const)

lemma edgeShift_strictMono {c : ℝ} (h₀ : 0 ≤ c) (h₁ : c ≤ 1 / 5) : StrictMono (edgeShift c) := by
  refine strictMono_of_deriv_pos fun y => ?_
  show 0 < deriv (fun y => y + edgeBump y * c) y
  rw [((hasDerivAt_id' y).fun_add
    ((contDiff_edgeBump.differentiable (by simp) y).hasDerivAt.mul_const c)).deriv]
  obtain ⟨h4, -⟩ := abs_le.1 (abs_deriv_edgeBump_le y)
  nlinarith

@[simp] lemma edgeShift_zero (c : ℝ) : edgeShift c 0 = c := by
  simp [edgeShift, edgeBump_eq_one]

lemma edgeShift_eq_self (c : ℝ) {y : ℝ} (hy : 2 ≤ |y|) : edgeShift c y = y := by
  simp [edgeShift, edgeBump_eq_zero hy]

lemma exists_edgeShift_eq (c v : ℝ) : ∃ y, edgeShift c y = v := by
  set M := max 2 |v|
  have hM : (2 : ℝ) ≤ M := le_max_left _ _
  obtain ⟨h1, h2⟩ := abs_le.1 (le_max_right (2 : ℝ) |v|)
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc (show -M ≤ M by linarith)
    (continuous_edgeShift c).continuousOn
    (show v ∈ Icc (edgeShift c (-M)) (edgeShift c M) by
      rw [edgeShift_eq_self c (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hM),
        edgeShift_eq_self c (by rw [abs_of_nonneg (by linarith)]; exact hM)]
      exact ⟨h1, h2⟩)
  exact ⟨y, hy⟩

/-- Off the origin the shear extends to the edge. -/
lemma tendsto_shiftPlane_edge {y : ℝ} (hy : y ≠ 0) :
    Tendsto shiftPlane (𝓝[{v | 0 < v 0}] !₂[0, y])
      (𝓝 !₂[0, edgeShift (if 0 < y then shiftHigh else shiftLow) y]) := by
  set l := 𝓝[{v : EuclideanSpace ℝ (Fin 2) | 0 < v 0}] !₂[0, y]
  have hp : ∀ i, Tendsto (fun v : EuclideanSpace ℝ (Fin 2) => v i) l
      (𝓝 ((!₂[0, y] : EuclideanSpace ℝ (Fin 2)) i)) := fun i =>
    ((PiLp.continuous_apply 2 _ i).tendsto _).mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun v : EuclideanSpace ℝ (Fin 2) => v 0) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hp 0, eventually_mem_nhdsWithin⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp hx
  have hA : Tendsto (fun v : EuclideanSpace ℝ (Fin 2) => shiftAngle (v 1 / v 0)) l
      (𝓝 (if 0 < y then shiftHigh else shiftLow)) := by
    have hy' : Tendsto (fun v : EuclideanSpace ℝ (Fin 2) => v 1) l (𝓝 y) := by simpa using hp 1
    simp only [shiftAngle, div_eq_mul_inv]
    split_ifs with h
    · have := (((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (hy'.pos_mul_atTop h hinv)).mul_const (20 : ℝ)⁻¹).const_add (1 * (10 : ℝ)⁻¹)
      rw [show shiftHigh = 1 * (10 : ℝ)⁻¹ + π / 2 * (20 : ℝ)⁻¹ by simp only [shiftHigh]; ring]
      exact this
    · have := (((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        (hy'.neg_mul_atTop (lt_of_le_of_ne (not_lt.1 h) hy) hinv)).mul_const (20 : ℝ)⁻¹).const_add
        (1 * (10 : ℝ)⁻¹)
      rw [show shiftLow = 1 * (10 : ℝ)⁻¹ + -(π / 2) * (20 : ℝ)⁻¹ by simp only [shiftLow]; ring]
      exact this
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
  fin_cases i
  · simpa using hp 0
  · have hB : ∀ i, Tendsto (fun v : EuclideanSpace ℝ (Fin 2) => edgeBump (v i)) l
        (𝓝 (edgeBump ((!₂[0, y] : EuclideanSpace ℝ (Fin 2)) i))) := fun i =>
      (contDiff_edgeBump.continuous.tendsto _).comp (hp i)
    simpa [shiftHeight, edgeShift, edgeBump_eq_one] using (hp 1).add (((hB 0).mul (hB 1)).mul hA)

/-- The inverse of the shear extends to the edge: the interval between the two limits goes to the
origin, and what is below it to below the origin. -/
theorem exists_tendsto_invFunOn_shiftPlane (v : ℝ) : ∃ w : ℝ,
    Tendsto (invFunOn shiftPlane {u | 0 < u 0}) (𝓝[{u | 0 < u 0}] !₂[0, v]) (𝓝 !₂[0, w]) ∧
      (2 < |w| → w = v) ∧ (w = 0 ↔ v ∈ Icc shiftLow shiftHigh) ∧ (v < shiftLow → w < 0) := by
  have hlo := edgeShift_strictMono shiftLow_pos.le
    (shiftLow_lt_shiftHigh.le.trans shiftHigh_le)
  have hhi := edgeShift_strictMono (shiftLow_pos.trans shiftLow_lt_shiftHigh).le shiftHigh_le
  obtain ⟨a, ha⟩ := exists_edgeShift_eq shiftLow v
  obtain ⟨b, hb⟩ := exists_edgeShift_eq shiftHigh v
  obtain ⟨w, hw⟩ : ∃ w, (v < shiftLow ∧ w = a) ∨ (shiftHigh < v ∧ w = b) ∨
      (v ∈ Icc shiftLow shiftHigh ∧ w = 0) := by
    rcases lt_or_ge v shiftLow with h | h
    · exact ⟨a, .inl ⟨h, rfl⟩⟩
    rcases lt_or_ge shiftHigh v with h' | h'
    exacts [⟨b, .inr (.inl ⟨h', rfl⟩)⟩, ⟨0, .inr (.inr ⟨⟨h, h'⟩, rfl⟩)⟩]
  have ha0 : v < shiftLow → a < 0 := fun h =>
    hlo.lt_iff_lt.1 (by rw [ha, edgeShift_zero]; exact h)
  have hb0 : shiftHigh < v → 0 < b := fun h =>
    hhi.lt_iff_lt.1 (by rw [hb, edgeShift_zero]; exact h)
  -- the limit of the heights over a point off the origin lies on the same side
  have hside : ∀ y, y ≠ 0 → (y < w → edgeShift (if 0 < y then shiftHigh else shiftLow) y < v) ∧
      (w < y → v < edgeShift (if 0 < y then shiftHigh else shiftLow) y) := by
    intro y hy
    rcases hy.lt_or_gt with h | h
    · rw [if_neg h.not_gt]
      have h0 := (hlo h).trans_eq (edgeShift_zero _)
      rcases hw with ⟨-, rfl⟩ | ⟨hv, rfl⟩ | ⟨hv, rfl⟩
      · exact ⟨fun h' => ha ▸ hlo h', fun h' => ha ▸ hlo h'⟩
      · exact ⟨fun _ => h0.trans (shiftLow_lt_shiftHigh.trans hv),
          fun h' => absurd ((hb0 hv).trans h') h.not_gt⟩
      · exact ⟨fun _ => h0.trans_le hv.1, fun h' => absurd h' h.not_gt⟩
    · rw [if_pos h]
      have h0 := (edgeShift_zero shiftHigh).symm.trans_lt (hhi h)
      rcases hw with ⟨hv, rfl⟩ | ⟨-, rfl⟩ | ⟨hv, rfl⟩
      · exact ⟨fun h' => absurd (h'.trans (ha0 hv)) h.not_gt,
          fun _ => (hv.trans shiftLow_lt_shiftHigh).trans h0⟩
      · exact ⟨fun h' => hb ▸ hhi h', fun h' => hb ▸ hhi h'⟩
      · exact ⟨fun h' => absurd h' h.not_gt, fun _ => hv.2.trans_lt h0⟩
  refine ⟨w, ?_, fun h => ?_, ⟨fun h => ?_, fun hv => ?_⟩, fun hv => ?_⟩
  · set U : Set (EuclideanSpace ℝ (Fin 2)) := {u | 0 < u 0}
    set J := invFunOn shiftPlane U
    set l := 𝓝[U] !₂[0, v]
    have hJ : ∀ᶠ u in l, J u ∈ U ∧ J u 0 = u 0 ∧ shiftHeight (u 0) (J u 1) = u 1 := by
      filter_upwards [eventually_mem_nhdsWithin] with u hu
      have h1 : shiftPlane (J u) = u := invFunOn_eq (surjOn_shiftPlane hu)
      have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h1
      have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h1
      simp only [shiftPlane_zero, shiftPlane_one] at e0 e1
      exact ⟨invFunOn_mem (surjOn_shiftPlane hu), e0, e0 ▸ e1⟩
    have hp : ∀ i, Tendsto (fun u : EuclideanSpace ℝ (Fin 2) => u i) l
        (𝓝 ((!₂[0, v] : EuclideanSpace ℝ (Fin 2)) i)) := fun i =>
      ((PiLp.continuous_apply 2 _ i).tendsto _).mono_left nhdsWithin_le_nhds
    -- the heights over a fixed point of the edge
    have hlim : ∀ y, y ≠ 0 → Tendsto (fun u : EuclideanSpace ℝ (Fin 2) => shiftHeight (u 0) y) l
        (𝓝 (edgeShift (if 0 < y then shiftHigh else shiftLow) y)) := fun y hy => by
      have hc : Tendsto (fun u : EuclideanSpace ℝ (Fin 2) =>
          (!₂[u 0, y] : EuclideanSpace ℝ (Fin 2))) l (𝓝[U] !₂[0, y]) := by
        refine tendsto_nhdsWithin_iff.2 ⟨((PiLp.continuous_toLp 2 _).tendsto _).comp
          (tendsto_pi_nhds.2 fun i => ?_), eventually_mem_nhdsWithin.mono fun u hu => by simpa [U]⟩
        fin_cases i
        · simpa using hp 0
        · simpa using tendsto_const_nhds
      simpa [Function.comp_def] using
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).tendsto _).comp
          ((tendsto_shiftPlane_edge hy).comp hc)
    have hJ1 : Tendsto (fun u => J u 1) l (𝓝 w) := by
      have hv' : Tendsto (fun u : EuclideanSpace ℝ (Fin 2) => u 1) l (𝓝 v) := by simpa using hp 1
      refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨y', hy', hne⟩ := (Ioo_infinite hy).exists_notMem_finite (finite_singleton 0)
        filter_upwards [hJ, (hlim y' hne).eventually_lt hv' ((hside y' hne).1 hy'.2),
          eventually_mem_nhdsWithin] with u hu h hU
        exact hy'.1.trans ((shiftHeight_strictMono hU).lt_iff_lt.1 (h.trans_eq hu.2.2.symm))
      · obtain ⟨y', hy', hne⟩ := (Ioo_infinite hy).exists_notMem_finite (finite_singleton 0)
        filter_upwards [hJ, hv'.eventually_lt (hlim y' hne) ((hside y' hne).2 hy'.1),
          eventually_mem_nhdsWithin] with u hu h hU
        exact ((shiftHeight_strictMono hU).lt_iff_lt.1 (hu.2.2.trans_lt h)).trans hy'.2
    have hlim' := ((PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).tendsto ![0, w]).comp
      ((tendsto_pi_nhds (f := fun u => ![J u 0, J u 1])).2 fun i => by
        fin_cases i
        · simpa using (hp 0).congr' (hJ.mono fun u hu => hu.2.1.symm)
        · simpa using hJ1)
    refine hlim'.congr fun u => ?_
    ext i
    fin_cases i <;> rfl
  · rcases hw with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact (edgeShift_eq_self _ h.le).symm.trans ha
    · exact (edgeShift_eq_self _ h.le).symm.trans hb
    · norm_num at h
  · rcases hw with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ | ⟨hv, -⟩
    exacts [absurd h (ha0 hv).ne, absurd h (hb0 hv).ne', hv]
  · rcases hw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, e⟩
    exacts [absurd hv.1 h.not_ge, absurd hv.2 h.not_ge, e]
  · rcases hw with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    exacts [ha0 hv, absurd (hv.trans shiftLow_lt_shiftHigh) h.not_gt, absurd h.1 hv.not_ge]

end Canon.Skein.Shift

namespace Canon.MarkedSurface.ShiftBoxes

open Skein Skein.Shift

variable {S : MarkedSurface} (B : ShiftBoxes S)

/-- The slide undone, extended to the boundary. -/
def collapse : S.carrier → S.carrier := extendFrom S.boundaryᶜ B.unslide

lemma dense_compl_boundary : Dense (S.boundaryᶜ : Set S.carrier) :=
  dense_interiorPoints.mono fun _ hx => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx

lemma collapse_eq_unslide {x : S.carrier} (hx : x ∉ S.boundary) :
    B.collapse x = B.unslide x :=
  extendFrom_eq (dense_compl_boundary x)
    ((B.contMDiffAt_unslide hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- In coordinates near the edge the inward half is the interior. -/
lemma tendsto_coord_nhdsWithin {p : S.marked} {x : S.carrier} (hx : x ∈ (B.box p).nbhd) :
    Tendsto (B.box p).coord (𝓝[S.boundaryᶜ] x) (𝓝[{v | 0 < v 0}] (B.box p).coord x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(((B.box p).contMDiffOn_coord.continuousOn.continuousAt
    ((B.box p).isOpen_nbhd.mem_nhds hx))).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds ((B.box p).isOpen_nbhd.mem_nhds hx)] with z hz hzn
  exact B.coord_pos hzn hz

lemma coord_eq_of_mem_boundary {p : S.marked} {x : S.carrier} (hx : x ∈ (B.box p).nbhd)
    (hb : x ∈ S.boundary) : (B.box p).coord x = !₂[0, (B.box p).coord x 1] := by
  ext i
  fin_cases i
  · simpa using ((B.box p).coord_zero_iff x hx).2 hb
  · simp

/-- The extension at a point of the boundary in a box. -/
lemma exists_tendsto_unslide_of_mem {p : S.marked} {x : S.carrier} (hx : x ∈ (B.box p).nbhd)
    (hb : x ∈ S.boundary) : ∃ w : ℝ, !₂[0, w] ∈ (B.box p).coord '' (B.box p).nbhd ∧
      Tendsto B.unslide (𝓝[S.boundaryᶜ] x) (𝓝 ((B.box p).point !₂[0, w])) ∧
      (w = 0 ↔ (B.box p).coord x 1 ∈ Icc shiftLow shiftHigh) ∧
      ((B.box p).coord x 1 < shiftLow → w < 0) ∧ (2 < |w| → w = (B.box p).coord x 1) := by
  set K := B.box p
  have e := B.coord_eq_of_mem_boundary hx hb
  obtain ⟨w, hw, h2, h0, hneg⟩ := exists_tendsto_invFunOn_shiftPlane (K.coord x 1)
  have hwm : !₂[0, w] ∈ K.coord '' K.nbhd := by
    rcases le_or_gt |w| 2 with h | h
    · exact K.mem_image _ (by simp) fun i => by fin_cases i <;> simp [h]
    · rw [h2 h, ← e]
      exact mem_image_of_mem _ hx
  refine ⟨w, hwm, ?_, h0, hneg, h2⟩
  set J := invFunOn shiftPlane {u : EuclideanSpace ℝ (Fin 2) | 0 < u 0}
  have hev : ∀ᶠ z in 𝓝[S.boundaryᶜ] x,
      J (K.coord z) ∈ K.coord '' K.nbhd ∧ B.unslide z = K.point (J (K.coord z)) := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (K.isOpen_nbhd.mem_nhds hx)] with z hzb hz
    have hv : 0 < K.coord z 0 := B.coord_pos hz hzb
    have hJv : 0 < J (K.coord z) 0 := invFunOn_mem (surjOn_shiftPlane hv)
    have hJe : shiftPlane (J (K.coord z)) = K.coord z := invFunOn_eq (surjOn_shiftPlane hv)
    obtain ⟨y, hy, hye⟩ : J (K.coord z) ∈ K.coord '' K.nbhd := by
      by_cases hq : ∀ i, |J (K.coord z) i| < 2
      · exact K.mem_image _ hJv.le fun i => (hq i).le
      · push Not at hq
        rw [shiftPlane_eq_self hq] at hJe
        rw [hJe]
        exact mem_image_of_mem _ hz
    have hyb : y ∉ S.boundary := fun h => hJv.ne' (hye ▸ (K.coord_zero_iff y hy).2 h)
    refine ⟨⟨y, hy, hye⟩, ?_⟩
    rw [← hye, K.point_coord y hy]
    exact B.unslide_eq_of_slide_eq hyb (by rw [B.slide_eq hy hyb, hye, hJe, K.point_coord z hz])
  refine Tendsto.congr' (hev.mono fun z hz => hz.2.symm) ?_
  refine (K.contMDiffOn_point.continuousOn _ hwm).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hw.comp (e ▸ B.tendsto_coord_nhdsWithin hx), hev.mono fun z hz => hz.1⟩)

/-- A point fixed by the slide with a neighbourhood is fixed by the slide undone. -/
lemma tendsto_unslide_of_eventually {x : S.carrier} (h : B.slide =ᶠ[𝓝 x] id) :
    Tendsto B.unslide (𝓝[S.boundaryᶜ] x) (𝓝 x) := by
  refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds h, eventually_mem_nhdsWithin] with z hz hzb
  exact (B.unslide_eq_of_slide_eq hzb hz).symm

theorem continuous_collapse : Continuous B.collapse := by
  refine continuous_extendFrom dense_compl_boundary fun x => ?_
  by_cases hb : x ∈ S.boundary
  · rcases B.exists_box_or_eventually_eq x with ⟨p, hp⟩ | h
    · obtain ⟨w, -, hw, -⟩ := B.exists_tendsto_unslide_of_mem hp hb
      exact ⟨_, hw⟩
    · exact ⟨_, B.tendsto_unslide_of_eventually h⟩
  · exact ⟨_, (B.contMDiffAt_unslide hb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- The collapse at a point of the boundary in a box. -/
lemma exists_collapse_eq_of_mem {p : S.marked} {x : S.carrier} (hx : x ∈ (B.box p).nbhd)
    (hb : x ∈ S.boundary) : ∃ w : ℝ, !₂[0, w] ∈ (B.box p).coord '' (B.box p).nbhd ∧
      B.collapse x = (B.box p).point !₂[0, w] ∧
      (w = 0 ↔ (B.box p).coord x 1 ∈ Icc shiftLow shiftHigh) ∧
      ((B.box p).coord x 1 < shiftLow → w < 0) ∧ (2 < |w| → w = (B.box p).coord x 1) :=
  let ⟨w, hm, ht, h⟩ := B.exists_tendsto_unslide_of_mem hx hb
  ⟨w, hm, extendFrom_eq (dense_compl_boundary x) ht, h⟩

/-- Outside the boxes the collapse fixes the boundary. -/
lemma collapse_eq_self_of_eventually {x : S.carrier} (h : B.slide =ᶠ[𝓝 x] id) :
    B.collapse x = x :=
  extendFrom_eq (dense_compl_boundary x) (B.tendsto_unslide_of_eventually h)

/-- The boundary stays in the boundary. -/
theorem collapse_mem_boundary {x : S.carrier} (hb : x ∈ S.boundary) :
    B.collapse x ∈ S.boundary := by
  rcases B.exists_box_or_eventually_eq x with ⟨p, hp⟩ | h
  · obtain ⟨w, hm, e, -⟩ := B.exists_collapse_eq_of_mem hp hb
    obtain ⟨hn, hc⟩ := (B.box p).point_mem hm
    rw [e]
    exact ((B.box p).coord_zero_iff _ hn).1 (by simp [hc])
  · rwa [B.collapse_eq_self_of_eventually h]

/-- Exactly the closed interval of landing places before a marked point collapses to it. -/
theorem collapse_eq_marked_iff {x : S.carrier} (hb : x ∈ S.boundary) (q : S.marked) :
    B.collapse x = q ↔ x ∈ B.tailPath q '' Icc shiftLow shiftHigh := by
  constructor
  · intro e
    obtain ⟨p, hp⟩ : ∃ p, x ∈ (B.box p).nbhd := by
      by_contra hn
      rw [B.collapse_eq_self_of_eventually ((B.exists_box_or_eventually_eq x).resolve_left hn)] at e
      exact hn ⟨q, e ▸ (B.box q).mem_nbhd⟩
    obtain ⟨w, hm, ew, h0, -, -⟩ := B.exists_collapse_eq_of_mem hp hb
    obtain ⟨hn, hc⟩ := (B.box p).point_mem hm
    rw [← ew, e] at hn hc
    obtain rfl : q = p := B.eq_of_mem_nbhd (B.box q).mem_nbhd hn
    rw [(B.box q).coord_self] at hc
    refine ⟨_, h0.1 (by simpa using (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hc).symm),
      ?_⟩
    rw [tailPath, ← B.coord_eq_of_mem_boundary hp hb, (B.box q).point_coord x hp]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hn, hc⟩ := B.tailPath_mem q (y := y)
      ⟨shiftLow_pos.le.trans hy.1, hy.2.trans (shiftHigh_le.trans (by norm_num))⟩
    obtain ⟨w, -, ew, h0, -, -⟩ := B.exists_collapse_eq_of_mem hn hb
    rw [ew, h0.2 (by simpa [hc] using hy)]
    exact B.tailPath_zero q

/-- At a marked point the collapse is a place beyond it. -/
theorem exists_collapse_marked (q : S.marked) :
    ∃ y ∈ Ico (-2 : ℝ) 0, B.collapse q = B.tailPath q y := by
  obtain ⟨w, -, e, -, hneg, h2⟩ :=
    B.exists_collapse_eq_of_mem (B.box q).mem_nbhd (B.mem_boundary q.2)
  rw [(B.box q).coord_self] at hneg h2
  have hw : w < 0 := hneg (by simpa using shiftLow_pos)
  refine ⟨w, ⟨le_of_not_gt fun h => hw.ne ?_, hw⟩, e⟩
  simpa using h2 (by rw [abs_of_neg hw]; linarith)

/-- Off the collapsed intervals the collapse is injective on the boundary. -/
theorem eq_of_collapse_eq {x x' : S.carrier} (hb : x ∈ S.boundary) (hb' : x' ∈ S.boundary)
    (hm : B.collapse x ∉ S.marked) (e : B.collapse x = B.collapse x') : x = x' := by
  set y := B.collapse x with hy
  obtain ⟨L, hL⟩ : ∃ L, Tendsto B.slide (𝓝[S.boundaryᶜ] y) (𝓝 L) := by
    rcases B.exists_box_or_eventually_eq y with ⟨p, hp⟩ | h
    · set K := B.box p
      have hc := B.coord_eq_of_mem_boundary hp (B.collapse_mem_boundary hb)
      have h0 : K.coord y 1 ≠ 0 := fun h => hm <| by
        rw [← K.point_coord y hp, hc, h]
        show B.tailPath p 0 ∈ _
        rw [B.tailPath_zero]
        exact p.2
      set c := if 0 < K.coord y 1 then shiftHigh else shiftLow
      have hin : !₂[0, edgeShift c (K.coord y 1)] ∈ K.coord '' K.nbhd := by
        rcases lt_or_ge |K.coord y 1| 2 with h | h
        · have hc' : 0 ≤ c ∧ c ≤ 1 / 5 := by
            simp only [c]
            split_ifs
            exacts [⟨(shiftLow_pos.trans shiftLow_lt_shiftHigh).le, shiftHigh_le⟩,
              ⟨shiftLow_pos.le, shiftLow_lt_shiftHigh.le.trans shiftHigh_le⟩]
          have hmono := edgeShift_strictMono hc'.1 hc'.2
          have h1 := hmono (abs_lt.1 h).1
          have h2 := hmono (abs_lt.1 h).2
          rw [edgeShift_eq_self c (y := -2) (by norm_num)] at h1
          rw [edgeShift_eq_self c (y := 2) (by norm_num)] at h2
          refine K.mem_image _ (by simp) fun i => ?_
          fin_cases i
          · simp
          · simpa [abs_le] using ⟨h1.le, h2.le⟩
        · rw [edgeShift_eq_self c h, ← hc]
          exact mem_image_of_mem _ hp
      refine ⟨K.point !₂[0, edgeShift c (K.coord y 1)], Tendsto.congr' ?_
        ((K.contMDiffOn_point.continuousOn _ hin).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨(tendsto_shiftPlane_edge h0).comp (hc ▸ B.tendsto_coord_nhdsWithin hp), ?_⟩))⟩
      · filter_upwards [eventually_mem_nhdsWithin,
          nhdsWithin_le_nhds (K.isOpen_nbhd.mem_nhds hp)] with z hz hzn
        exact (B.slide_eq hzn hz).symm
      · filter_upwards [eventually_mem_nhdsWithin,
          nhdsWithin_le_nhds (K.isOpen_nbhd.mem_nhds hp)] with z hz hzn
        exact B.shiftPlane_mem_image hzn hz
    · exact ⟨y, (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (nhdsWithin_le_nhds h.symm)⟩
  have key : ∀ z ∈ S.boundary, B.collapse z = y → z = L := fun z _ hzy => by
    have : (𝓝[S.boundaryᶜ] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (dense_compl_boundary z)
    have h1 : Tendsto B.unslide (𝓝[S.boundaryᶜ] z) (𝓝[S.boundaryᶜ] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw =>
        B.unslide_notMem_boundary hw⟩
      rw [← hzy]
      exact (B.continuous_collapse.tendsto z).mono_left nhdsWithin_le_nhds |>.congr'
        (eventually_mem_nhdsWithin.mono fun w hw => B.collapse_eq_unslide hw)
    refine tendsto_nhds_unique ?_ (hL.comp h1)
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun w hw => (B.slide_unslide hw).symm)
  exact (key x hb rfl).trans (key x' hb' e.symm).symm

end Canon.MarkedSurface.ShiftBoxes

end
