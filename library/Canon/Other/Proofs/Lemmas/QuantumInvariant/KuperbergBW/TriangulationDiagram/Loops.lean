import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Atlas
import Canon.Other.Proofs.Skein.Curves

/-!
# Loops along the sides of quarters

A loop on the middle level runs from crossing to crossing along one side of each quarter, through
the middles of the sides of triangles or of edges. In the chart at each corner that it passes it is
a straight segment run at constant speed, so it is a smooth simple closed curve.

## Main definitions

* `Loop T κ`: the flags of the quarters along a loop;
* `Loop.curve`: its simple closed curve, with the crossing of index `z` at time `z / length`.

## Main results

* `Loop.range_curve`: the points of the curve;
* `Loop.velocity_curve`: the velocity at a crossing.
-/

noncomputable section

open Set Function Filter Metric
open scoped Topology Manifold ContDiff

namespace Canon.Kuperberg.TriangulationDiagram

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V} {κ : Corner}

/-- The point at the given share of the way from the crossing to a corner. -/
def axisPoint (κ : Corner) (t : ℝ) : box :=
  ⟨(projIcc (0 : ℝ) 1 zero_le_one t : ℝ) • κ.point, by
    obtain ⟨⟨a, b⟩, c, d⟩ := mem_prod.1 κ.point_mem
    obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one t).2
    exact mk_mem_prod ⟨mul_nonneg h0 a, mul_le_one₀ h1 a b⟩ ⟨mul_nonneg h0 c, mul_le_one₀ h1 c d⟩⟩

theorem axisPoint_val (κ : Corner) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (axisPoint κ t).1 = t • κ.point := by
  simp only [axisPoint, projIcc_of_mem _ ht]

theorem axisPoint_zero (κ : Corner) :
    axisPoint κ 0 = ⟨Corner.crossing.point, Corner.crossing.point_mem⟩ :=
  Subtype.ext ((axisPoint_val κ (by norm_num)).trans (zero_smul ℝ _))

theorem axisPoint_one (κ : Corner) : axisPoint κ 1 = ⟨κ.point, κ.point_mem⟩ :=
  Subtype.ext (by simp [axisPoint_val])

/-- The flags of the quarters along a loop: after the crossing of index `z` it runs in `fore z` to
a corner of kind `κ`, and from there in `back (z + 1)` to the next crossing. -/
structure Loop (T : OrientedSingularManifold V) (κ : Corner) where
  /-- The number of crossings. -/
  length : ℕ
  /-- The quarter after a crossing. -/
  fore : ℤ → Flag T
  /-- The quarter before a crossing. -/
  back : ℤ → Flag T
  length_pos : 0 < length
  isSide : κ = .lowerSide ∨ κ = .upperSide
  periodic_fore : Periodic fore length
  periodic_back : Periodic back length
  meet_crossing : ∀ z, cornerPointOf (fore z) .crossing = cornerPointOf (back z) .crossing
  meet_side : ∀ z, cornerPointOf (fore z) κ = cornerPointOf (back (z + 1)) κ
  /-- The quarters are distinct in one period. -/
  injective : ∀ z z' (b b' : Bool),
    surfacePoint (bif b then fore z else back z) (axisPoint κ 2⁻¹) =
      surfacePoint (bif b' then fore z' else back z') (axisPoint κ 2⁻¹) →
    b = b' ∧ (length : ℤ) ∣ z' - z

/-- At a side or a crossing a straight line from the corner along a side of the square is read as a
straight line. -/
theorem exists_arm {i : ChartIndex T} {F : Flag T} (hc : i.1 ≠ .centre)
    (hP : cornerPointOf F i.1 = i.2.1) :
    ∃ α : ℂ, (α = 1 ∨ α = -1) ∧ ∀ (d : ℝ × ℝ) (t : ℝ) (q : box), q.1 = i.1.point + t • d →
      ‖foldPoint i.1 q.1‖ < 1 →
        cornerChart i (surfacePoint F q) = t • (α * (i.1.turn * zCoord (flagSign F) d)) := by
  obtain ⟨α, -, hα, H⟩ := exists_cornerChart_eq hP
  refine ⟨α, hα hc, fun d t q hq hn => ?_⟩
  rw [H q hn, germ, show i.1.exponent = 1 by cases h : i.1 <;> simp [h, Corner.exponent] at hc ⊢,
    Complex.ofReal_one, Complex.cpow_one, hq, cornerCoord]
  rcases Int.units_eq_one_or (flagSign F) with e | e <;> rw [e] <;> apply Complex.ext <;>
    simp [zCoord] <;> ring

/-- Two arms from one corner along the same side line lie opposite in its chart. -/
theorem arm_eq_neg {i : ChartIndex T} {F F' : Flag T} {q q' : box} {A A' u : ℂ}
    (hA : A = u ∨ A = -u) (hA' : A' = u ∨ A' = -u) (hq : surfacePoint F q ∈ cornerDomain i)
    (hq' : surfacePoint F' q' ∈ cornerDomain i) (hne : surfacePoint F q ≠ surfacePoint F' q')
    {t : ℝ} (h : cornerChart i (surfacePoint F q) = t • A)
    (h' : cornerChart i (surfacePoint F' q') = t • A') : A' = -A := by
  by_contra hn
  have : A' = A := by
    rcases hA with rfl | rfl <;> rcases hA' with rfl | rfl <;> simp_all
  exact hne ((cornerChart i).injOn hq hq' (by rw [h, h', this]))

namespace Loop

variable (L : Loop T κ)

/-- The quarter of a half step. -/
def arm (z : ℤ) (b : Bool) : Flag T := bif b then L.fore z else L.back z

/-- The point at signed distance `w` from the crossing of index `z`. -/
def segment (z : ℤ) (w : ℝ) : Surface T :=
  surfacePoint (L.arm z (decide (0 ≤ w))) (axisPoint κ |w|)

/-- The parametrisation of the loop. -/
def path (t : ℝ) : Surface T :=
  L.segment ⌊L.length * t + 2⁻¹⌋ (2 * (L.length * t - ⌊L.length * t + 2⁻¹⌋))

theorem segment_zero (z : ℤ) : L.segment z 0 = cornerPointOf (L.fore z) .crossing := by
  simp [segment, arm, axisPoint_zero, cornerPointOf]

theorem segment_eq_back {z : ℤ} {w : ℝ} (hw : w ≤ 0) :
    L.segment z w = surfacePoint (L.back z) (axisPoint κ (-w)) := by
  rcases hw.eq_or_lt with rfl | h
  · rw [segment_zero, L.meet_crossing, neg_zero, axisPoint_zero]
    rfl
  · simp [segment, arm, h.not_ge, abs_of_neg h]

theorem segment_eq_fore {z : ℤ} {w : ℝ} (hw : 0 ≤ w) :
    L.segment z w = surfacePoint (L.fore z) (axisPoint κ w) := by
  simp [segment, arm, hw, abs_of_nonneg hw]

theorem periodic_segment (w : ℝ) : Periodic (L.segment · w) L.length := fun z => by
  rcases le_total 0 w with h | h
  · simp only [L.segment_eq_fore h, L.periodic_fore z]
  · simp only [L.segment_eq_back h, L.periodic_back z]

theorem path_eq {z : ℤ} {w : ℝ} (hw : |w| ≤ 1) {t : ℝ} (ht : L.length * t = z + w / 2) :
    L.path t = L.segment z w := by
  obtain ⟨h1, h2⟩ := abs_le.1 hw
  rw [path, ht]
  rcases h2.eq_or_lt with rfl | h
  · have : ⌊(z : ℝ) + 1 / 2 + 2⁻¹⌋ = z + 1 := by
      rw [show (z : ℝ) + 1 / 2 + 2⁻¹ = ((z + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    rw [this, show 2 * ((z : ℝ) + 1 / 2 - ((z + 1 : ℤ) : ℝ)) = -1 by push_cast; ring,
      L.segment_eq_back (by norm_num), L.segment_eq_fore zero_le_one, neg_neg, axisPoint_one]
    exact (L.meet_side z).symm
  · have : ⌊(z : ℝ) + w / 2 + 2⁻¹⌋ = z := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    rw [this]
    congr 1
    ring

theorem exists_position (t : ℝ) : ∃ (z : ℤ) (w : ℝ), w ∈ Ioc (-1 : ℝ) 1 ∧
    L.length * t = z + w / 2 ∧ L.path t = L.segment z w := by
  refine ⟨⌈L.length * t - 2⁻¹⌉, 2 * (L.length * t - ⌈L.length * t - 2⁻¹⌉), ?_, by ring, ?_⟩
  · constructor <;> linarith [Int.le_ceil (L.length * t - 2⁻¹), Int.ceil_lt_add_one
        (L.length * t - 2⁻¹)]
  · refine L.path_eq (abs_le.2 ⟨?_, ?_⟩) (by ring) <;>
      linarith [Int.le_ceil (L.length * t - 2⁻¹), Int.ceil_lt_add_one (L.length * t - 2⁻¹)]

theorem periodic_path : Periodic L.path 1 := fun t => by
  obtain ⟨z, w, ⟨h1, h2⟩, hz, h⟩ := L.exists_position t
  rw [h, L.path_eq (z := z + L.length) (abs_le.2 ⟨h1.le, h2⟩) (by push_cast; linarith)]
  exact L.periodic_segment w z

include L in
theorem norm_foldPoint_axisPoint {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ‖foldPoint .crossing (axisPoint κ t).1‖ < 1 := by
  rw [axisPoint_val κ (Ico_subset_Icc_self ht)]
  rcases L.isSide with rfl | rfl <;>
    simp [foldPoint, Corner.point, Complex.norm_def, Complex.normSq_apply, abs_of_nonneg ht.1,
      ht.1, ht.2]

include L in
theorem norm_foldPoint_axisPoint' {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖foldPoint κ (axisPoint κ t).1‖ < 1 := by
  rw [axisPoint_val κ (Ioc_subset_Icc_self ht)]
  rcases L.isSide with rfl | rfl <;>
    simp [foldPoint, Corner.point, Complex.norm_def, Complex.normSq_apply,
      abs_of_nonpos (sub_nonpos.2 ht.2), ht.1, sub_nonneg.2 ht.2]

include L in
theorem zCoord_point_cases (χ : ℤˣ) :
    zCoord χ κ.point = zCoord 1 κ.point ∨ zCoord χ κ.point = -zCoord 1 κ.point := by
  rcases L.isSide with rfl | rfl <;> rcases Int.units_eq_one_or χ with rfl | rfl <;>
    simp [zCoord, Complex.ext_iff, Corner.point]

include L in
theorem zCoord_point_ne_zero (χ : ℤˣ) : zCoord χ κ.point ≠ 0 := by
  rcases L.isSide with rfl | rfl <;> rcases Int.units_eq_one_or χ with rfl | rfl <;>
    simp [zCoord, Complex.ext_iff, Corner.point]

/-- Near the crossing of index `z` the loop is a straight segment in the chart of the crossing. -/
theorem exists_chart_crossing (z : ℤ) :
    ∃ (i : ChartIndex T) (α : ℂ),
      i = ⟨.crossing, cornerPointOf (L.fore z) .crossing, L.fore z, rfl⟩ ∧
      (α = 1 ∨ α = -1) ∧
      (∀ (d : ℝ × ℝ) (t : ℝ) (q : box), q.1 = t • d → ‖foldPoint .crossing q.1‖ < 1 →
        cornerChart i (surfacePoint (L.fore z) q) =
          t • (α * zCoord (flagSign (L.fore z)) d)) ∧
      ∀ w ∈ Ioo (-1 : ℝ) 1, L.segment z w ∈ cornerDomain i ∧
        cornerChart i (L.segment z w) = w • (α * zCoord (flagSign (L.fore z)) κ.point) := by
  let i : ChartIndex T := ⟨.crossing, cornerPointOf (L.fore z) .crossing, L.fore z, rfl⟩
  obtain ⟨α, hα, H⟩ := exists_arm (i := i) (F := L.fore z) (by simp [i]) rfl
  obtain ⟨β, hβ, H'⟩ := exists_arm (i := i) (F := L.back z) (by simp [i]) (L.meet_crossing z).symm
  have hval : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → (axisPoint κ t).1 = i.1.point + t • κ.point :=
    fun ht => by simp [axisPoint_val κ (Ico_subset_Icc_self ht), i, Corner.point]
  have fore : ∀ t ∈ Ico (0 : ℝ) 1, surfacePoint (L.fore z) (axisPoint κ t) ∈ cornerDomain i ∧
      cornerChart i (surfacePoint (L.fore z) (axisPoint κ t)) =
        t • (α * (i.1.turn * zCoord (flagSign (L.fore z)) κ.point)) := fun t ht =>
    ⟨surfacePoint_mem_cornerDomain.2 ⟨L.norm_foldPoint_axisPoint ht, rfl⟩,
      H _ t _ (hval ht) (L.norm_foldPoint_axisPoint ht)⟩
  have back : ∀ t ∈ Ico (0 : ℝ) 1, surfacePoint (L.back z) (axisPoint κ t) ∈ cornerDomain i ∧
      cornerChart i (surfacePoint (L.back z) (axisPoint κ t)) =
        t • (β * (i.1.turn * zCoord (flagSign (L.back z)) κ.point)) := fun t ht =>
    ⟨surfacePoint_mem_cornerDomain.2 ⟨L.norm_foldPoint_axisPoint ht, (L.meet_crossing z).symm⟩,
      H' _ t _ (hval ht) (L.norm_foldPoint_axisPoint ht)⟩
  have hturn : i.1.turn = 1 := rfl
  simp only [hturn, one_mul] at fore back H
  have half : (2⁻¹ : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have sign : ∀ {γ : ℂ} (χ : ℤˣ), γ = 1 ∨ γ = -1 →
      γ * zCoord χ κ.point = zCoord 1 κ.point ∨ γ * zCoord χ κ.point = -zCoord 1 κ.point :=
    fun {γ} χ hγ => by
      rcases hγ with rfl | rfl <;> rcases L.zCoord_point_cases χ with e | e <;> simp [e]
  have hneg := arm_eq_neg (sign _ hα) (sign _ hβ) (fore _ half).1 (back _ half).1
    (fun e => by simpa using (L.injective z z true false e).1) (fore _ half).2 (back _ half).2
  refine ⟨i, α, rfl, hα, fun d t q hq hn => H d t q (by simp [hq, i, Corner.point]) hn,
    fun w hw => ?_⟩
  rcases le_total 0 w with h | h
  · rw [L.segment_eq_fore h]
    exact fore w ⟨h, hw.2⟩
  · rw [L.segment_eq_back h]
    refine ⟨(back _ ⟨neg_nonneg.2 h, by linarith [hw.1]⟩).1, ?_⟩
    rw [(back _ ⟨neg_nonneg.2 h, by linarith [hw.1]⟩).2, hneg, smul_neg, neg_smul, neg_neg]

/-- Near the middle between two crossings the loop is a straight segment in the chart of the
corner there. -/
theorem exists_chart_side (z : ℤ) :
    ∃ (i : ChartIndex T) (A : ℂ), A ≠ 0 ∧ ∀ v ∈ Ioo (-1 : ℝ) 1, ∀ t : ℝ,
      L.length * t = z + (1 + v) / 2 →
        L.path t ∈ cornerDomain i ∧ cornerChart i (L.path t) = v • A := by
  let i : ChartIndex T := ⟨κ, cornerPointOf (L.fore z) κ, L.fore z, rfl⟩
  have hc : κ ≠ .centre := by rcases L.isSide with rfl | rfl <;> decide
  obtain ⟨α, hα, H⟩ := exists_arm (i := i) (F := L.fore z) hc rfl
  obtain ⟨β, hβ, H'⟩ := exists_arm (i := i) (F := L.back (z + 1)) hc (L.meet_side z).symm
  have hval : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → (axisPoint κ t).1 = i.1.point + (t - 1) • κ.point :=
    fun {t} ht => by
      rw [axisPoint_val κ (Ioc_subset_Icc_self ht), sub_smul, one_smul, add_sub_cancel]
  have fore : ∀ t ∈ Ioc (0 : ℝ) 1, surfacePoint (L.fore z) (axisPoint κ t) ∈ cornerDomain i ∧
      cornerChart i (surfacePoint (L.fore z) (axisPoint κ t)) =
        (t - 1) • (α * (κ.turn * zCoord (flagSign (L.fore z)) κ.point)) := fun t ht =>
    ⟨surfacePoint_mem_cornerDomain.2 ⟨L.norm_foldPoint_axisPoint' ht, rfl⟩,
      H _ _ _ (hval ht) (L.norm_foldPoint_axisPoint' ht)⟩
  have back : ∀ t ∈ Ioc (0 : ℝ) 1,
      surfacePoint (L.back (z + 1)) (axisPoint κ t) ∈ cornerDomain i ∧
      cornerChart i (surfacePoint (L.back (z + 1)) (axisPoint κ t)) =
        (t - 1) • (β * (κ.turn * zCoord (flagSign (L.back (z + 1))) κ.point)) := fun t ht =>
    ⟨surfacePoint_mem_cornerDomain.2 ⟨L.norm_foldPoint_axisPoint' ht, (L.meet_side z).symm⟩,
      H' _ _ _ (hval ht) (L.norm_foldPoint_axisPoint' ht)⟩
  have half : (2⁻¹ : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  have sign : ∀ {γ : ℂ} (χ : ℤˣ), γ = 1 ∨ γ = -1 →
      γ * (κ.turn * zCoord χ κ.point) = κ.turn * zCoord 1 κ.point ∨
        γ * (κ.turn * zCoord χ κ.point) = -(κ.turn * zCoord 1 κ.point) :=
    fun {γ} χ hγ => by
      rcases hγ with rfl | rfl <;> rcases L.zCoord_point_cases χ with e | e <;> simp [e]
  have hneg := arm_eq_neg (sign _ hα) (sign _ hβ) (fore _ half).1 (back _ half).1
    (fun e => by simpa using (L.injective z (z + 1) true false e).1) (fore _ half).2 (back _ half).2
  refine ⟨i, α * (κ.turn * zCoord (flagSign (L.fore z)) κ.point), ?_, fun v hv t ht => ?_⟩
  · refine mul_ne_zero ?_ (mul_ne_zero ?_ (L.zCoord_point_ne_zero _))
    · rcases hα with rfl | rfl <;> simp
    · rcases L.isSide with rfl | rfl <;> simp [Corner.turn]
  rcases le_total v 0 with h | h
  · rw [L.path_eq (z := z) (w := 1 + v) (abs_le.2 ⟨by linarith [hv.1], by linarith⟩) (by linarith),
      L.segment_eq_fore (by linarith [hv.1])]
    obtain ⟨hm, he⟩ := fore (1 + v) ⟨by linarith [hv.1], by linarith⟩
    exact ⟨hm, by rw [he, add_sub_cancel_left]⟩
  · rw [L.path_eq (z := z + 1) (w := v - 1) (abs_le.2 ⟨by linarith, by linarith [hv.2]⟩)
      (by push_cast; linarith), L.segment_eq_back (by linarith [hv.2])]
    obtain ⟨hm, he⟩ := back (-(v - 1)) ⟨by linarith [hv.2], by linarith⟩
    exact ⟨hm, by rw [he, hneg, smul_neg, ← neg_smul]; congr 1; ring⟩

/-- Near every time the loop is a straight segment in some chart. -/
theorem exists_chart (t₀ : ℝ) :
    ∃ (i : ChartIndex T) (A : ℂ) (c : ℝ), A ≠ 0 ∧
      ∀ᶠ t in 𝓝 t₀, L.path t ∈ cornerDomain i ∧ cornerChart i (L.path t) = (t - c) • A := by
  obtain ⟨z, w, ⟨h1, h2⟩, hz, -⟩ := L.exists_position t₀
  have hN : (L.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 L.length_pos.ne'
  rcases h2.eq_or_lt with rfl | h2'
  · obtain ⟨i, A, hA, H⟩ := L.exists_chart_side z
    refine ⟨i, (2 * L.length : ℝ) • A, t₀, smul_ne_zero (by positivity) hA, ?_⟩
    have hv : Continuous fun t : ℝ => 2 * L.length * (t - t₀) := by fun_prop
    filter_upwards [hv.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show 2 * L.length * (t₀ - t₀) ∈ Ioo (-1 : ℝ) 1 by norm_num))] with t ht
    obtain ⟨hm, he⟩ := H _ ht t (by linarith)
    exact ⟨hm, by rw [he, smul_smul, mul_comm (t - t₀)]⟩
  · obtain ⟨i, α, -, hα, -, H⟩ := L.exists_chart_crossing z
    refine ⟨i, (2 * L.length : ℝ) • (α * zCoord (flagSign (L.fore z)) κ.point), z / L.length,
      smul_ne_zero (by positivity) (mul_ne_zero (by rcases hα with rfl | rfl <;> simp)
        (L.zCoord_point_ne_zero _)), ?_⟩
    have hv : Continuous fun t : ℝ => 2 * (L.length * t - z) := by fun_prop
    filter_upwards [hv.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show 2 * (L.length * t₀ - z) ∈ Ioo (-1 : ℝ) 1 by
        constructor <;> linarith))] with t ht
    rw [L.path_eq (abs_le.2 ⟨ht.1.le, ht.2.le⟩) (by ring), smul_smul,
      show (t - z / L.length) * (2 * L.length) = 2 * (L.length * t - z) by field_simp]
    exact H _ ht

theorem planeChart_mem_maximalAtlas (i : ChartIndex T) :
    planeChart i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Surface T) :=
  IsManifold.subset_maximalAtlas ⟨i, rfl⟩

theorem contMDiff_path : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ L.path := fun t₀ => by
  obtain ⟨i, A, c, -, H⟩ := L.exists_chart t₀
  obtain ⟨hm, he⟩ := H.self_of_nhds
  have hA : ContDiff ℝ ∞ fun t : ℝ => toPlane ((t - c) • A) :=
    toPlane.contDiff.comp ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hat : toPlane ((t₀ - c) • A) ∈ (planeChart i).target := by
    have := (planeChart i).map_source (show L.path t₀ ∈ (planeChart i).source by
      rwa [planeChart_source])
    rwa [planeChart_apply, he] at this
  refine (((contMDiffOn_symm_of_mem_maximalAtlas (planeChart_mem_maximalAtlas i)).contMDiffAt
    ((planeChart i).open_target.mem_nhds hat)).comp t₀
        hA.contMDiff.contMDiffAt).congr_of_eventuallyEq
      ?_
  filter_upwards [H] with t ⟨hm', he'⟩
  rw [comp_apply, planeChart_symm_apply, toPlane.symm_apply_apply, ← he',
    (cornerChart i).left_inv hm']

theorem path_ne_critical (t₀ : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) L.path t₀ (1 : ℝ) ≠ 0 := fun h => by
  obtain ⟨i, A, c, hA, H⟩ := L.exists_chart t₀
  obtain ⟨hm, -⟩ := H.self_of_nhds
  have hchart : MDifferentiableAt (𝓡 2) (𝓡 2) (planeChart i) (L.path t₀) :=
    mdifferentiableAt_atlas (show planeChart i ∈ atlas _ _ from ⟨i, rfl⟩)
      (by rwa [planeChart_source])
  have hpath := (L.contMDiff_path t₀).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp t₀ hchart hpath
  have hder : HasDerivAt (fun t => planeChart i (L.path t)) (toPlane A) t₀ := by
    have h1 : HasDerivAt (fun t : ℝ => (t - c) • A) A t₀ := by
      simpa using ((hasDerivAt_id t₀).sub_const c).smul_const A
    refine (toPlane.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t₀ h1).congr_of_eventuallyEq
      (H.mono fun t ht => ?_)
    simp only [comp_apply, planeChart_apply, ht.2]
    rfl
  have hzero : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => planeChart i (L.path t)) t₀ (1 : ℝ) = 0 :=
    (congrArg (fun D => D (1 : ℝ)) hcomp).trans
      ((congrArg (mfderiv (𝓡 2) (𝓡 2) (planeChart i) (L.path t₀)) h).trans (map_zero _))
  rw [mfderiv_eq_fderiv, hder.hasFDerivAt.fderiv] at hzero
  have h0 : toPlane A = 0 := (one_smul ℝ _).symm.trans hzero
  exact hA (toPlane.map_eq_zero_iff.1 h0)

/-- A chart at a crossing tells the crossing. -/
theorem eq_of_crossing_eq {z z' : ℤ}
    (h : cornerPointOf (L.fore z) .crossing = cornerPointOf (L.fore z') .crossing) :
    (L.length : ℤ) ∣ z' - z := by
  obtain ⟨i, α, rfl, hα, -, H⟩ := L.exists_chart_crossing z
  obtain ⟨j, β, rfl, hβ, -, H'⟩ := L.exists_chart_crossing z'
  have hij : (⟨.crossing, cornerPointOf (L.fore z) .crossing, L.fore z, rfl⟩ : ChartIndex T) =
      ⟨.crossing, cornerPointOf (L.fore z') .crossing, L.fore z', rfl⟩ :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext h))
  have h2 : (2⁻¹ : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hneg : -(2⁻¹ : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  obtain ⟨hm, he⟩ := H _ h2
  obtain ⟨hm', he'⟩ := H' _ h2
  obtain ⟨hn', hf'⟩ := H' _ hneg
  rw [← hij] at hm' he' hn' hf'
  have cases' : β * zCoord (flagSign (L.fore z')) κ.point = α *
      zCoord (flagSign (L.fore z)) κ.point ∨
      β * zCoord (flagSign (L.fore z')) κ.point =
        -(α * zCoord (flagSign (L.fore z)) κ.point) := by
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;>
      rcases L.zCoord_point_cases (flagSign (L.fore z)) with e | e <;>
      rcases L.zCoord_point_cases (flagSign (L.fore z')) with e' | e' <;> simp [e, e']
  rcases cases' with e | e
  · have := (cornerChart _).injOn hm hm' (by rw [he, he', e])
    rw [L.segment_eq_fore (by norm_num), L.segment_eq_fore (by norm_num)] at this
    exact (L.injective z z' true true this).2
  · have := (cornerChart _).injOn hm hn' (by rw [he, hf', e, smul_neg, neg_smul, neg_neg])
    rw [L.segment_eq_fore (by norm_num), L.segment_eq_back (by norm_num), neg_neg] at this
    exact absurd (L.injective z z' true false this).1 (by simp)

/-- The middles between crossings are distinct in one period. -/
theorem eq_of_side_eq {z z' : ℤ}
    (h : cornerPointOf (L.fore z) κ = cornerPointOf (L.fore z') κ) :
    (L.length : ℤ) ∣ z' - z := by
  have hc : κ ≠ .centre := by rcases L.isSide with rfl | rfl <;> decide
  let i : ChartIndex T := ⟨κ, cornerPointOf (L.fore z) κ, L.fore z, rfl⟩
  have key : ∀ y (b : Bool), cornerPointOf (L.arm y b) κ = cornerPointOf (L.fore z) κ →
      surfacePoint (L.arm y b) (axisPoint κ 2⁻¹) ∈ cornerDomain i ∧
        ∃ u : ℂ, (u = κ.turn * zCoord 1 κ.point ∨ u = -(κ.turn * zCoord 1 κ.point)) ∧
          cornerChart i (surfacePoint (L.arm y b) (axisPoint κ 2⁻¹)) = (-2⁻¹ : ℝ) • u := by
    intro y b hy
    obtain ⟨γ, hγ, H⟩ := exists_arm (i := i) hc hy
    have hn := L.norm_foldPoint_axisPoint' (t := 2⁻¹) (by norm_num)
    refine ⟨surfacePoint_mem_cornerDomain.2 ⟨hn, hy⟩, _, ?_,
      (H κ.point (-2⁻¹) _ (by
        rw [axisPoint_val κ (by norm_num)]
        show _ = κ.point + _
        rw [show (2⁻¹ : ℝ) • κ.point = (1 + -2⁻¹ : ℝ) • κ.point by norm_num, add_smul,
          one_smul]) hn)⟩
    rcases hγ with rfl | rfl <;> rcases L.zCoord_point_cases (flagSign (L.arm y b)) with e | e <;>
      simp [i, e]
  obtain ⟨m₁, u₁, c₁, e₁⟩ := key z true rfl
  obtain ⟨m₂, u₂, c₂, e₂⟩ := key (z + 1) false (L.meet_side z).symm
  obtain ⟨m₃, u₃, c₃, e₃⟩ := key z' true h.symm
  have hu : u₃ = u₁ ∨ u₃ = u₂ := by
    have hne : u₂ ≠ u₁ := fun e => by
      have := (cornerChart i).injOn m₁ m₂ (by rw [e₁, e₂, e])
      exact absurd (L.injective z (z + 1) true false this).1 (by simp)
    rcases c₁ with rfl | rfl <;> rcases c₂ with rfl | rfl <;> rcases c₃ with rfl | rfl <;> simp_all
  rcases hu with e | e
  · exact (L.injective z z' true true ((cornerChart i).injOn m₁ m₃
        ((e₁.trans (by rw [e])).trans e₃.symm))).2
  · exact absurd
      (L.injective (z + 1) z' false true ((cornerChart i).injOn m₂ m₃
        ((e₂.trans (by rw [e])).trans e₃.symm))).1
      (by simp)

theorem exists_int_eq_add {s t : ℝ} (h : L.path s = L.path t) : ∃ n : ℤ, t = s + n := by
  obtain ⟨z, w, hw, hs, e⟩ := L.exists_position s
  obtain ⟨z', w', hw', ht, e'⟩ := L.exists_position t
  rw [e, e', segment, segment] at h
  have habs : |w| = |w'| := by
    have := congrArg Subtype.val (eq_of_surfacePoint_eq h)
    rw [axisPoint_val κ ⟨abs_nonneg _, abs_le.2 ⟨hw.1.le, hw.2⟩⟩,
      axisPoint_val κ ⟨abs_nonneg _, abs_le.2 ⟨hw'.1.le, hw'.2⟩⟩] at this
    rcases L.isSide with rfl | rfl <;> simpa [Prod.ext_iff, Corner.point] using this
  suffices hz : w = w' ∧ (L.length : ℤ) ∣ z' - z by
    obtain ⟨rfl, n, hn⟩ := hz
    refine ⟨n, mul_left_cancel₀ (Nat.cast_ne_zero.2 L.length_pos.ne' : (L.length : ℝ) ≠ 0) ?_⟩
    have : (z' : ℝ) - z = L.length * n := by exact_mod_cast hn
    linarith
  rcases eq_or_ne w 0 with rfl | hw0
  · obtain rfl : w' = 0 := abs_eq_zero.1 (habs.symm.trans abs_zero)
    refine ⟨rfl, L.eq_of_crossing_eq ?_⟩
    rw [← L.segment_zero, ← L.segment_zero]
    exact h
  have hw0' : w' ≠ 0 := fun e => hw0 (abs_eq_zero.1 (by rw [habs, e, abs_zero]))
  rcases (abs_le.2 ⟨hw.1.le, hw.2⟩ : |w| ≤ 1).eq_or_lt with h1 | h1
  · have hone : ∀ {r : ℝ}, r ∈ Ioc (-1 : ℝ) 1 → |r| = 1 → r = 1 := fun {r} hr hr1 => by
      rcases abs_cases r with ⟨a, -⟩ | ⟨a, -⟩ <;> linarith [hr.1]
    obtain rfl := hone hw h1
    obtain rfl := hone hw' (habs ▸ h1)
    refine ⟨rfl, L.eq_of_side_eq ?_⟩
    simpa [arm, axisPoint_one, cornerPointOf] using h
  · have hd : Degenerates (weights (3 / 4) (axisPoint κ |w|).1)
        (weights (3 / 4) (axisPoint κ 2⁻¹).1) := by
      refine degenerates_weights three_quarters_mem (axisPoint κ |w|).2 ?_ ?_ ?_ ?_ <;>
        rw [axisPoint_val κ ⟨abs_nonneg _, h1.le⟩, axisPoint_val κ (by norm_num)] <;>
        rcases L.isSide with rfl | rfl <;> simp [Corner.point, hw0, h1.ne]
    rw [← habs] at h
    obtain ⟨hb, hdvd⟩ := L.injective z z' _ _ (surfacePoint_congr h hd)
    refine ⟨?_, hdvd⟩
    rw [decide_eq_decide] at hb
    rcases lt_or_gt_of_ne hw0 with a | a <;> rcases lt_or_gt_of_ne hw0' with b | b
    · rw [abs_of_neg a, abs_of_neg b] at habs; linarith
    · exact absurd (hb.2 b.le) a.not_ge
    · exact absurd (hb.1 a.le) b.not_ge
    · rwa [abs_of_pos a, abs_of_pos b] at habs

/-- The simple closed curve of a loop. -/
def curve : SimpleClosedCurve (𝓡 2) (Surface T) where
  toFun := L.path
  contMDiff_toFun := L.contMDiff_path
  periodic := L.periodic_path
  injective_mod _ _ := L.exists_int_eq_add
  immersion := L.path_ne_critical

theorem curve_apply_crossing (z : ℤ) :
    L.curve (z / L.length) = cornerPointOf (L.fore z) .crossing := by
  show L.path _ = _
  rw [L.path_eq (z := z) (w := 0) (by simp)
    (by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 L.length_pos.ne')]; ring), L.segment_zero]

theorem range_curve : L.curve.range =
    ⋃ (z : ℤ) (b : Bool), surfacePoint (L.arm z b) '' range (axisPoint κ) := by
  refine Subset.antisymm (range_subset_iff.2 fun t => ?_) ?_
  · obtain ⟨z, w, -, -, e⟩ := L.exists_position t
    exact mem_iUnion₂.2 ⟨z, _, _, ⟨_, rfl⟩, (show L.segment z w = L.path t from e.symm)⟩
  · simp only [iUnion_subset_iff, image_subset_iff, range_subset_iff, mem_preimage]
    intro z b r
    set s : ℝ := (projIcc (0 : ℝ) 1 zero_le_one r : ℝ)
    obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one r).2
    have hr : axisPoint κ r = axisPoint κ s :=
      Subtype.ext ((axisPoint_val κ ⟨h0, h1⟩).symm ▸ rfl)
    have hN : (L.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 L.length_pos.ne'
    rw [hr]
    cases b
    · refine ⟨(z + -s / 2) / L.length, (L.path_eq (abs_le.2 ⟨by linarith, by linarith⟩)
        (mul_div_cancel₀ _ hN)).trans ?_⟩
      rw [L.segment_eq_back (by linarith), neg_neg]
      rfl
    · refine ⟨(z + s / 2) / L.length, (L.path_eq (abs_le.2 ⟨by linarith, h1⟩)
        (mul_div_cancel₀ _ hN)).trans ?_⟩
      rw [L.segment_eq_fore h0]
      rfl

/-- The velocity at a crossing, from the chart of the crossing. -/
theorem velocity_curve (z : ℤ) :
    ∃ α : ℂ, (α = 1 ∨ α = -1) ∧
      preferredCorner (cornerPointOf (L.fore z) .crossing) =
        ⟨.crossing, cornerPointOf (L.fore z) .crossing, L.fore z, rfl⟩ ∧
      (∀ (d : ℝ × ℝ) (t : ℝ) (q : box), q.1 = t • d → ‖foldPoint .crossing q.1‖ < 1 →
        cornerChart (preferredCorner (cornerPointOf (L.fore z) .crossing))
          (surfacePoint (L.fore z) q) = t • (α * zCoord (flagSign (L.fore z)) d)) ∧
      L.curve.velocity (z / L.length) =
        toPlane ((2 * L.length : ℝ) • (α * zCoord (flagSign (L.fore z)) κ.point)) := by
  obtain ⟨i, α, rfl, hα, hd, H⟩ := L.exists_chart_crossing z
  have hpref := preferredCorner_cornerPointOf (L.fore z) .crossing
  refine ⟨α, hα, hpref, hpref.symm ▸ hd, ?_⟩
  have hN : (L.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 L.length_pos.ne'
  set A := (2 * L.length : ℝ) • (α * zCoord (flagSign (L.fore z)) κ.point) with hA
  have hder : HasDerivAt (fun t => planeChart
      (preferredCorner (L.path (z / L.length))) (L.path t)) (toPlane A) (z / L.length) := by
    have h1 : HasDerivAt (fun t : ℝ => (t - z / L.length) • A) A (z / L.length) := by
      simpa using ((hasDerivAt_id ((z : ℝ) / L.length)).sub_const ((z : ℝ) / L.length)).smul_const A
    refine (toPlane.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt _ h1).congr_of_eventuallyEq
      ?_
    have hv : Continuous fun t : ℝ => 2 * (L.length * t - z) := by fun_prop
    filter_upwards [hv.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
      (show 2 * (L.length * ((z : ℝ) / L.length) - z) ∈ Ioo (-1 : ℝ) 1 by
        rw [mul_div_cancel₀ _ hN]; norm_num))] with t ht
    rw [show L.path (z / L.length) = cornerPointOf (L.fore z) .crossing from
      L.curve_apply_crossing z, hpref, planeChart_apply,
      L.path_eq (abs_le.2 ⟨ht.1.le, ht.2.le⟩) (by ring), (H _ ht).2, hA, comp_apply, smul_smul,
      show (t - z / L.length) * (2 * L.length) = 2 * (L.length * t - z) by field_simp]
    rfl
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) L.path _ (1 : ℝ) = _
  rw [((L.contMDiff_path _).mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
    OpenPartialHomeomorph.refl_symm, id_eq, chartAt_eq, Function.comp_def]
  rw [hder.hasFDerivAt.fderiv]
  exact one_smul ℝ _

end Loop

end Canon.Kuperberg.TriangulationDiagram

end
