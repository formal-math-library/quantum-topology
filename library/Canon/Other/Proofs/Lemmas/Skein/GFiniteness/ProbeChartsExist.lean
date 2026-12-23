import Canon.Other.Proofs.Lemmas.Skein.Finiteness.LowSqueeze
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.BandChart
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SheetSides

/-!
# Charts for probes on a graph model

Every graph model has charts for probes in its open thickening, with the low points those of a low
flat set: the sheets are in the balls, close to the centres, and the bands run along the axes of
the edges, thin across them.

## Main statements

* `Canon.Skein.GraphModel.exists_probeCharts`: the charts exist.
-/

noncomputable section

open Set Filter Real Metric Canon.GraphSplitting
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- A positive embedding into an open subset, read in that subset. -/
lemma IsPositiveEmbedding.codRestrict {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) (U : TopologicalSpace.Opens M) (hU : ∀ x, φ x ∈ U) :
    IsPositiveEmbedding (o.restrict U) fun x => (⟨φ x, hU x⟩ : U) := by
  have hs : ContMDiff (𝓡 3) I ∞ fun x => (⟨φ x, hU x⟩ : U) :=
    (ContMDiff.subtypeVal_comp_iff _ fun y => (⟨φ y, hU y⟩ : U)).1 hφ.2.1
  refine isPositiveEmbedding_of_isOrientationPreserving hs
    (fun a b h => hφ.1.injective (congrArg Subtype.val h)) fun x =>
    PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := o)
      (o.isOrientationPreserving_restrict U _) (hφ.isOrientationPreserving x)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hs.mdifferentiableAt (by simp))

/-- In the zone of the port `i` a sheet with the shift of the ports is the vertical plane of its
direction. -/
lemma sheetSpace_zone {σ : ℝ → ℝ} {ε : ℤ → ℝ} {r₀ η : ℝ} {n : ℕ} (i : Fin n) {s : Bool}
    (hε : ε ((i : ℕ) : ℤ) = endSign s) {u Y : ℝ} (hu : |u| ≤ 1 / 8) (hY : |Y| ≤ 1 / 5) :
    sheetSpace σ (portShift n) ε r₀ η 1 !₂[((i : ℕ) : ℝ) + u, ((i : ℕ) : ℝ) + Y, 0] =
      (r₀ * exp (-(endSign s * Y))) • radialVector (σ (i : ℕ)) + (η * u) • !₂[0, 0, 1] := by
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hY1, hY2⟩ := abs_le.1 hY
  have h0 := portShift_eq i.2 (x := ((i : ℕ) : ℝ)) (by simp)
  refine (sheetSpace_of_le hε (by cases s <;> simp [endSign]) le_rfl (by simp)
    (by simp [portShift_eq i.2 (x := ((i : ℕ) : ℝ) + u) (by simpa using hu), h0])
    (by simp [h0]; nlinarith) (by simp [h0]; nlinarith)).trans ?_
  simp [h0]

/-- A point that has the radial coordinate of some direction above a bound is outside the cylinder
of that radius. -/
lemma not_sq_add_sq_lt {θ r : ℝ} {q : StarCube.Space} (hr : 0 ≤ r) (h : r < axialCoord θ q) :
    ¬ q 0 ^ 2 + q 1 ^ 2 < r ^ 2 := by
  have h' := norm_sq_eq_coord θ q
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h'
  simp only [Real.norm_eq_abs, sq_abs] at h'
  nlinarith [sq_nonneg (lateralCoord θ q)]

/-- The position along the axis that the bands of probes use. -/
lemma exists_probeProfile :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧
      (∀ y, |y| ≤ 5 → |g y| ≤ 4 - 2 * (1 / 256)) ∧ (∀ y, |y| ≤ 1 → |g y| ≤ 1 / 3) ∧
      (∀ y s, |y| ≤ 2 → 1 / 32 * exp (7 / 4) < 4 - endSign s * g y) ∧
      ∀ s Y, |Y| ≤ 1 / 5 →
        endSign s * g (portLevel s + Y) = 4 - (1 / 32) * exp (-(endSign s * Y)) ∧
          1 / 2 ≤ endSign s * g (portLevel s + Y) := by
  have e1 : exp 1 < 3 := exp_one_lt_d9.trans (by norm_num)
  have e2 : exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_pos 1]
  have e74 : exp (7 / 4) < exp 2 := exp_lt_exp.2 (by norm_num)
  have em1 : 1 / 4 ≤ exp (-1) := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (exp_pos 1) (by linarith)
  obtain ⟨g, hg, hg', hgF, hgT, hgM⟩ :=
    exists_bandProfile (show (0 : ℝ) < 1 / 32 by norm_num) (by linarith)
  have hgm := (strictMono_of_deriv_pos hg').monotone
  refine ⟨g, hg, hg', fun y hy => ?_, fun y hy => ?_, fun y s hy => ?_, fun s Y hY => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 hy
    have hl := hgm h1
    have hu := hgm h2
    rw [hgF (-5) (by norm_num)] at hl
    rw [hgT 5 (by norm_num)] at hu
    norm_num at hl hu
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [hgM _ hy, abs_div, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    linarith
  · obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    have hl := hgm hy1
    have hu := hgm hy2
    rw [hgF (-2) le_rfl] at hl
    rw [hgT 2 le_rfl] at hu
    norm_num at hl hu
    cases s <;> simp [endSign] <;> linarith
  · obtain ⟨hY1, hY2⟩ := abs_le.1 hY
    have h : endSign s * g (portLevel s + Y) = 4 - (1 / 32) * exp (-(endSign s * Y)) := by
      cases s
      · simp only [portLevel, cond_false, endSign, Bool.false_eq_true, if_false]
        rw [hgF _ (by linarith), show (-4 : ℝ) + Y + 4 = -(-1 * Y) by ring]
        ring
      · simp only [portLevel, cond_true, endSign, if_true, one_mul]
        rw [hgT _ (by linarith), show (4 : ℝ) + Y - 4 = Y by ring]
    have : exp (-(endSign s * Y)) ≤ exp 1 := exp_le_exp.2 (by
      cases s <;> simp [endSign] <;> linarith)
    exact ⟨h, by linarith⟩

/-- A sheet of small radius and height stays in the unit ball. -/
lemma sheetSpace_small {σ h : ℝ → ℝ} {ε : ℤ → ℝ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 8)
    (z : StarCube.Space) :
    ‖sheetSpace σ h ε (1 / 32) η 1 z‖ ≤ 1 ∧ -(8 * η) ≤ sheetSpace σ h ε (1 / 32) η 1 z 2 ∧
      sheetSpace σ h ε (1 / 32) η 1 z 0 ^ 2 + sheetSpace σ h ε (1 / 32) η 1 z 1 ^ 2 <
        ((1 / 32) * exp (7 / 4)) ^ 2 := by
  obtain ⟨h1, h2⟩ := sheetSpace_bounds (σ := σ) (h := h) (ε := ε)
    (show (0 : ℝ) < 1 / 32 by norm_num) hη zero_le_one z
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  refine ⟨(sq_le_one_iff₀ (norm_nonneg _)).1 ?_, by linarith, h1⟩
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have h5 : sheetSpace σ h ε (1 / 32) η 1 z 2 ^ 2 ≤ (1 / 2) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have e : exp (7 / 4) ≤ 16 := by
    have h0 : exp (7 / 4) ≤ exp 1 * exp 1 := by
      rw [← exp_add]; exact exp_le_exp.2 (by norm_num)
    nlinarith [exp_pos 1, exp_one_lt_d9]
  have h6 : ((1 / 32) * exp (7 / 4)) ^ 2 ≤ (1 / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith

namespace GraphModel

variable (Γ : GraphModel o)

/-- The direction of a port is that of its angle. -/
lemma radialVector_portAngle (a : Γ.Edge × Bool) :
    radialVector (Γ.portAngle a) = radialVector (Γ.angle a) := by
  have hc := congrArg Real.Angle.cos (Γ.coe_portAngle a)
  have hs := congrArg Real.Angle.sin (Γ.coe_portAngle a)
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe] at hc hs
  simp [radialVector, hc, hs]

/-- The room of a band is inside the box of the axis. -/
lemma bandCoords_bounds {g : ℝ → ℝ} {δ a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ 2 * δ)
    (hg : ∀ y, |y| ≤ 5 → |g y| ≤ 4 - 2 * (1 / 256)) {p : StarCube.Space} (hp : p ∈ bandRoom) :
    |bandCoords g (δ / 4) a (2 * δ) p 0| < 4 - 1 / 256 ∧
      |bandCoords g (δ / 4) a (2 * δ) p 1| < δ ∧ |bandCoords g (δ / 4) a (2 * δ) p 2| < δ ∧
      squashBox (1 / 256) δ (bandCoords g (δ / 4) a (2 * δ) p) =
        bandCoords g (δ / 4) a (2 * δ) p := by
  obtain ⟨h0, h1, h2⟩ := hp
  have a0 : |bandCoords g (δ / 4) a (2 * δ) p 0| ≤ 4 - 2 * (1 / 256) := hg _ h1
  have a1 : |bandCoords g (δ / 4) a (2 * δ) p 1| ≤ δ / 2 := by
    show |(δ / 4) * p 2| ≤ δ / 2
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < δ / 4)]
    nlinarith
  have a2 : |bandCoords g (δ / 4) a (2 * δ) p 2| ≤ δ / 2 := by
    show |bandFactor _ _ (p 1) * p 0| ≤ δ / 2
    obtain ⟨h3, h4⟩ := bandFactor_mem hab (p 1)
    rw [abs_mul, abs_of_nonneg (ha.trans h3)]
    nlinarith [mul_le_mul h4 h0 (abs_nonneg _) (by positivity)]
  exact ⟨by linarith, by linarith, by linarith, squashBox_eq_self (by norm_num) hδ a0 a1 a2⟩

/-- Axis points in the middle plane, not far below the axis, are in the low flat set. -/
lemma axisPoint_mem_lowFlatSet {ρ δ c η : ℝ} (hT : Γ.IsAxisThickness ρ δ) (hc : Γ.IsNarrow c)
    {e : Γ.Edge} {p : StarCube.Space} (h0 : |p 0| < 4 - ρ) (hp1 : p 1 = 0) (h2 : |p 2| < δ)
    (hle : p 2 ≤ 0) (hge : -η ≤ Γ.width * p 2) : Γ.axisPoint e p ∈ Γ.lowFlatSet c η := by
  obtain ⟨hρ, -, hδ, hδ4, -⟩ := hT
  have hw := Γ.width_pos
  rcases le_or_gt |p 0| 2 with h | h
  · rw [axisPoint, if_pos h]
    exact .inr (mem_iUnion.2 ⟨e, p, ⟨hge, hle, h, by
      rw [hp1, abs_zero]; exact div_nonneg hc.pos.le hw.le⟩, rfl⟩)
  · obtain ⟨s, -, he, hA, -, hb⟩ := exists_axisPoint_past (Γ := Γ) (e := e) h0 hρ
      (by rw [hp1, abs_zero]; exact hδ) h2 hδ4 (by linarith)
    obtain ⟨-, eL, eZ⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s p
    rw [he]
    exact .inl (mem_iUnion.2 ⟨_, _, ⟨by rw [eZ]; exact hge,
      by rw [eZ]; exact mul_nonpos_of_nonneg_of_nonpos hw.le hle,
      mem_closedBall_zero_iff.1 hb, .inr ⟨(e, s), rfl,
        by rw [eL, hp1]; simpa using hc.pos.le, by linarith⟩⟩, rfl⟩)

/-- Axis points above the axis are not in a low flat set. -/
lemma axisPoint_notMem_of_pos {ρ δ c η : ℝ} (hT : Γ.IsAxisThickness ρ δ) (hc : Γ.IsNarrow c)
    (hη : η ≤ Γ.width) {e : Γ.Edge} {p : StarCube.Space} (h0 : |p 0| < 4 - ρ) (h1 : |p 1| < δ)
    (h2 : |p 2| < δ) (hpos : 0 < p 2) : Γ.axisPoint e p ∉ Γ.lowFlatSet c η := fun hm => by
  obtain ⟨hρ, -, hδ, hδ4, -⟩ := hT
  rcases le_or_gt |p 0| 2 with h | h
  · rw [axisPoint, if_pos h] at hm
    linarith [(le_of_tube_mem_lowFlatSet hc hη ⟨h, by linarith, by linarith⟩ hm).2]
  · obtain ⟨s, -, he, -, -, hb⟩ :=
      exists_axisPoint_past (Γ := Γ) (e := e) h0 hρ h1 h2 hδ4 (by linarith)
    rw [he] at hm
    have h2 := (le_of_ball_mem_lowFlatSet hc hη (mem_closedBall_zero_iff.1 hb) hm).2
    rw [(coord_portMap Γ.width (Γ.angle (e, s)) s p).2.2] at h2
    nlinarith [Γ.width_pos]

/-- Axis points in the middle of a slab, outside the strip or deep below the axis, are not in a low
flat set. -/
lemma axisPoint_notMem_of_middle {c η : ℝ} (hc : Γ.IsNarrow c) (hη : η ≤ Γ.width) {e : Γ.Edge}
    {p : StarCube.Space} (h0 : |p 0| ≤ 1 / 3) (h1 : |p 1| ≤ 1) (h2 : |p 2| ≤ 1)
    (h : c / Γ.width < |p 1| ∨ Γ.width * p 2 < -η) : Γ.axisPoint e p ∉ Γ.lowFlatSet c η :=
  fun hm => by
  have hw := Γ.width_pos
  rw [axisPoint, if_pos (by linarith)] at hm
  have hp : p ∈ closedSlab := ⟨by linarith, h1, h2⟩
  rcases hm with hm | hm
  · obtain ⟨v, q, ⟨-, -, hq, -⟩, he⟩ := mem_iUnion.1 hm
    obtain ⟨s, -, hs, -⟩ := coord_of_ball_eq_tube hq hp he
    have h' : endSign s * p 0 ≤ |p 0| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, (endSign_sq s).2, one_mul]
    linarith
  · obtain ⟨e', p', ⟨hl, hu, h0', h1'⟩, he⟩ := mem_iUnion.1 hm
    have hp' : p' ∈ closedSlab := ⟨h0', h1'.trans (by
      rw [div_le_one hw]; linarith [hc.le_width]), abs_le.2 ⟨by nlinarith, by linarith⟩⟩
    obtain rfl : e' = e := by
      by_contra hne
      exact (Γ.disjoint_tube e' e hne).le_bot ⟨⟨p', hp', he⟩, _, hp, rfl⟩
    obtain rfl := (Γ.isPositiveEmbedding_tube e').1.injective he
    rcases h with h | h <;> linarith

/-- A graph model has charts for probes whose low points are a low flat set. -/
theorem exists_probeCharts :
    ∃ c η : ℝ, Γ.IsNarrow c ∧ 0 < η ∧ η ≤ Γ.width / 4 ∧
      Nonempty (ProbeCharts (o.restrict Γ.regionOpens) Γ.endPoint
        ((Subtype.val : Γ.regionOpens → M) ⁻¹' Γ.lowFlatSet c η)) := by
  classical
  have hw := Γ.width_pos
  have hw' := Γ.width_le
  obtain ⟨δ, hT⟩ := Γ.exists_axisThickness (show (0 : ℝ) < 1 / 256 by norm_num) (by norm_num)
  obtain ⟨-, -, hδ, hδ4, -⟩ := id hT
  -- the channels and the heights
  set η₀ : ℝ := 7 / 128 * (Γ.width * δ) with hη₀
  set η : ℝ := η₀ / 8 with hη
  have hη₀0 : 0 < η₀ := by positivity
  have hη0 : 0 < η := by positivity
  have hη₀w : η₀ ≤ Γ.width / 4 := by rw [hη₀]; nlinarith
  have hab : η / Γ.width ≤ 2 * δ := by rw [div_le_iff₀ hw, hη, hη₀]; nlinarith
  obtain ⟨c, hc, hcδ⟩ := ((Γ.eventually_isNarrow).and
    (nhdsWithin_le_nhds (gt_mem_nhds (show 0 < Γ.width * δ / 8 by positivity)))).exists
  refine ⟨c, η₀, hc, hη₀0, hη₀w, ?_⟩
  -- the profile of the bands
  obtain ⟨g, hg, hg', g5, g1, g2, g4⟩ := exists_probeProfile
  -- the directions at the vertices
  choose σ hσ hσ' hrange hσi using fun v => exists_directionFunction
    (Γ.portAngle_portOrder_strictMono v) fun i => Γ.portAngle_mem _
  choose θ hθ using hrange
  let ε : Γ.Vertex → ℤ → ℝ := fun v j =>
    if h : j.toNat < Γ.degree v then endSign (Γ.portOrder v ⟨j.toNat, h⟩).1.2 else 1
  let q : Γ.Vertex → StarCube.Space → StarCube.Space := fun v =>
    sheetSpace (σ v) (portShift (Γ.degree v)) (ε v) (1 / 32) η 1
  let bc : StarCube.Space → StarCube.Space := bandCoords g (δ / 4) (η / Γ.width) (2 * δ)
  have hqn : ∀ v z, ‖q v z‖ ≤ 1 ∧ -η₀ ≤ q v z 2 ∧
      q v z 0 ^ 2 + q v z 1 ^ 2 < ((1 / 32) * exp (7 / 4)) ^ 2 := fun v z => by
    obtain ⟨h1, h2, h3⟩ := sheetSpace_small (σ := σ v) (h := portShift (Γ.degree v)) (ε := ε v)
      hη0 (by linarith) z
    exact ⟨h1, by linarith, h3⟩
  have hbc : ∀ p ∈ bandRoom, |bc p 0| < 4 - 1 / 256 ∧ |bc p 1| < δ ∧ |bc p 2| < δ ∧
      squashBox (1 / 256) δ (bc p) = bc p := fun p hp =>
    bandCoords_bounds hδ (by positivity) hab g5 hp
  have hband : ∀ e, ∀ p ∈ bandRoom,
      (Γ.axisChart (1 / 256) δ e ∘ bc) p = Γ.axisPoint e (bc p) := fun e p hp => by
    simp only [axisChart, Function.comp_apply, (hbc p hp).2.2.2]
  have hsheet : ∀ v z, Γ.ball v (q v z) ∈ Γ.regionOpens := fun v z =>
    .inl (mem_iUnion.2 ⟨v, _, mem_ball_zero_iff.2 (by linarith [(hqn v z).1]), rfl⟩)
  have hq3 : ∀ v z, q v z ∈ closedBall (0 : StarCube.Space) 3 := fun v z =>
    mem_closedBall_zero_iff.2 (by linarith [(hqn v z).1])
  have heta : η₀ ≤ Γ.width := by linarith
  refine ⟨{
    degree := Γ.degree
    portAt := Γ.portOrder
    sheet := fun v z => ⟨Γ.ball v (q v z), hsheet v z⟩
    band := fun e z => ⟨Γ.axisChart (1 / 256) δ e (bc z), axisChart_mem_region hT e _⟩
    isPositiveEmbedding_sheet := fun v => ?_
    isPositiveEmbedding_band := fun e => ?_
    band_eq_sheet := fun v i u Y hu hY => ?_
    eq_of_sheet_eq := fun v v' z z' h => ?_
    eq_of_band_eq := fun e e' p hp p' hp' h => ?_
    band_ne_sheet := fun e v p hp hp0 z hz h => ?_
    band_mem := fun e p hp hp0 hp2 hx => ?_
    band_notMem := fun e p hp hx hm => ?_
    sheet_mem := fun v z hz => ?_
    sheet_notMem := fun v z hz hm => ?_ }⟩
  · have hs := isPositiveEmbedding_sheetSpace (ε := ε v) (B := 1) (hσ v) (hσ' v) (hθ v)
      (contDiff_portShift (Γ.degree v)) (show (0 : ℝ) < 1 / 32 by norm_num) hη0
    exact (hs.comp (Γ.isPositiveEmbedding_ball v).2.1 (Γ.isPositiveEmbedding_ball v).1.injective
      (Γ.isPositiveEmbedding_ball v).isOrientationPreserving).codRestrict _ _
  · exact (isPositiveEmbedding_axisChart_bandCoords hT hg hg' (by positivity)
      (by positivity) hab e).codRestrict _ _
  · obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    obtain ⟨hY1, hY2⟩ := abs_le.1 hY
    generalize ha : (Γ.portOrder v i).1 = a
    obtain ⟨e, s⟩ := a
    have hv : Γ.endPoint (e, s) = v := ha ▸ (Γ.portOrder v i).2
    have hs2 : 2 ≤ |portLevel s + Y| ∧ |portLevel s + Y| ≤ 5 := by
      cases s <;> simp only [portLevel, cond_true, cond_false]
      · rw [abs_of_neg (by linarith)]; constructor <;> linarith
      · rw [abs_of_pos (by linarith)]; constructor <;> linarith
    have hp : (!₂[u, portLevel s + Y, 0] : StarCube.Space) ∈ bandRoom :=
      ⟨by simpa using hu, by simpa using hs2.2, by simp⟩
    obtain ⟨hg0, hg1⟩ := g4 s Y hY
    have he : ε v ((i : ℕ) : ℤ) = endSign s := by
      simp [ε, ha]
    refine Subtype.ext ((hband e _ hp).trans ?_)
    rw [axisPoint_eq_ball (s := s), hv]
    · refine congrArg (Γ.ball v) ?_
      refine Eq.trans ?_ (sheetSpace_zone (σ := σ v) (r₀ := 1 / 32) (η := η) i he hu hY).symm
      rw [hσi, ha, radialVector_portAngle]
      simp [bc, portMap, bandCoords, bandFactor_ports hs2.1, hg0]
      rw [← mul_assoc, mul_div_cancel₀ _ hw.ne']
    · exact hg1
    · simp [bc, bandCoords]
    · obtain ⟨-, -, h2, -⟩ := hbc _ hp
      linarith
  · by_contra hne
    exact (Γ.disjoint_ball v v' hne).le_bot
      ⟨⟨_, hq3 v z, congrArg Subtype.val h⟩, _, hq3 v' z', rfl⟩
  · have h' := congrArg Subtype.val h
    simp only at h'
    rw [show Γ.axisChart (1 / 256) δ e (bc p) = _ from hband e p hp,
      show Γ.axisChart (1 / 256) δ e' (bc p') = _ from hband e' p' hp'] at h'
    obtain ⟨a0, a1, a2, -⟩ := hbc p hp
    obtain ⟨b0, b1, b2, -⟩ := hbc p' hp'
    exact edge_eq_of_axisPoint_eq hT a0 a1 a2 b0 b1 b2 h'
  · obtain ⟨a0, a1, a2, -⟩ := hbc p hp
    obtain ⟨s, hv, hs, hq⟩ := exists_portMap_of_axisPoint_eq_ball hT a0 a1 a2 (hq3 v z)
      ((hband e p hp).symm.trans (congrArg Subtype.val h))
    obtain ⟨eA, -, eZ⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s (bc p)
    rw [← hq] at eA eZ
    rcases le_or_gt 2 |p 1| with hy | hy
    · have hz' : η / 14 ≤ |q v z 2| := by
        rcases hz with hz | hz
        · exact le_abs.2 (.inr (by
            linarith [sheetSpace_upperSide (σ := σ v) (ε := ε v) (r₀ := 1 / 32) hη0 le_rfl hz]))
        · exact le_abs.2 (.inl
            (sheetSpace_lowerSide (σ := σ v) (ε := ε v) (r₀ := 1 / 32) hη0 le_rfl hz))
      rw [eZ, show bc p 2 = bandFactor _ _ (p 1) * p 0 from rfl, bandFactor_ports hy, ← mul_assoc,
        mul_div_cancel₀ _ hw.ne', abs_mul, abs_of_pos hη0] at hz'
      nlinarith
    · obtain ⟨-, -, h3⟩ := hqn v z
      have hA : 1 / 32 * exp (7 / 4) < axialCoord (Γ.angle (e, s)) (q v z) := by
        rw [eA]
        exact g2 _ s hy.le
      exact not_sq_add_sq_lt (by positivity) hA h3
  · show Γ.axisChart (1 / 256) δ e (bc p) ∈ Γ.lowFlatSet c η₀
    rw [show Γ.axisChart (1 / 256) δ e (bc p) = _ from hband e p hp]
    obtain ⟨a0, a1, a2, -⟩ := hbc p hp
    obtain ⟨hf1, hf2⟩ := bandFactor_mem hab (p 1)
    have hf0 : 0 ≤ bandFactor (η / Γ.width) (2 * δ) (p 1) :=
      (by positivity : (0 : ℝ) ≤ η / Γ.width).trans hf1
    have hb1 : bc p 1 = 0 := by show δ / 4 * p 2 = 0; rw [hp2, mul_zero]
    have hb2 : bc p 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hf0 hp0
    have hb : -η₀ ≤ Γ.width * bc p 2 := by
      show -η₀ ≤ Γ.width * (bandFactor (η / Γ.width) (2 * δ) (p 1) * p 0)
      rcases hx with hx | hx
      · rw [hη₀]
        nlinarith [mul_le_mul hf2 (show -p 0 ≤ 3 / 128 by linarith) (by linarith) (by positivity)]
      · rw [bandFactor_ports hx, ← mul_assoc, mul_div_cancel₀ _ hw.ne']
        nlinarith [abs_le.1 hp.1]
    exact axisPoint_mem_lowFlatSet Γ hT hc a0 hb1 a2 hb2 hb
  · have hm' : Γ.axisPoint e (bc p) ∈ Γ.lowFlatSet c η₀ := (hband e p hp) ▸ hm
    obtain ⟨a0, a1, a2, -⟩ := hbc p hp
    rcases hx with hx | ⟨hy, hx⟩
    · exact axisPoint_notMem_of_pos Γ hT hc heta a0 a1 a2 (mul_pos
        ((by positivity : (0 : ℝ) < η / Γ.width).trans_le (bandFactor_mem hab (p 1)).1) hx) hm'
    · refine axisPoint_notMem_of_middle Γ hc heta ?_ (by linarith) (by linarith) ?_ hm'
      · exact g1 _ hy
      rcases hx with hx | hx
      · refine .inl ?_
        show c / Γ.width < |δ / 4 * p 2|
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < δ / 4), div_lt_iff₀ hw]
        nlinarith [mul_pos hw hδ]
      · refine .inr ?_
        show Γ.width * (bandFactor _ _ (p 1) * p 0) < -η₀
        rw [bandFactor_middle hy, hη₀]
        nlinarith [mul_pos hw hδ]
  · obtain ⟨h1, h2, -⟩ := hqn v z
    exact .inl (mem_iUnion.2 ⟨v, q v z, ⟨h2,
      (sheetSpace_upperSide hη0 le_rfl hz).trans (by linarith), by linarith, .inl h1⟩, rfl⟩)
  · obtain ⟨h1, -, -⟩ := hqn v z
    linarith [(le_of_ball_mem_lowFlatSet hc heta (by linarith) hm).2,
      sheetSpace_lowerSide (σ := σ v) (ε := ε v) (r₀ := 1 / 32) hη0 le_rfl hz]

end GraphModel

end Canon.Skein

end
