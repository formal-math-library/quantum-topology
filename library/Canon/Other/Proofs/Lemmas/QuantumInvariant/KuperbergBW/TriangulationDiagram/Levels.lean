import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Placement
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The levels between the edges and the triangles of a triangulation

Where the greatest sum `c` of two weights lies between `2/3` and `1` the sorted weights of a point
are given by `c` and two numbers in `[0, 1]`, its coordinates in a quarter of a square. Points of
two such levels with the same flag and coordinates correspond, so the middle level `c = 3/4` is a
compact space with an open collar in the realisation.

## Main definitions

* `weights c q`: the sorted weights at level `c` with coordinates `q`;
* `Surface T`: the middle level;
* `collar T`: the collar of the middle level.
-/

noncomputable section

open Set Function

namespace Canon.Kuperberg.TriangulationDiagram

/-- Half the width of a quarter at level `c` and second coordinate `η`. -/
def halfWidth (c η : ℝ) : ℝ := c / 2 - (1 - c) * (1 - η / 2)

/-- The sorted weights at level `c` of the point with coordinates `q`. -/
def weights (c : ℝ) (q : ℝ × ℝ) : Fin 4 → ℝ :=
  ![c / 2 + q.1 * halfWidth c q.2, c / 2 - q.1 * halfWidth c q.2,
    (1 - c) * (1 - q.2 / 2), (1 - c) * q.2 / 2]

/-- The coordinates of sorted weights. -/
def coords (f : Fin 4 → ℝ) : ℝ × ℝ :=
  ((f 0 - f 1) / (2 * ((f 0 + f 1) / 2 - f 2)), 2 * f 3 / (1 - (f 0 + f 1)))

/-- The square of the coordinates. -/
abbrev box : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

variable {c c' : ℝ} {q q' : ℝ × ℝ}

theorem halfWidth_pos (hc : c ∈ Ioo (2 / 3 : ℝ) 1) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    0 < halfWidth c η := by
  obtain ⟨hc1, hc2⟩ := hc
  unfold halfWidth
  nlinarith [mul_le_mul_of_nonneg_left (show 1 - η / 2 ≤ 1 by linarith [hη.1])
      (sub_nonneg.2 hc2.le)]

@[simp] theorem weights_zero : weights c q 0 = c / 2 + q.1 * halfWidth c q.2 := rfl
@[simp] theorem weights_one : weights c q 1 = c / 2 - q.1 * halfWidth c q.2 := rfl
@[simp] theorem weights_two : weights c q 2 = (1 - c) * (1 - q.2 / 2) := rfl
@[simp] theorem weights_three : weights c q 3 = (1 - c) * q.2 / 2 := rfl

theorem continuous_weights : Continuous fun p : ℝ × ℝ × ℝ => weights p.1 p.2 := by
  refine continuous_pi fun k => ?_
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, weights_zero, weights_one, weights_two,
      weights_three, halfWidth] <;>
    fun_prop

theorem antitone_weights (hc : c ∈ Ioo (2 / 3 : ℝ) 1) (hq : q ∈ box) : Antitone (weights c q) := by
  obtain ⟨⟨hx0, hx1⟩, hy⟩ := mem_prod.1 hq
  have ha := halfWidth_pos hc hy
  refine Fin.antitone_iff_succ_le.2 fun j => ?_
  fin_cases j
  · show weights c q 1 ≤ weights c q 0
    simp only [weights_zero, weights_one]
    nlinarith
  · show weights c q 2 ≤ weights c q 1
    simp only [weights_one, weights_two]
    have : q.1 * halfWidth c q.2 ≤ 1 * halfWidth c q.2 := by gcongr
    simp only [halfWidth] at this ⊢
    linarith
  · show weights c q 3 ≤ weights c q 2
    simp only [weights_two, weights_three]
    nlinarith [hy.2, hc.2]

theorem weights_nonneg (hc : c ∈ Ioo (2 / 3 : ℝ) 1) (hq : q ∈ box) (k : Fin 4) :
    0 ≤ weights c q k :=
  le_trans (show 0 ≤ weights c q 3 by rw [weights_three]; nlinarith [hc.2, (mem_prod.1 hq).2.1])
    (antitone_weights hc hq (Fin.le_last k))

theorem sum_weights : ∑ k, weights c q k = 1 := by
  simp only [Fin.sum_univ_four, weights_zero, weights_one, weights_two, weights_three]
  ring

theorem coords_weights (hc : c ∈ Ioo (2 / 3 : ℝ) 1) (hq : q ∈ box) :
    coords (weights c q) = q := by
  have ha := halfWidth_pos hc (mem_prod.1 hq).2
  have h1 : (1 - c) ≠ 0 := by linarith [hc.2]
  simp only [coords, weights_zero, weights_one, weights_two, weights_three]
  refine Prod.ext ?_ ?_
  · have hd : (c / 2 + q.1 * halfWidth c q.2 + (c / 2 - q.1 * halfWidth c q.2)) / 2 -
        (1 - c) * (1 - q.2 / 2) = halfWidth c q.2 := by rw [halfWidth]; ring
    rw [hd]
    field_simp
    ring
  · rw [show c / 2 + q.1 * halfWidth c q.2 + (c / 2 - q.1 * halfWidth c q.2) = c by ring]
    field_simp

/-- Decreasing weights adding up to one whose two greatest add up to `c` are the weights of
their coordinates. -/
theorem weights_coords {f : Fin 4 → ℝ} (hc : f 0 + f 1 ∈ Ioo (2 / 3 : ℝ) 1) (ha : Antitone f)
    (h3 : 0 ≤ f 3) (hs : ∑ k, f k = 1) :
    coords f ∈ box ∧ weights (f 0 + f 1) (coords f) = f := by
  obtain ⟨hc1, hc2⟩ := hc
  rw [Fin.sum_univ_four] at hs
  have a := ha (show (0 : Fin 4) ≤ 1 by decide)
  have b := ha (show (1 : Fin 4) ≤ 2 by decide)
  have d := ha (show (2 : Fin 4) ≤ 3 by decide)
  have hd : 0 < (f 0 + f 1) / 2 - f 2 := by linarith
  have hne : (1 - (f 0 + f 1)) ≠ 0 := by linarith
  refine ⟨mk_mem_prod ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
  · rw [div_le_one (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith
  · have hη : (1 - (f 0 + f 1)) * (coords f).2 = 2 * f 3 := mul_div_cancel₀ _ hne
    have hw : halfWidth (f 0 + f 1) (coords f).2 = (f 0 + f 1) / 2 - f 2 := by
      rw [halfWidth]; linarith
    have hξ : (coords f).1 * ((f 0 + f 1) / 2 - f 2) = (f 0 - f 1) / 2 := by
      show (f 0 - f 1) / (2 * ((f 0 + f 1) / 2 - f 2)) * _ = _
      rw [div_mul_eq_mul_div, mul_comm (2 : ℝ), ← div_div, mul_div_cancel_right₀ _ hd.ne']
    funext k
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, weights_zero, weights_one,
        weights_two, weights_three, hw, hξ] <;>
      linarith

/-- Equalities of weights are those of the coordinates with the ends of their intervals. -/
theorem degenerates_weights (hc : c ∈ Ioo (2 / 3 : ℝ) 1) (hq : q ∈ box) (hx0 : q.1 = 0 → q'.1 = 0)
    (hx1 : q.1 = 1 → q'.1 = 1) (hy0 : q.2 = 0 → q'.2 = 0) (hy1 : q.2 = 1 → q'.2 = 1) :
    Degenerates (weights c q) (weights c' q') := by
  obtain ⟨hx, hy⟩ := mem_prod.1 hq
  have ha := halfWidth_pos hc hy
  have h1c : 0 < 1 - c := by linarith [hc.2]
  refine .of_neighbours (antitone_weights hc hq) ?_ ?_ ?_ ?_
  · simp only [weights_zero, weights_one]
    intro h
    rw [hx0 (by nlinarith)]
    ring
  · simp only [weights_one, weights_two]
    intro h
    have : (1 - q.1) * halfWidth c q.2 = 0 := by simp only [halfWidth] at h ⊢; linarith
    rw [hx1 (by nlinarith), halfWidth]
    ring
  · simp only [weights_two, weights_three]
    intro h
    rw [hy1 (by nlinarith)]
    ring
  · intro j hj
    have h2 : 0 < weights c q 2 := by rw [weights_two]; nlinarith [hy.2]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢
    · linarith [antitone_weights hc hq (show (0 : Fin 4) ≤ 2 by decide)]
    · linarith [antitone_weights hc hq (show (1 : Fin 4) ≤ 2 by decide)]
    · linarith
    · rw [weights_three] at hj ⊢
      rw [hy0 (by nlinarith)]
      ring

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The points with the greatest sum of two weights between `2/3` and `1`. -/
def band (T : OrientedSingularManifold V) : Set (V → ℝ) :=
  {x ∈ geometricRealization T.toAbstractSimplicialComplex | pairMax x ∈ Ioo (2 / 3 : ℝ) 1}

theorem exists_isSorted_of_mem_band {x : V → ℝ} (hx : x ∈ band T) :
    ∃ F : Flag T, IsSorted F x :=
  exists_isSorted hx.1 ⟨by linarith [hx.2.1], hx.2.2⟩

theorem IsSorted.weights_coords_eq {F : Flag T} {x : V → ℝ} (h : IsSorted F x) (hx : x ∈ band T) :
    coords (weightsAt F x) ∈ box ∧
      weights (pairMax x) (coords (weightsAt F x)) = weightsAt F x := by
  rw [h.pairMax_eq]
  exact weights_coords (h.pairMax_eq ▸ hx.2) h.antitone (h.nonneg 3) (h.sum_weightsAt hx.1)

theorem place_weights_mem_band (F : Flag T) (hc : c ∈ Ioo (2 / 3 : ℝ) 1) (hq : q ∈ box) :
    place F (weights c q) ∈ band T ∧ pairMax (place F (weights c q)) = c ∧
      IsSorted F (place F (weights c q)) ∧ weightsAt F (place F (weights c q)) = weights c q := by
  have hs := isSorted_place (F := F) (antitone_weights hc hq) (weights_nonneg hc hq)
  have hw : weightsAt F (place F (weights c q)) = weights c q := funext (place_vertexAt F _)
  have hp : pairMax (place F (weights c q)) = c := by
    rw [hs.pairMax_eq, hw, weights_zero, weights_one]; ring
  exact ⟨⟨place_mem (weights_nonneg hc hq) sum_weights, hp.symm ▸ hc⟩, hp, hs, hw⟩

theorem mem_band_iff {x : V → ℝ} : x ∈ band T ↔
    ∃ (F : Flag T) (c : ℝ) (q : ℝ × ℝ), c ∈ Ioo (2 / 3 : ℝ) 1 ∧ q ∈ box ∧
      x = place F (weights c q) := by
  constructor
  · intro hx
    obtain ⟨F, hF⟩ := exists_isSorted_of_mem_band hx
    obtain ⟨hq, hw⟩ := hF.weights_coords_eq hx
    exact ⟨F, _, _, hx.2, hq, by rw [hw]; exact hF.eq_place⟩
  · rintro ⟨F, c, q, hc, hq, rfl⟩
    exact (place_weights_mem_band F hc hq).1

/-- The point of level `c'` with the flag and coordinates of `x`. -/
def levelMap (T : OrientedSingularManifold V) (c' : ℝ) (x : V → ℝ) : V → ℝ :=
  transfer T (fun f => weights c' (coords f)) x

theorem levelMap_place (F : Flag T) (hc : c ∈ Ioo (2 / 3 : ℝ) 1) (hq : q ∈ box) :
    levelMap T c' (place F (weights c q)) = place F (weights c' q) := by
  obtain ⟨-, -, hs, hw⟩ := place_weights_mem_band F hc hq
  rw [levelMap, transfer_eq hs (by
    rw [hw, coords_weights hc hq]; exact degenerates_weights hc hq id id id id), hw,
    coords_weights hc hq]

/-- The middle level: the points whose two greatest weights add up to three quarters. -/
abbrev Surface (T : OrientedSingularManifold V) : Type :=
  ↥{x : V → ℝ | x ∈ geometricRealization T.toAbstractSimplicialComplex ∧ pairMax x = 3 / 4}

theorem three_quarters_mem : (3 / 4 : ℝ) ∈ Ioo (2 / 3 : ℝ) 1 := by norm_num

theorem Surface.mem_band (x : Surface T) : x.1 ∈ band T :=
  ⟨x.2.1, by rw [x.2.2]; exact three_quarters_mem⟩

/-- The point of the middle level with the given flag and coordinates. -/
def surfacePoint (F : Flag T) (q : box) : Surface T :=
  ⟨place F (weights (3 / 4) q.1), (place_weights_mem_band F three_quarters_mem q.2).1.1,
    (place_weights_mem_band F three_quarters_mem q.2).2.1⟩

theorem continuous_surfacePoint (F : Flag T) : Continuous (surfacePoint F) :=
  ((continuous_place F).comp (continuous_weights.comp
    (continuous_const.prodMk continuous_subtype_val))).subtype_mk _

theorem surjective_surfacePoint (x : Surface T) : ∃ F q, surfacePoint F q = x := by
  obtain ⟨F, hF⟩ := exists_isSorted_of_mem_band x.mem_band
  obtain ⟨hq, hw⟩ := hF.weights_coords_eq x.mem_band
  rw [x.2.2] at hw
  exact ⟨F, ⟨_, hq⟩, Subtype.ext (by
    show place F (weights (3 / 4) _) = x.1
    rw [hw, ← hF.eq_place])⟩

/-- Points with the same flag and coordinates agree once their coordinates degenerate. -/
theorem surfacePoint_congr {F F' : Flag T} {q q' : box} (h : surfacePoint F q = surfacePoint F' q)
    (hd : Degenerates (weights (3 / 4) q.1) (weights (3 / 4) q'.1)) :
    surfacePoint F q' = surfacePoint F' q' :=
  Subtype.ext (place_eq_place (congrArg Subtype.val h) hd)

/-- The coordinates of a point of the middle level do not depend on its flag. -/
theorem eq_of_surfacePoint_eq {F F' : Flag T} {q q' : box}
    (h : surfacePoint F q = surfacePoint F' q') : q = q' := by
  have h3 := three_quarters_mem
  refine Subtype.ext ?_
  rw [← coords_weights h3 q.2, ← coords_weights h3 q'.2, eq_of_place_eq (antitone_weights h3 q.2)
    (antitone_weights h3 q'.2) (weights_nonneg h3 q.2) (weights_nonneg h3 q'.2)
    (congrArg Subtype.val h)]

instance : CompactSpace (Surface T) := by
  refine isCompact_iff_compactSpace.1 ?_
  have : {x : V → ℝ | x ∈ geometricRealization T.toAbstractSimplicialComplex ∧ pairMax x = 3 / 4} =
      ⋃ F : Flag T, (fun q => place F (weights (3 / 4) q)) '' box := by
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · intro hx
      obtain ⟨F, q, h⟩ := surjective_surfacePoint (T := T) ⟨x, hx⟩
      exact ⟨F, q.1, q.2, congrArg Subtype.val h⟩
    · rintro ⟨F, q, hq, rfl⟩
      exact (surfacePoint F ⟨q, hq⟩).2
  rw [this]
  exact isCompact_iUnion fun F => (isCompact_Icc.prod isCompact_Icc).image
    ((continuous_place F).comp (continuous_weights.comp
      (continuous_const.prodMk continuous_id)))

theorem continuousOn_levelMap : ContinuousOn (fun p : (V → ℝ) × ℝ => levelMap T p.2 p.1)
    (band T ×ˢ univ) := by
  intro p hp
  have hcover : band T ×ˢ (univ : Set ℝ) ⊆
      ⋃ F : Flag T, (band T ∩ {x | IsSorted F x}) ×ˢ univ := fun y hy =>
    mem_iUnion.2 ((exists_isSorted_of_mem_band hy.1).imp fun F h => ⟨⟨hy.1, h⟩, trivial⟩)
  refine ContinuousWithinAt.mono ?_ hcover
  rw [ContinuousWithinAt, nhdsWithin_iUnion, Filter.tendsto_iSup]
  intro F
  by_cases hF : IsSorted F p.1
  · have hcont : ContinuousOn (fun y : (V → ℝ) × ℝ =>
        place F (weights y.2 (coords (weightsAt F y.1))))
        ((band T ∩ {x | IsSorted F x}) ×ˢ univ) := by
      refine (continuous_place F).comp_continuousOn (continuous_weights.comp_continuousOn
        (continuousOn_snd.prodMk (ContinuousOn.comp (t := {f | f 0 + f 1 ≠ 1 ∧
          (f 0 + f 1) / 2 - f 2 ≠ 0}) (g := coords) ?_
          ((continuous_weightsAt F).comp continuous_fst).continuousOn fun y hy => ?_)))
      · unfold coords
        exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun f hf => by
          simpa using hf.2).prodMk (ContinuousOn.div (by fun_prop) (by fun_prop) fun f hf =>
            sub_ne_zero.2 hf.1.symm)
      · obtain ⟨⟨hb, hs⟩, -⟩ := hy
        obtain ⟨hq, hw⟩ := (show IsSorted F y.1 from hs).weights_coords_eq hb
        have h01 := (show IsSorted F y.1 from hs).pairMax_eq
        refine ⟨?_, ne_of_gt ?_⟩
        · show weightsAt F y.1 0 + weightsAt F y.1 1 ≠ 1
          exact ne_of_lt (h01 ▸ hb.2.2)
        have := halfWidth_pos hb.2 (mem_prod.1 hq).2
        have h2 := congrFun hw 2
        rw [weights_two] at h2
        simp only [comp_apply, halfWidth] at this ⊢
        linarith
    refine (hcont p ⟨⟨hp.1, hF⟩, trivial⟩).congr (fun y hy => ?_) ?_ <;>
      [obtain ⟨⟨hb, hs⟩, -⟩ := hy; obtain ⟨hb, hs⟩ := And.intro hp.1 hF]
    all_goals
      obtain ⟨hq, hw⟩ := (show IsSorted F _ from hs).weights_coords_eq hb
      refine transfer_eq hs ?_
      conv_lhs => rw [← hw]
      exact degenerates_weights hb.2 hq id id id id
  · refine continuousWithinAt_of_notMem_closure fun h => hF ?_
    rw [closure_prod_eq] at h
    exact (isClosed_setOf_isSorted F).closure_subset (closure_mono inter_subset_right h.1)

/-- The level of the collar at a height. -/
def collarLevel (t : ℝ) : ℝ := 3 / 4 + (orderIsoIooNegOneOne ℝ t : ℝ) / 12

theorem collarLevel_mem (t : ℝ) : collarLevel t ∈ Ioo (2 / 3 : ℝ) (5 / 6) := by
  obtain ⟨h1, h2⟩ := (orderIsoIooNegOneOne ℝ t).2
  constructor <;> simp only [collarLevel] <;> linarith

theorem collarLevel_mem' (t : ℝ) : collarLevel t ∈ Ioo (2 / 3 : ℝ) 1 :=
  ⟨(collarLevel_mem t).1, (collarLevel_mem t).2.trans (by norm_num)⟩

theorem continuous_collarLevel : Continuous collarLevel :=
  continuous_const.add ((continuous_subtype_val.comp
    (orderIsoIooNegOneOne ℝ).continuous).div_const _)

theorem collarLevel_zero : collarLevel 0 = 3 / 4 := by
  have : ((orderIsoIooNegOneOne ℝ 0 : Ioo (-1 : ℝ) 1) : ℝ) = 0 := by
    simp [orderIsoIooNegOneOne, codRestrict]
  simp [collarLevel, this]

theorem strictMono_collarLevel : StrictMono collarLevel := fun s t h => by
  have : ((orderIsoIooNegOneOne ℝ s : Ioo (-1 : ℝ) 1) : ℝ) < orderIsoIooNegOneOne ℝ t :=
    (orderIsoIooNegOneOne ℝ).strictMono h
  simp only [collarLevel]
  linarith

/-- The height with a given level. -/
def collarHeight (c : Ioo (2 / 3 : ℝ) (5 / 6)) : ℝ :=
  (orderIsoIooNegOneOne ℝ).symm ⟨12 * (c.1 - 3 / 4), by linarith [c.2.1], by linarith [c.2.2]⟩

theorem collarLevel_collarHeight (c : Ioo (2 / 3 : ℝ) (5 / 6)) :
    collarLevel (collarHeight c) = c := by
  simp only [collarLevel, collarHeight, OrderIso.apply_symm_apply]
  ring

theorem levelMap_mem_band {x : V → ℝ} (hx : x ∈ band T) (hc' : c' ∈ Ioo (2 / 3 : ℝ) 1) :
    levelMap T c' x ∈ band T ∧ pairMax (levelMap T c' x) = c' := by
  obtain ⟨F, c, q, hc, hq, rfl⟩ := mem_band_iff.1 hx
  rw [levelMap_place F hc hq]
  exact ⟨(place_weights_mem_band F hc' hq).1, (place_weights_mem_band F hc' hq).2.1⟩

/-- The middle level times a line is the part of the realisation of levels between `2/3` and
`5/6`. -/
def collarHomeomorph (T : OrientedSingularManifold V) : Surface T × ℝ ≃ₜ
    {x : geometricRealization T.toAbstractSimplicialComplex //
      pairMax x.1 ∈ Ioo (2 / 3 : ℝ) (5 / 6)} where
  toFun p := ⟨⟨levelMap T (collarLevel p.2) p.1.1,
      (levelMap_mem_band (Surface.mem_band p.1) (collarLevel_mem' _)).1.1⟩,
      (levelMap_mem_band (Surface.mem_band p.1) (collarLevel_mem' _)).2.symm ▸ collarLevel_mem _⟩
  invFun y := (⟨levelMap T (3 / 4) y.1.1,
      (levelMap_mem_band (x := y.1.1) ⟨y.1.2, y.2.1, y.2.2.trans (by norm_num)⟩
        three_quarters_mem).1.1,
      (levelMap_mem_band (x := y.1.1) ⟨y.1.2, y.2.1, y.2.2.trans (by norm_num)⟩
        three_quarters_mem).2⟩, collarHeight ⟨pairMax y.1.1, y.2⟩)
  left_inv p := by
    obtain ⟨x, t⟩ := p
    obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
    have hl : levelMap T (collarLevel t) (surfacePoint F q).1 = place F (weights _ q.1) :=
      levelMap_place F three_quarters_mem q.2
    refine Prod.ext (Subtype.ext ?_) (strictMono_collarLevel.injective ?_)
    · show levelMap T _ (levelMap T (collarLevel t) (surfacePoint F q).1) = _
      rw [hl, levelMap_place F (collarLevel_mem' t) q.2]
      rfl
    · rw [collarLevel_collarHeight]
      show pairMax (levelMap T (collarLevel t) (surfacePoint F q).1) = _
      rw [hl, (place_weights_mem_band F (collarLevel_mem' t) q.2).2.1]
  right_inv y := by
    refine Subtype.ext (Subtype.ext ?_)
    obtain ⟨F, c, q, hc, hq, h⟩ := mem_band_iff.1
      (show y.1.1 ∈ band T from ⟨y.1.2, y.2.1, y.2.2.trans (by norm_num)⟩)
    show levelMap T _ (levelMap T _ y.1.1) = y.1.1
    rw [collarLevel_collarHeight]
    simp only [h, levelMap_place F hc hq, levelMap_place F three_quarters_mem hq,
      (place_weights_mem_band F hc hq).2.1]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuousOn_levelMap.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_collarLevel.comp continuous_snd))
      fun p => ⟨Surface.mem_band p.1, trivial⟩
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact continuousOn_levelMap.comp_continuous
        ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const)
        fun y => ⟨⟨y.1.2, y.2.1, y.2.2.trans (by norm_num)⟩, trivial⟩
    · refine (orderIsoIooNegOneOne ℝ).symm.continuous.comp (Continuous.subtype_mk ?_ _)
      exact continuous_const.mul
        ((continuous_pairMax.comp (continuous_subtype_val.comp continuous_subtype_val)).sub
          continuous_const)

/-- The collar of the middle level in the realisation. -/
def collar (T : OrientedSingularManifold V) (p : Surface T × ℝ) :
    geometricRealization T.toAbstractSimplicialComplex :=
  (collarHomeomorph T p).1

theorem isOpenEmbedding_collar : Topology.IsOpenEmbedding (collar T) :=
  (IsOpen.isOpenEmbedding_subtypeVal
    (s := {x : geometricRealization T.toAbstractSimplicialComplex |
      pairMax x.1 ∈ Ioo (2 / 3 : ℝ) (5 / 6)})
    (isOpen_Ioo.preimage (continuous_pairMax.comp continuous_subtype_val))).comp
    (collarHomeomorph T).isOpenEmbedding

theorem collar_surfacePoint (F : Flag T) (q : box) (t : ℝ) :
    (collar T (surfacePoint F q, t)).1 = place F (weights (collarLevel t) q.1) :=
  levelMap_place F three_quarters_mem q.2

theorem collar_zero (x : Surface T) : (collar T (x, 0)).1 = x.1 := by
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  rw [collar_surfacePoint, collarLevel_zero]
  rfl

theorem pairMax_collar (p : Surface T × ℝ) : pairMax (collar T p).1 = collarLevel p.2 := by
  obtain ⟨x, t⟩ := p
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  rw [collar_surfacePoint, (place_weights_mem_band F (collarLevel_mem' t) q.2).2.1]

end Canon.Kuperberg.TriangulationDiagram

end
