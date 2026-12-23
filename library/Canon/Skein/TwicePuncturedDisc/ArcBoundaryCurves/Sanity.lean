/-
Tests for the boundary curves of the bands over the standard arcs of the twice-punctured disc.
-/
import Canon.Skein.TwicePuncturedDisc.ArcBoundaryCurves
import Canon.Skein.TwicePuncturedDisc.StandardArcs.Sanity
import Canon.Lemmas.Skein.TwicePuncturedDisc.OriginOnArc

/-!
# Tests for the curves `Φ₀`, `Φ₁`, `Φ₂`, `Φ₃`

The tests describe the four curves in coordinates: each is the image of the boundary of a
rectangle `[a, b] × [-1, 1]`, hence a compact connected curve, lies on the boundary of the
thickened disc `D × [-1, 1]`, and is the part of the band `α_i × [-1, 1]` on that boundary.  The
curves `Φ₁`, `Φ₀`, `Φ₂` are pairwise disjoint, and `Φ₃` crosses `Φ₀` in two points and misses
the other two.
-/

namespace Skein.TwicePuncturedDisc.ArcBoundaryCurvesSanity

open Set Metric TwicePuncturedDiscSanity StandardArcsSanity

/-! ### The curves in coordinates -/

/-- The curve `Φ₀`: the segments from `(-1, 0)` to `(1, 0)` at the heights `-1` and `1`, and the
vertical segments over `(-1, 0)` and `(1, 0)`. -/
theorem mk_mem_arcBoundaryCurve_zero_iff {a b t : ℝ} :
    ((!₂[a, b] : EuclideanSpace ℝ (Fin 2)), t) ∈ arcBoundaryCurve 0 ↔
      b = 0 ∧ ((-1 ≤ a ∧ a ≤ 1) ∧ (t = -1 ∨ t = 1) ∨ (a = -1 ∨ a = 1) ∧ -1 ≤ t ∧ t ≤ 1) := by
  unfold arcBoundaryCurve
  rw [standardArc_zero_inter_frontier]
  simp only [mem_union, mem_prod, mk_mem_standardArc_zero_iff, mem_insert_iff,
    mem_singleton_iff, mk_eq_mk_iff, mem_Icc]
  tauto

/-- The curve `Φ₁`: the segments from `(-4, 0)` to `(-3, 0)` at the heights `-1` and `1`, and the
vertical segments over `(-4, 0)` and `(-3, 0)`. -/
theorem mk_mem_arcBoundaryCurve_one_iff {a b t : ℝ} :
    ((!₂[a, b] : EuclideanSpace ℝ (Fin 2)), t) ∈ arcBoundaryCurve 1 ↔
      b = 0 ∧ ((-4 ≤ a ∧ a ≤ -3) ∧ (t = -1 ∨ t = 1) ∨ (a = -4 ∨ a = -3) ∧ -1 ≤ t ∧ t ≤ 1) := by
  unfold arcBoundaryCurve
  rw [standardArc_one_inter_frontier]
  simp only [mem_union, mem_prod, mk_mem_standardArc_one_iff, mem_insert_iff,
    mem_singleton_iff, mk_eq_mk_iff, mem_Icc]
  tauto

/-- The curve `Φ₂`: the segments from `(3, 0)` to `(4, 0)` at the heights `-1` and `1`, and the
vertical segments over `(3, 0)` and `(4, 0)`. -/
theorem mk_mem_arcBoundaryCurve_two_iff {a b t : ℝ} :
    ((!₂[a, b] : EuclideanSpace ℝ (Fin 2)), t) ∈ arcBoundaryCurve 2 ↔
      b = 0 ∧ ((3 ≤ a ∧ a ≤ 4) ∧ (t = -1 ∨ t = 1) ∨ (a = 3 ∨ a = 4) ∧ -1 ≤ t ∧ t ≤ 1) := by
  unfold arcBoundaryCurve
  rw [standardArc_two_inter_frontier]
  simp only [mem_union, mem_prod, mk_mem_standardArc_two_iff, mem_insert_iff,
    mem_singleton_iff, mk_eq_mk_iff, mem_Icc]
  tauto

/-- The curve `Φ₃`: the segments from `(0, -4)` to `(0, 4)` at the heights `-1` and `1`, and the
vertical segments over `(0, -4)` and `(0, 4)`. -/
theorem mk_mem_arcBoundaryCurve_three_iff {a b t : ℝ} :
    ((!₂[a, b] : EuclideanSpace ℝ (Fin 2)), t) ∈ arcBoundaryCurve 3 ↔
      a = 0 ∧ ((-4 ≤ b ∧ b ≤ 4) ∧ (t = -1 ∨ t = 1) ∨ (b = -4 ∨ b = 4) ∧ -1 ≤ t ∧ t ≤ 1) := by
  unfold arcBoundaryCurve
  rw [standardArc_three_inter_frontier]
  simp only [mem_union, mem_prod, mk_mem_standardArc_three_iff, mem_insert_iff,
    mem_singleton_iff, mk_eq_mk_iff, mem_Icc]
  tauto

/-! ### The curves as boundaries of rectangles -/

/-- The curve `Φ₀` is the boundary of the rectangle `[-1, 1] × [-1, 1]`, placed over the
horizontal axis. -/
theorem arcBoundaryCurve_zero_eq :
    arcBoundaryCurve 0 = (fun z : ℝ × ℝ => ((!₂[z.1, 0] : EuclideanSpace ℝ (Fin 2)), z.2)) ''
      frontier (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  rw [frontier_rectangle (by norm_num) (by norm_num)]
  ext ⟨p, t⟩
  rw [eq_mk p, mk_mem_arcBoundaryCurve_zero_iff]
  simp only [mem_image, mem_union, mem_prod, mem_Icc, mem_insert_iff, mem_singleton_iff,
    Prod.exists, Prod.mk.injEq, mk_eq_mk_iff]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨p 0, t, by tauto, ⟨rfl, hb.symm⟩, rfl⟩
  · rintro ⟨x, s, h, ⟨rfl, hb⟩, rfl⟩
    exact ⟨hb.symm, by tauto⟩

/-- The curve `Φ₁` is the boundary of the rectangle `[-4, -3] × [-1, 1]`, placed over the
horizontal axis. -/
theorem arcBoundaryCurve_one_eq :
    arcBoundaryCurve 1 = (fun z : ℝ × ℝ => ((!₂[z.1, 0] : EuclideanSpace ℝ (Fin 2)), z.2)) ''
      frontier (Icc (-4) (-3) ×ˢ Icc (-1) 1) := by
  rw [frontier_rectangle (by norm_num) (by norm_num)]
  ext ⟨p, t⟩
  rw [eq_mk p, mk_mem_arcBoundaryCurve_one_iff]
  simp only [mem_image, mem_union, mem_prod, mem_Icc, mem_insert_iff, mem_singleton_iff,
    Prod.exists, Prod.mk.injEq, mk_eq_mk_iff]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨p 0, t, by tauto, ⟨rfl, hb.symm⟩, rfl⟩
  · rintro ⟨x, s, h, ⟨rfl, hb⟩, rfl⟩
    exact ⟨hb.symm, by tauto⟩

/-- The curve `Φ₂` is the boundary of the rectangle `[3, 4] × [-1, 1]`, placed over the
horizontal axis. -/
theorem arcBoundaryCurve_two_eq :
    arcBoundaryCurve 2 = (fun z : ℝ × ℝ => ((!₂[z.1, 0] : EuclideanSpace ℝ (Fin 2)), z.2)) ''
      frontier (Icc 3 4 ×ˢ Icc (-1) 1) := by
  rw [frontier_rectangle (by norm_num) (by norm_num)]
  ext ⟨p, t⟩
  rw [eq_mk p, mk_mem_arcBoundaryCurve_two_iff]
  simp only [mem_image, mem_union, mem_prod, mem_Icc, mem_insert_iff, mem_singleton_iff,
    Prod.exists, Prod.mk.injEq, mk_eq_mk_iff]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨p 0, t, by tauto, ⟨rfl, hb.symm⟩, rfl⟩
  · rintro ⟨x, s, h, ⟨rfl, hb⟩, rfl⟩
    exact ⟨hb.symm, by tauto⟩

/-- The curve `Φ₃` is the boundary of the rectangle `[-4, 4] × [-1, 1]`, placed over the
vertical axis. -/
theorem arcBoundaryCurve_three_eq :
    arcBoundaryCurve 3 = (fun z : ℝ × ℝ => ((!₂[0, z.1] : EuclideanSpace ℝ (Fin 2)), z.2)) ''
      frontier (Icc (-4) 4 ×ˢ Icc (-1) 1) := by
  rw [frontier_rectangle (by norm_num) (by norm_num)]
  ext ⟨p, t⟩
  rw [eq_mk p, mk_mem_arcBoundaryCurve_three_iff]
  simp only [mem_image, mem_union, mem_prod, mem_Icc, mem_insert_iff, mem_singleton_iff,
    Prod.exists, Prod.mk.injEq, mk_eq_mk_iff]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨p 1, t, by tauto, ⟨ha.symm, rfl⟩, rfl⟩
  · rintro ⟨x, s, h, ⟨ha, rfl⟩, rfl⟩
    exact ⟨ha.symm, by tauto⟩

/-- Each curve `Φ_i` is compact. -/
theorem isCompact_arcBoundaryCurve : ∀ i : Fin 4, IsCompact (arcBoundaryCurve i)
  | 0 => by
    rw [arcBoundaryCurve_zero_eq]
    exact (isCompact_frontier_rectangle _ _ _ _).image (by fun_prop)
  | 1 => by
    rw [arcBoundaryCurve_one_eq]
    exact (isCompact_frontier_rectangle _ _ _ _).image (by fun_prop)
  | 2 => by
    rw [arcBoundaryCurve_two_eq]
    exact (isCompact_frontier_rectangle _ _ _ _).image (by fun_prop)
  | 3 => by
    rw [arcBoundaryCurve_three_eq]
    exact (isCompact_frontier_rectangle _ _ _ _).image (by fun_prop)

/-- Each curve `Φ_i` is connected. -/
theorem isConnected_arcBoundaryCurve : ∀ i : Fin 4, IsConnected (arcBoundaryCurve i)
  | 0 => by
    rw [arcBoundaryCurve_zero_eq]
    exact (isConnected_frontier_rectangle (by norm_num) (by norm_num)).image _
      (by fun_prop : Continuous _).continuousOn
  | 1 => by
    rw [arcBoundaryCurve_one_eq]
    exact (isConnected_frontier_rectangle (by norm_num) (by norm_num)).image _
      (by fun_prop : Continuous _).continuousOn
  | 2 => by
    rw [arcBoundaryCurve_two_eq]
    exact (isConnected_frontier_rectangle (by norm_num) (by norm_num)).image _
      (by fun_prop : Continuous _).continuousOn
  | 3 => by
    rw [arcBoundaryCurve_three_eq]
    exact (isConnected_frontier_rectangle (by norm_num) (by norm_num)).image _
      (by fun_prop : Continuous _).continuousOn

/-! ### On the boundary of the thickened disc -/

/-- The boundary of the thickened disc `D × [-1, 1]`: its top and bottom, and the walls over the
boundary circles of `D`. -/
theorem frontier_thickened :
    frontier (twicePuncturedDisc ×ˢ Icc (-1 : ℝ) 1) =
      twicePuncturedDisc ×ˢ {-1, 1} ∪ frontier twicePuncturedDisc ×ˢ Icc (-1 : ℝ) 1 := by
  rw [frontier_prod_eq, isClosed.closure_eq, closure_Icc, frontier_Icc (by norm_num)]

/-- The curve `Φ_i` lies on the boundary of the thickened disc `D × [-1, 1]`. -/
theorem arcBoundaryCurve_subset_frontier (i : Fin 4) :
    arcBoundaryCurve i ⊆ frontier (twicePuncturedDisc ×ˢ Icc (-1 : ℝ) 1) := by
  rw [frontier_thickened]
  exact union_subset_union (prod_mono (standardArc_subset i) Subset.rfl)
    (prod_mono inter_subset_right Subset.rfl)

/-- The curve `Φ_i` is the part of the band `α_i × [-1, 1]` on the boundary of the thickened
disc: the band is properly embedded, with boundary `Φ_i`. -/
theorem arcBoundaryCurve_eq_band_inter_frontier (i : Fin 4) :
    arcBoundaryCurve i =
      standardArc i ×ˢ Icc (-1 : ℝ) 1 ∩ frontier (twicePuncturedDisc ×ˢ Icc (-1 : ℝ) 1) := by
  rw [frontier_thickened]
  have hsub := standardArc_subset i
  ext ⟨p, t⟩
  simp only [arcBoundaryCurve, mem_union, mem_prod, mem_inter_iff, mem_insert_iff,
    mem_singleton_iff, mem_Icc]
  constructor
  · rintro (⟨hp, rfl | rfl⟩ | ⟨⟨hp, hf⟩, ht⟩)
    · exact ⟨⟨hp, by norm_num⟩, Or.inl ⟨hsub hp, Or.inl rfl⟩⟩
    · exact ⟨⟨hp, by norm_num⟩, Or.inl ⟨hsub hp, Or.inr rfl⟩⟩
    · exact ⟨⟨hp, ht⟩, Or.inr ⟨hf, ht⟩⟩
  · rintro ⟨⟨hp, ht⟩, ⟨-, h⟩ | ⟨hf, -⟩⟩
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨⟨hp, hf⟩, ht⟩

/-- Adding `Φ_i` to a link: a set `L` in the open thickened disc, such as a link, does not meet
the curve `Φ_i`, so `L ∪ Φ_i` is a disjoint union. -/
theorem disjoint_arcBoundaryCurve_of_subset (i : Fin 4)
    {L : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hL : L ⊆ interior twicePuncturedDisc ×ˢ Ioo (-1 : ℝ) 1) :
    Disjoint L (arcBoundaryCurve i) := by
  have h : interior twicePuncturedDisc ×ˢ Ioo (-1 : ℝ) 1 =
      interior (twicePuncturedDisc ×ˢ Icc (-1 : ℝ) 1) := by
    rw [interior_prod_eq, interior_Icc]
  rw [h] at hL
  exact (disjoint_interior_frontier.mono hL (arcBoundaryCurve_subset_frontier i))

/-! ### Points on and off the curves -/

/-- The centre of the band `α₀ × [-1, 1]` is not on its boundary curve `Φ₀`. -/
theorem origin_notMem_arcBoundaryCurve_zero :
    ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∉ arcBoundaryCurve 0 := by
  have h : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
    ext i
    fin_cases i <;> rfl
  rw [h, mk_mem_arcBoundaryCurve_zero_iff]
  norm_num

/-- The point under the centre of the disc at the height `-1` lies on `Φ₀`. -/
theorem bottom_mem_arcBoundaryCurve_zero :
    ((0 : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ)) ∈ arcBoundaryCurve 0 := by
  have h : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
    ext i
    fin_cases i <;> rfl
  rw [h, mk_mem_arcBoundaryCurve_zero_iff]
  norm_num

/-- The point at the height `0` over the end point `(1, 0)` of `α₀` lies on `Φ₀`. -/
theorem side_mem_arcBoundaryCurve_zero :
    ((!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∈ arcBoundaryCurve 0 := by
  rw [mk_mem_arcBoundaryCurve_zero_iff]
  norm_num

/-- The point `(2, 1)` on the right hole, at the height `0`, lies on the boundary of the
thickened disc and on none of the curves `Φ_i`. -/
theorem notMem_arcBoundaryCurve (i : Fin 4) :
    ((!₂[2, 1] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∉ arcBoundaryCurve i := by
  fin_cases i
  · simp only [Fin.zero_eta, mk_mem_arcBoundaryCurve_zero_iff]
    norm_num
  · simp only [Fin.mk_one, mk_mem_arcBoundaryCurve_one_iff]
    norm_num
  · simp only [Fin.reduceFinMk, mk_mem_arcBoundaryCurve_two_iff]
    norm_num
  · simp only [Fin.reduceFinMk, mk_mem_arcBoundaryCurve_three_iff]
    norm_num

/-! ### Incidences -/

/-- The curve `Φ_i` lies over the arc `α_i`. -/
theorem arcBoundaryCurve_subset_preimage (i : Fin 4) :
    arcBoundaryCurve i ⊆ Prod.fst ⁻¹' standardArc i := by
  rintro x (h | h)
  · exact h.1
  · exact h.1.1

/-- The vertical projection of the curve `Φ_i` to the disc is the arc `α_i`. -/
theorem fst_image_arcBoundaryCurve (i : Fin 4) :
    Prod.fst '' arcBoundaryCurve i = standardArc i := by
  ext p
  constructor
  · rintro ⟨x, h, rfl⟩
    exact arcBoundaryCurve_subset_preimage i h
  · intro hp
    exact ⟨(p, 1), Or.inl ⟨hp, by simp⟩, rfl⟩

/-- The curves `Φ₁`, `Φ₀`, `Φ₂` are pairwise disjoint, and `Φ₃` misses `Φ₁` and `Φ₂`. -/
theorem pairwiseDisjoint_arcBoundaryCurve :
    Disjoint (arcBoundaryCurve 1) (arcBoundaryCurve 0) ∧
      Disjoint (arcBoundaryCurve 0) (arcBoundaryCurve 2) ∧
        Disjoint (arcBoundaryCurve 1) (arcBoundaryCurve 2) ∧
          Disjoint (arcBoundaryCurve 1) (arcBoundaryCurve 3) ∧
            Disjoint (arcBoundaryCurve 2) (arcBoundaryCurve 3) := by
  have key : ∀ i j : Fin 4, Disjoint (standardArc i) (standardArc j) →
      Disjoint (arcBoundaryCurve i) (arcBoundaryCurve j) := fun i j h =>
    (h.preimage Prod.fst).mono (arcBoundaryCurve_subset_preimage i)
      (arcBoundaryCurve_subset_preimage j)
  exact ⟨key _ _ pairwiseDisjoint_standardArc.1, key _ _ pairwiseDisjoint_standardArc.2.1,
    key _ _ pairwiseDisjoint_standardArc.2.2, key _ _ disjoint_standardArc_three.1,
    key _ _ disjoint_standardArc_three.2⟩

/-- The curves `Φ₀` and `Φ₃` cross in two points, over the centre of the disc at the heights
`-1` and `1`. -/
theorem arcBoundaryCurve_zero_inter_three :
    arcBoundaryCurve 0 ∩ arcBoundaryCurve 3 =
      {((0 : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ)), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))} := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
    ext i
    fin_cases i <;> rfl
  ext ⟨p, t⟩
  rw [eq_mk p, mem_inter_iff, mk_mem_arcBoundaryCurve_zero_iff,
    mk_mem_arcBoundaryCurve_three_iff, h0]
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, mk_eq_mk_iff]
  constructor
  · rintro ⟨⟨hb, h⟩, ⟨ha, -⟩⟩
    rw [ha] at h
    rcases h with ⟨-, ht | ht⟩ | ⟨h | h, -⟩
    · exact Or.inl ⟨⟨ha, hb⟩, ht⟩
    · exact Or.inr ⟨⟨ha, hb⟩, ht⟩
    · norm_num at h
    · norm_num at h
  · rintro (⟨⟨ha, hb⟩, rfl⟩ | ⟨⟨ha, hb⟩, rfl⟩) <;> rw [ha, hb] <;> norm_num

/-! ### Symmetries -/

/-- The reflection of the thickened disc in the disc at the height `0` maps each curve `Φ_i` to
itself. -/
theorem neg_height_mem_arcBoundaryCurve_iff (i : Fin 4) {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    (p, -t) ∈ arcBoundaryCurve i ↔ (p, t) ∈ arcBoundaryCurve i := by
  have e1 : (-t = -1 ∨ -t = 1) ↔ (t = -1 ∨ t = 1) := by
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have e2 : (-1 ≤ -t ∧ -t ≤ 1) ↔ (-1 ≤ t ∧ t ≤ 1) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [arcBoundaryCurve, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_Icc,
    e1, e2]

/-- The half-turn about the vertical axis through the centre of the disc exchanges the curves
`Φ₁` and `Φ₂`. -/
theorem neg_mem_arcBoundaryCurve_one_iff {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    (-p, t) ∈ arcBoundaryCurve 1 ↔ (p, t) ∈ arcBoundaryCurve 2 := by
  rw [eq_mk p]
  have h : -(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) = !₂[-p 0, -p 1] := by
    ext i
    fin_cases i <;> rfl
  have e1 : (-4 ≤ -p 0 ∧ -p 0 ≤ -3) ↔ (3 ≤ p 0 ∧ p 0 ≤ 4) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have e2 : (-p 0 = -4 ∨ -p 0 = -3) ↔ (p 0 = 3 ∨ p 0 = 4) := by
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  rw [h, mk_mem_arcBoundaryCurve_one_iff, mk_mem_arcBoundaryCurve_two_iff, neg_eq_zero, e1, e2]

/-- The half-turn about the vertical axis through the centre of the disc maps the curve `Φ₀` to
itself. -/
theorem neg_mem_arcBoundaryCurve_zero_iff {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    (-p, t) ∈ arcBoundaryCurve 0 ↔ (p, t) ∈ arcBoundaryCurve 0 := by
  rw [eq_mk p]
  have h : -(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) = !₂[-p 0, -p 1] := by
    ext i
    fin_cases i <;> rfl
  have e1 : (-1 ≤ -p 0 ∧ -p 0 ≤ 1) ↔ (-1 ≤ p 0 ∧ p 0 ≤ 1) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have e2 : (-p 0 = -1 ∨ -p 0 = 1) ↔ (p 0 = -1 ∨ p 0 = 1) := by
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  rw [h, mk_mem_arcBoundaryCurve_zero_iff, mk_mem_arcBoundaryCurve_zero_iff, neg_eq_zero, e1, e2]

end Skein.TwicePuncturedDisc.ArcBoundaryCurvesSanity
