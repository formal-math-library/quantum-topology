/-
The drawings of two balls to be fused in the continued cubes.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.ColumnSide
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Extended
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.LeftSide
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.RightSide

/-!
# The figure of two balls and a handle in the fused ball

In the continued cube of a ball the drawing and its lines through the handle are one set of
coloured points.  When a map reads the two continued cubes by the maps of the two balls, it is
regular along the graph of the two balls and the handle and carries its figure to the fused
drawing.

## Main results

* `BordismPresentation.ModularFunctor.left_source`, `right_source`: the coloured points in the
  two continued cubes.
* `BordismPresentation.ModularFunctor.figureMap_fusion`: the figure and the regularity.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface DGGPR DGGPR.Spanning RibbonGraphB Set Filter Function
open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u}

/-- A family of fibres in the open cube. -/
theorem sep_fibres {γ v : ℝ → ℝ × ℝ × ℝ} {I J : Set ℝ} (X : C) (hJ : J ⊆ I)
    (h : ∀ t ∈ I, γ t ∈ openCube ↔ t ∈ J) :
    {z ∈ ⋃ t ∈ I, ribbonFibre (γ t) (v t) X | z.1 ∈ openCube} =
      ⋃ t ∈ J, ribbonFibre (γ t) (v t) X := by
  ext z
  simp only [mem_iUnion₂, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨t, ht, hz⟩, hc⟩
    exact ⟨t, (h t ht).1 (fst_of_mem_ribbonFibre hz ▸ hc), hz⟩
  · rintro ⟨t, ht, hz⟩
    exact ⟨⟨t, hJ ht, hz⟩, fst_of_mem_ribbonFibre hz ▸ (h t (hJ ht)).2 ht⟩

/-- Coloured points of a union satisfying a condition. -/
theorem sep_union' {α : Type*} (s t : Set α) (P : α → Prop) :
    {z ∈ s ∪ t | P z} = {z ∈ s | P z} ∪ {z ∈ t | P z} :=
  sep_union

variable [Category.{v} C]

/-- A straight ribbon in the open cube. -/
theorem sep_planeRibbon_lineCurve {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (ha : 0 < a) {s : ℝ}
    (hs : s ≠ 0) (X : C) :
    {z ∈ (planeRibbon (lineCurve y) (Icc a b) s X).1 | z.1 ∈ openCube} =
      (planeRibbon (lineCurve y) (Icc a b ∩ Iio 1) s X).1 := by
  rw [fst_planeRibbon_lineCurve _ _ hs, fst_planeRibbon_lineCurve _ _ hs]
  exact sep_fibres X inter_subset_left fun t ht =>
    ⟨fun h => ⟨ht, h.2.2⟩, fun h => ⟨⟨⟨by norm_num, by norm_num⟩, hy⟩, ha.trans_le ht.1, h.2⟩⟩

/-- The turned strand in the open cube is its straight part and the turn. -/
theorem sep_bandCurve (X : C) :
    {z ∈ (planeRibbon bandCurve (Icc (37 / 64) (29 / 48)) (-1) X).1 | z.1 ∈ openCube} =
      (planeRibbon (lineCurve (1 / 4)) (Ico (5 / 8) 1) 1 X).1 ∪
        (planeRibbon bandCurve (Icc (strandHeight (5 / 8)) (29 / 48)) (-1) X).1 := by
  have h0 : bandParam (strandHeight (5 / 8)) = -1 := by
    rw [bandParam_strandHeight, raiseHeight_of_le (by norm_num)]
    norm_num
  have h7 : bandParam (37 / 64) = -7 := by
    rw [bandParam_of_le (by norm_num)]
    norm_num
  have h5 : bandParam (29 / 48) = 5 / 3 := by
    rw [bandParam_of_ge (by norm_num)]
    norm_num
  have hZ₀ : strandHeight (5 / 8) ∈ Icc (37 / 64 : ℝ) (29 / 48) :=
    ⟨strictMono_bandParam.le_iff_le.1 (by rw [h0, h7]; norm_num),
      strictMono_bandParam.le_iff_le.1 (by rw [h0, h5]; norm_num)⟩
  have hlow : (37 / 64 : ℝ) < strandHeight (5 / 8) :=
    strictMono_bandParam.lt_iff_lt.1 (by rw [h0, h7]; norm_num)
  rw [← planeRibbon_bandCurve_straight, fst_planeRibbon _ _ (neg_ne_zero.2 one_ne_zero),
    fst_planeRibbon _ _ (neg_ne_zero.2 one_ne_zero),
    fst_planeRibbon _ _ (neg_ne_zero.2 one_ne_zero), ← biUnion_union]
  refine sep_fibres X ?_ fun Z hZ => ?_
  · rintro Z (⟨h1, h2⟩ | ⟨h1, h2⟩)
    exacts [⟨h1.le, h2.trans hZ₀.2⟩, ⟨hZ₀.1.trans h1, h2⟩]
  have hy : (bandCurve Z).2.1 ∈ Ioo (0 : ℝ) 1 := by
    have s0 := smoothStep_nonneg (1 / 3) (2 / 3) (bandParam Z)
    have s1 := smoothStep_le_one (1 / 3) (2 / 3) (bandParam Z)
    constructor <;> simp only [bandCurve, cupPath] <;> linarith
  have hx : (bandCurve Z).1 ∈ Ioo (0 : ℝ) 1 := by norm_num [bandCurve, cupPath]
  constructor
  · intro h
    rcases le_or_gt (strandHeight (5 / 8)) Z with h' | h'
    · exact Or.inr ⟨h', hZ.2⟩
    · refine Or.inl ⟨lt_of_le_of_ne hZ.1 ?_, h'.le⟩
      rintro rfl
      have e : (bandCurve (37 / 64)).2.2 = 1 := by
        simp only [bandCurve, cupPath, h7,
          arcHeight_of_le (show (-7 : ℝ) ≤ 1 / 3 by norm_num)]
        norm_num
      exact absurd h.2.2 (by rw [e]; norm_num)
  · rintro (⟨h1, h2⟩ | h1)
    · refine ⟨⟨hx, hy⟩, ?_⟩
      have p1 : -7 < bandParam Z := h7 ▸ strictMono_bandParam h1
      have p2 : bandParam Z ≤ -1 := h0 ▸ strictMono_bandParam.monotone h2
      simp only [bandCurve, cupPath, arcHeight_of_le (show bandParam Z ≤ 1 / 3 by linarith)]
      constructor <;> linarith
    · obtain ⟨b1, b2⟩ := bandCurve_height h1
      exact ⟨⟨hx, hy⟩, b1, b2.trans (by norm_num)⟩

variable {n m : ℕ} {S S' : ParametrizedSurface} {P : StandardSphere S (n + 1)}
  {P' : StandardSphere S' (m + 1)} {lS : S.index → C} {lS' : S'.index → C} {A B : List C} {p q : C}

/-- The lines of the left row through the handle. -/
theorem leftTail_eq
    (h₁ : (RibbonDiagramB.boundary (leftRow A q)).pts = range fun k : Fin (n + 1) =>
      ((((1 / 2 : ℝ), (leftPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lS (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    leftTail P lS = (rowLines frontPos A (Ico 1 2)).1 ∪
      (planeRibbon (lineCurve (3 / 4)) (Icc 1 (5 / 4)) 1 q).1 := by
  have key : ∀ k : Fin (n + 1), k = Fin.last n ↔ (leftPlacement n).pos k + 1 / 2 = 3 / 4 := by
    intro k
    constructor
    · rintro rfl
      norm_num [leftPlacement]
    · intro h
      by_contra hk
      have hlt : (k : ℕ) < n := Fin.val_lt_last hk
      have : (leftPlacement n).pos k = frontPos k := if_pos hlt
      linarith [(frontPos_mem k).2]
  have e : leftTail P lS = ⋃ a ∈ (RibbonDiagramB.boundary (leftRow A q)).pts,
      ⋃ H ∈ (if a.1.2 = 3 / 4 then Icc 1 (5 / 4) else Ico 1 (2 : ℝ)),
        ribbonFibre ((1 / 2 : ℝ), a.1.2, H) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) a.2.2.1 := by
    rw [h₁, biUnion_range]
    exact iUnion_congr fun k => by simp only [key]
  rw [e, boundary_leftRow_pts, biUnion_union, biUnion_range, biUnion_singleton, fst_rowLines,
    fst_planeRibbon_lineCurve _ _ one_ne_zero]
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun i => ?_) (by simp only [if_true])
  rw [if_neg (show frontPos i + 1 / 2 ≠ 3 / 4 by linarith [(frontPos_mem i).2])]

/-- The further points of the right row. -/
theorem wordPos_succ_pos (j : ℕ) : 0 < wordPos (j + 1) := by
  rw [wordPos_succ]
  linarith [show -(1 / 2) < wordPos j from
    ((wordPlacement (j + 1)).pos_mem j (Nat.lt_succ_self j)).1]

/-- The lines of the right row through the handle. -/
theorem rightTail_eq
    (h₂ : (RibbonDiagramB.boundary (wordRow (p :: B))).pts = range fun k : Fin (m + 1) =>
      ((((1 / 2 : ℝ), (wordPlacement (m + 1)).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
        lS' (P'.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    rightTail P' lS' = (planeRibbon (lineCurve (1 / 4)) (Icc 1 (5 / 4)) 1 p).1 ∪
      (rowLines (fun i => wordPos (i + 1)) B (Ico 1 2)).1 := by
  have key : ∀ k : Fin (m + 1), k = 0 ↔ (wordPlacement (m + 1)).pos k + 1 / 2 = 1 / 4 := by
    refine Fin.cases (by norm_num [wordPlacement, wordPos]) fun i => ?_
    refine iff_of_false i.succ_ne_zero fun h => ?_
    have : (wordPlacement (m + 1)).pos i.succ = wordPos ((i : ℕ) + 1) := rfl
    linarith [wordPos_succ_pos (i : ℕ)]
  have e : rightTail P' lS' = ⋃ a ∈ (RibbonDiagramB.boundary (wordRow (p :: B))).pts,
      ⋃ H ∈ (if a.1.2 = 1 / 4 then Icc 1 (5 / 4) else Ico 1 (2 : ℝ)),
        ribbonFibre ((1 / 2 : ℝ), a.1.2, H) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) a.2.2.1 := by
    rw [h₂, biUnion_range]
    exact iUnion_congr fun k => by simp only [key]
  have e₀ : wordPos 0 + 1 / 2 = 1 / 4 := by norm_num [wordPos]
  rw [e, boundary_wordRow_pts, biUnion_range, fst_rowLines,
    fst_planeRibbon_lineCurve _ _ one_ne_zero]
  ext z
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨k, H, hH, hz⟩
    revert hH hz
    refine Fin.cases ?_ (fun i => ?_) k
    · intro hH hz
      rw [if_pos (by norm_num [wordPos])] at hH
      change z ∈ ribbonFibre ((1 / 2 : ℝ), wordPos 0 + 1 / 2, H) _ p at hz
      rw [e₀] at hz
      exact Or.inl ⟨H, hH, hz⟩
    · intro hH hz
      rw [if_neg (fun h => by
        have : wordPos ((i : ℕ) + 1) + 1 / 2 = 1 / 4 := h
        linarith [wordPos_succ_pos (i : ℕ)])] at hH
      exact Or.inr ⟨i, H, hH, hz⟩
  · rintro (⟨H, hH, hz⟩ | ⟨i, H, hH, hz⟩)
    · refine ⟨⟨0, Nat.succ_pos _⟩, H, ?_, ?_⟩
      · rwa [if_pos (by norm_num [wordPos])]
      · show z ∈ ribbonFibre ((1 / 2 : ℝ), wordPos 0 + 1 / 2, H) _ p
        rwa [e₀]
    · refine ⟨i.succ, H, ?_, hz⟩
      rwa [if_neg (fun h => by
        have : wordPos ((i : ℕ) + 1) + 1 / 2 = 1 / 4 := h
        linarith [wordPos_succ_pos (i : ℕ)])]

/-- Rows of lines in the open cube. -/
theorem sep_rowLines {pos : ℕ → ℝ} (L : List C)
    (hpos : ∀ i < L.length, pos i + 1 / 2 ∈ Ioo (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) :
    {z ∈ (rowLines pos L (Icc a 1)).1 | z.1 ∈ openCube} = (rowLines pos L (Ico a 1)).1 := by
  simp only [fst_rowLines]
  ext z
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, t, ht, hz⟩, hc⟩
    exact ⟨i, t, ⟨ht.1, (fst_of_mem_ribbonFibre hz ▸ hc : ((1 / 2 : ℝ), pos i + 1 / 2, t) ∈
      openCube).2.2⟩, hz⟩
  · rintro ⟨i, t, ht, hz⟩
    refine ⟨⟨i, t, Ico_subset_Icc_self ht, hz⟩, ?_⟩
    rw [fst_of_mem_ribbonFibre hz]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, hpos i i.2⟩, ha.trans_le ht.1, ht.2⟩

theorem rowLines_union_fst (pos : ℕ → ℝ) (L : List C) {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) :
    (rowLines pos L (Ico a b)).1 ∪ (rowLines pos L (Ico b c)).1 = (rowLines pos L (Ico a c)).1 := by
  rw [fst_rowLines, fst_rowLines, fst_rowLines, ← iUnion_union_distrib]
  exact iUnion_congr fun i => by rw [← biUnion_union, Ico_union_Ico_eq_Ico h h']

theorem lineCurve_union_fst (y : ℝ) {s : ℝ} (X : C) (I J : Set ℝ) :
    (planeRibbon (lineCurve y) I s X).1 ∪ (planeRibbon (lineCurve y) J s X).1 =
      (planeRibbon (lineCurve y) (I ∪ J) s X).1 :=
  congrArg Prod.fst (planeRibbon_sup _ I J s X)

/-- The pairing runs up to `55 / 96` from below. -/
theorem image_seamHeight :
    seamHeight '' Icc (223 / 400) (23 / 12) = Icc (223 / 400 : ℝ) (55 / 96) := by
  have e1 : seamHeight (223 / 400) = 223 / 400 := seamHeight_of_le le_rfl
  have e2 : seamHeight (23 / 12) = 55 / 96 := by
    rw [seamHeight_of_ge (by norm_num)]
    norm_num
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
    exact ⟨e1 ▸ strictMono_seamHeight.monotone h1, e2 ▸ strictMono_seamHeight.monotone h2⟩
  · have := intermediate_value_Icc (show (223 / 400 : ℝ) ≤ 23 / 12 by norm_num)
      contDiff_seamHeight.continuous.continuousOn
    rwa [e1, e2] at this

/-- The pairing runs from `56 / 96` from above. -/
theorem image_strandHeight :
    strandHeight '' Icc (5 / 8) (23 / 12) = Icc (56 / 96 : ℝ) (strandHeight (5 / 8)) := by
  have e2 : strandHeight (23 / 12) = 56 / 96 := by
    rw [strandHeight_of_ge (by norm_num)]
    norm_num
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
    exact ⟨e2 ▸ strictAnti_strandHeight.antitone h2, strictAnti_strandHeight.antitone h1⟩
  · have := intermediate_value_Icc' (show (5 / 8 : ℝ) ≤ 23 / 12 by norm_num)
      contDiff_strandHeight.continuous.continuousOn
    rwa [e2] at this

variable [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Coupons which are carried by a map of the cube in two charts. -/
theorem image_coupons {W W' : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W'] {j : W → W'} {χ₀ : ℝ × ℝ × ℝ → W}
    {χ : ℝ × ℝ × ℝ → W'} {T T' : Figure C} (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (he : ∀ w ∈ T.2, ∀ s, j (χ₀ (w.1 s)) = χ (h (w.1 s)))
    (hT : (fun w => (h ∘ w.1, w.2)) '' T.2 = T'.2) :
    (fun w : (unitSquare → W) × Arrow C => (j ∘ w.1, w.2)) ''
        (Figure.image (𝓡∂ (2 + 1)) χ₀ T).2 = (Figure.image (𝓡∂ (2 + 1)) χ T').2 := by
  ext w
  constructor
  · rintro ⟨w₁, ⟨w₀, hw₀, hc, hsame⟩, rfl⟩
    exact ⟨_, hT.subset (mem_image_of_mem _ hw₀), hc,
      isSameCoupon_comp (j := j) (χ₀ := χ₀) (w := w₁.1) hsame (he w₀ hw₀)⟩
  · rintro ⟨w', hw', hc, ρ, hρ, h1, h2⟩
    obtain ⟨w₀, hw₀, rfl⟩ := hT.superset hw'
    refine ⟨(χ₀ ∘ w₀.1 ∘ ρ, w.2), ⟨w₀, hw₀, hc, ρ, fun _ => rfl, h1, h2⟩, Prod.ext ?_ rfl⟩
    funext s
    show j (χ₀ (w₀.1 (ρ s))) = w.1 s
    rw [he w₀ hw₀ (ρ s)]
    exact (hρ s).symm

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The coupons of a part which stays. -/
theorem image_coupons_id {W W' : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W'] {j : W → W'} {χ₀ : ℝ × ℝ × ℝ → W}
    {χ : ℝ × ℝ × ℝ → W'} {T T' : Figure C} (he : ∀ w ∈ T.2, ∀ s, j (χ₀ (w.1 s)) = χ (w.1 s))
    (hT : T.2 = T'.2) :
    (fun w : (unitSquare → W) × Arrow C => (j ∘ w.1, w.2)) ''
        (Figure.image (𝓡∂ (2 + 1)) χ₀ T).2 = (Figure.image (𝓡∂ (2 + 1)) χ T').2 :=
  image_coupons id he (by simpa using hT)

/-- The low part is in the open cube. -/
theorem sep_lowPart (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) :
    {z ∈ (lowPart u).1 | z.1 ∈ openCube} = (lowPart u).1 := by
  refine sep_eq_self_iff_mem_true.2 fun z hz => ?_
  obtain ⟨hx, hy, hz'⟩ := (lowPart_mem u).1 z hz
  exact ⟨⟨⟨by linarith, by linarith⟩, hy⟩, by linarith [hz'.1], by linarith [hz'.2]⟩

/-- The high part is in the open cube when the further places are. -/
theorem sep_highPart (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B))
    (hB : ∀ j < B.length, |wordPos (j + 1) - 1 / 4| < 1 / 4) :
    {z ∈ (highPart g).1 | z.1 ∈ openCube} = (highPart g).1 := by
  refine sep_eq_self_iff_mem_true.2 fun z hz => ?_
  set f := fun j : ℕ => |wordPos (j + 1) - 1 / 4|
  set s : Finset ℝ := insert (1 / 8) ((Finset.range B.length).image f)
  have hne : s.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  have hr : s.max' hne < 1 / 4 := (Finset.max'_lt_iff _ hne).2 fun r hr => by
    rcases Finset.mem_insert.1 hr with rfl | hr
    · norm_num
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
      exact hB j (Finset.mem_range.1 hj)
  obtain ⟨hx, hy, hz'⟩ := (highPart_mem g (r := s.max' hne)
    (Finset.le_max' _ _ (Finset.mem_insert_self _ _)) fun j hj =>
      Finset.le_max' _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem f (Finset.mem_range.2 hj)))).1 z hz
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by linarith [hz'.1],
    by linarith [hz'.2]⟩

variable {D₁ : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary (leftRow A q))}
  {D₂ : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary (wordRow (p :: B)))}
  {D : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary (fusedRow A B))}

/-- **The coloured points in the continued cube of the left ball.** -/
theorem left_source (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q))
    (hD₁ : D₁.figure = (ballExpr (leftExpr u) (RibbonDiagramB.id _)).figure)
    (h₁ : (RibbonDiagramB.boundary (leftRow A q)).pts = range fun k : Fin (n + 1) =>
      ((((1 / 2 : ℝ), (leftPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lS (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    {z ∈ D₁.figure.1 | z.1 ∈ openCube} ∪ leftTail P lS =
      (lowPart u).1 ∪ (rowLines frontPos A (Ico (223 / 400) 2)).1 ∪
        (planeRibbon (lineCurve (3 / 4)) (Icc (223 / 400) (5 / 4)) 1 q).1 := by
  rw [hD₁, figure_leftExpr_eq]
  show {z ∈ (lowPart u).1 ∪ (rowLines frontPos A (Icc (223 / 400) 1)).1 ∪
      (planeRibbon (lineCurve (3 / 4)) (Icc (223 / 400) 1) 1 q).1 | z.1 ∈ openCube} ∪ _ = _
  simp only [sep_union']
  rw [sep_lowPart, sep_rowLines A (fun i _ => ?_) (by norm_num),
    sep_planeRibbon_lineCurve (by norm_num) (by norm_num) one_ne_zero,
    show Icc (223 / 400 : ℝ) 1 ∩ Iio 1 = Ico (223 / 400) 1 by
      ext; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]; constructor <;> intro h
      exacts [⟨h.1.1, h.2⟩, ⟨⟨h.1, h.2.le⟩, h.2⟩],
    leftTail_eq h₁, ← rowLines_union_fst frontPos A (show (223 / 400 : ℝ) ≤ 1 by norm_num)
      one_le_two,
    ← Ico_union_Icc_eq_Icc (show (223 / 400 : ℝ) ≤ 1 by norm_num)
      (show (1 : ℝ) ≤ 5 / 4 by norm_num),
    ← lineCurve_union_fst]
  · ac_rfl
  · obtain ⟨a, b⟩ := frontPos_mem i
    constructor <;> linarith

/-- **The coloured points in the continued cube of the right ball.** -/
theorem right_source (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B))
    (hD₂ : D₂.figure = (ballExpr (rightExpr g) (RibbonDiagramB.id _)).figure)
    (h₂ : (RibbonDiagramB.boundary (wordRow (p :: B))).pts = range fun k : Fin (m + 1) =>
      ((((1 / 2 : ℝ), (wordPlacement (m + 1)).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
        lS' (P'.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB : ∀ j < B.length, |wordPos (j + 1) - 1 / 4| < 1 / 4) :
    {z ∈ D₂.figure.1 | z.1 ∈ openCube} ∪ rightTail P' lS' =
      (highPart g).1 ∪ (rowLines (fun i => wordPos (i + 1)) B (Ico (5 / 8) 2)).1 ∪
        (planeRibbon (lineCurve (1 / 4)) (Icc (5 / 8) (5 / 4)) 1 p).1 ∪
        (planeRibbon bandCurve (Icc (strandHeight (5 / 8)) (29 / 48)) (-1) p).1 := by
  rw [hD₂, figure_rightExpr_eq]
  show {z ∈ (highPart g).1 ∪ (rowLines (fun i => wordPos (i + 1)) B (Icc (5 / 8) 1)).1 ∪
      (planeRibbon bandCurve (Icc (37 / 64) (29 / 48)) (-1) p).1 | z.1 ∈ openCube} ∪ _ = _
  simp only [sep_union']
  rw [sep_highPart g hB, sep_rowLines B (fun i hi => ?_) (by norm_num), sep_bandCurve,
    rightTail_eq h₂,
    ← rowLines_union_fst (fun i => wordPos (i + 1)) B (show (5 / 8 : ℝ) ≤ 1 by norm_num) one_le_two,
    ← Ico_union_Icc_eq_Icc (show (5 / 8 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 5 / 4 by norm_num),
    ← lineCurve_union_fst]
  · ac_rfl
  · obtain ⟨a, b⟩ := abs_lt.1 (hB i hi)
    constructor <;> linarith

/-- **The coloured points of the fused drawing.** -/
theorem fused_target (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) (c : q ⟶ pᘁ)
    (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B))
    (hD : D.figure = (ballExpr (fusedExpr u c g) (RibbonDiagramB.id _)).figure)
    (hB : ∀ j < B.length, |wordPos (j + 1) - 1 / 4| < 1 / 4) :
    {z ∈ D.figure.1 | z.1 ∈ openCube} =
      ((lowPart u).1 ∪ (rowLines frontPos A (Ico (223 / 400) 1)).1 ∪
          (planeRibbon (lineCurve (3 / 4)) (seamHeight '' Icc (223 / 400) (5 / 4)) 1 q).1) ∪
        ((highPart g).1 ∪ (rowLines (fun i => wordPos (i + 1)) B (Ico (5 / 8) 1)).1 ∪
          (planeRibbon (lineCurve (3 / 4)) (strandHeight '' Icc (5 / 8) (5 / 4)) (-1) p).1 ∪
          (planeRibbon (lineCurve (3 / 4)) (Icc (strandHeight (5 / 8)) (29 / 48)) (-1) p).1) ∪
        ((planeRibbon (lineCurve (3 / 4)) (seamHeight '' Ioc (5 / 4) (23 / 12)) 1 q).1 ∪
          (planeRibbon (lineCurve (3 / 4)) (strandHeight '' Ioc (5 / 4) (23 / 12)) (-1) p).1) := by
  have hI : ∀ {a b : ℝ}, b < 1 → Icc a b ∩ Iio 1 = Icc a b := fun hb =>
    inter_eq_left.2 fun t ht => ht.2.trans_lt hb
  have hq : Icc (223 / 400 : ℝ) (55 / 96) =
      seamHeight '' Icc (223 / 400) (5 / 4) ∪ seamHeight '' Ioc (5 / 4) (23 / 12) := by
    rw [← image_union, Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num), image_seamHeight]
  have hZ₀ : strandHeight (5 / 8) ≤ 29 / 48 := by
    refine strictMono_bandParam.le_iff_le.1 ?_
    rw [bandParam_strandHeight, raiseHeight_of_le (by norm_num), bandParam_of_ge (by norm_num)]
    norm_num
  have hZ₁ : (56 / 96 : ℝ) ≤ strandHeight (5 / 8) := by
    have := strictAnti_strandHeight.antitone (show (5 / 8 : ℝ) ≤ 23 / 12 by norm_num)
    rw [strandHeight_of_ge (show (15 / 8 : ℝ) ≤ 23 / 12 by norm_num)] at this
    linarith
  have hp : Icc (56 / 96 : ℝ) (29 / 48) = strandHeight '' Icc (5 / 8) (5 / 4) ∪
      strandHeight '' Ioc (5 / 4) (23 / 12) ∪ Icc (strandHeight (5 / 8)) (29 / 48) := by
    rw [← image_union, Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num), image_strandHeight,
      Icc_union_Icc_eq_Icc hZ₁ hZ₀]
  rw [hD, figure_fusedExpr_eq]
  show {z ∈ (lowPart u).1 ∪ (rowLines frontPos A (Icc (223 / 400) 1)).1 ∪ (highPart g).1 ∪
      (rowLines (fun i => wordPos (i + 1)) B (Icc (5 / 8) 1)).1 ∪
      (planeRibbon (lineCurve (3 / 4)) (Icc (223 / 400) (55 / 96)) 1 q).1 ∪ ∅ ∪
      (planeRibbon (lineCurve (3 / 4)) (Icc (56 / 96) (29 / 48)) (-1) p).1 | z.1 ∈ openCube} = _
  simp only [union_empty, sep_union']
  rw [sep_lowPart, sep_highPart g hB, sep_rowLines A (fun i _ => ?_) (by norm_num),
    sep_rowLines B (fun i hi => ?_) (by norm_num),
    sep_planeRibbon_lineCurve (by norm_num) (by norm_num) one_ne_zero, hI (by norm_num),
    sep_planeRibbon_lineCurve (by norm_num) (by norm_num) (neg_ne_zero.2 one_ne_zero),
    hI (by norm_num), hq, hp]
  · simp only [← lineCurve_union_fst]
    ac_rfl
  · obtain ⟨a, b⟩ := abs_lt.1 (hB i hi)
    constructor <;> linarith
  · obtain ⟨a, b⟩ := frontPos_mem i
    constructor <;> linarith

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Lines over a word have no coupons. -/
theorem snd_rowLines (pos : ℕ → ℝ) (L : List C) (I : Set ℝ) : (rowLines pos L I).2 = ∅ := by
  simp [rowLines_eq_iSup, Prod.snd_iSup, planeRibbon]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The coupons of a union of figures in a chart. -/
theorem snd_image_union {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (χ : ℝ × ℝ × ℝ → X) {T T₁ T₂ T₃ : Figure C}
    (h : T.2 = T₁.2 ∪ T₂.2 ∪ T₃.2) :
    (Figure.image (𝓡∂ (2 + 1)) χ T).2 = (Figure.image (𝓡∂ (2 + 1)) χ T₁).2 ∪
      (Figure.image (𝓡∂ (2 + 1)) χ T₂).2 ∪ (Figure.image (𝓡∂ (2 + 1)) χ T₃).2 := by
  ext w
  simp only [Figure.image, h, mem_union, mem_ofPred_eq, or_and_right, exists_or]

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) ∞ W] {M : CGP.UnitBall.Model} {σ : FusionShape} {L : σ.Lens} {δ : ℝ}
  {χL χR χc : ℝ × ℝ × ℝ → W} {F : W → M.W.carrier}

/-- **The figure of two balls and a handle goes to the fused drawing** and the map is regular
along it. -/
theorem figureMap_fusion (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hl : σ.left = 1 / 16)
    (hr : σ.right = 1 / 16) (hcore : 1 / 8 < σ.core * σ.wE)
    (hB : ∀ j < B.length, |wordPos (j + 1) - 1 / 4| < σ.core * σ.wE)
    (hFl : ∀ x y : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
      F (χL (x, y, topShift δ t)) = faceChart M (σ.leftCube δ (x, y, t)))
    (hFr : ∀ x y : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
      F (χR (x, y, topShift δ t)) = M.σ (L.rightMap δ (cubeSpace (x, y, t))))
    (harc : ∀ z, ‖(arcPlace (1 / 4) z).1‖ < 1 / 4 → (arcPlace (1 / 4) z).2 ∈ Ioo (0 : ℝ) 2 →
      χc z = if (arcPlace (1 / 4) z).2 ≤ 1 then
          χL (1 / 2 - (arcPlace (1 / 4) z).1.im,
            3 / 4 + (arcPlace (1 / 4) z).1.re / 16, 1 + (arcPlace (1 / 4) z).2)
        else χR (1 / 2 - (arcPlace (1 / 4) z).1.im,
            1 / 4 - (arcPlace (1 / 4) z).1.re / 16, 3 - (arcPlace (1 / 4) z).2))
    (hregL : ∀ z ∈ coneSlab, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χL z)
    (hregR : ∀ z ∈ coneSlab, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χR z)
    (hregc : ∀ z ∈ column, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χc z)
    (hlineL : ∀ a ∈ (RibbonDiagramB.boundary (leftRow A q)).pts, ∀ H ∈ Ioo (0 : ℝ) 2,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χL (1 / 2, a.1.2, H))
    (hlineR : ∀ a ∈ (RibbonDiagramB.boundary (wordRow (p :: B))).pts, ∀ H ∈ Ioo (0 : ℝ) 2,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χR (1 / 2, a.1.2, H))
    (h₁ : (RibbonDiagramB.boundary (leftRow A q)).pts = range fun k : Fin (n + 1) =>
      ((((1 / 2 : ℝ), (leftPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lS (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (h₂ : (RibbonDiagramB.boundary (wordRow (p :: B))).pts = range fun k : Fin (m + 1) =>
      ((((1 / 2 : ℝ), (wordPlacement (m + 1)).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
        lS' (P'.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) (c : q ⟶ pᘁ)
    (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B))
    (hD₁ : D₁.figure = (ballExpr (leftExpr u) (RibbonDiagramB.id _)).figure)
    (hD₂ : D₂.figure = (ballExpr (rightExpr g) (RibbonDiagramB.id _)).figure)
    (hD : D.figure = (ballExpr (fusedExpr u c g) (RibbonDiagramB.id _)).figure)
    (Φ : BordismFigure C W)
    (hfst : Φ.1 = pushPoint χL '' ({z ∈ D₁.figure.1 | z.1 ∈ openCube} ∪ leftTail P lS) ∪
      pushPoint χR '' ({z ∈ D₂.figure.1 | z.1 ∈ openCube} ∪ rightTail P' lS') ∪
      (Figure.image (𝓡∂ (2 + 1)) χc
        (columnFigure (RibbonDiagramB.coupon (.of (q, true)) (.of (p, false)) c))).1)
    (hsnd : Φ.2 = (Figure.image (𝓡∂ (2 + 1)) χL D₁.figure).2 ∪
      (Figure.image (𝓡∂ (2 + 1)) χR D₂.figure).2 ∪
      (Figure.image (𝓡∂ (2 + 1)) χc
        (columnFigure (RibbonDiagramB.coupon (.of (q, true)) (.of (p, false)) c))).2) :
    (∀ x ∈ Sigma.fst '' Φ.1 ∪ ⋃ w ∈ Φ.2, range w.1,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F x) ∧
    Φ.map F = Figure.image (𝓡∂ (2 + 1)) (faceChart M)
      ({z ∈ D.figure.1 | z.1 ∈ openCube}, D.figure.2) := by
  have hq : ∀ H ∈ Ioo (0 : ℝ) 2,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χL (1 / 2, 3 / 4, H) :=
    hlineL (((1 / 2 : ℝ), (3 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), q, true)
      (by rw [boundary_leftRow_pts]; exact Or.inr rfl)
  have hA : ∀ i < A.length, ∀ H ∈ Ioo (0 : ℝ) 2,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χL (1 / 2, frontPos i + 1 / 2, H) :=
    fun i hi => hlineL (((1 / 2 : ℝ), frontPos i + 1 / 2), ((1 : ℝ), (0 : ℝ)), A.get ⟨i, hi⟩, true)
      (by rw [boundary_leftRow_pts]; exact Or.inl ⟨⟨i, hi⟩, rfl⟩)
  have hp : ∀ H ∈ Ioo (0 : ℝ) 2,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χR (1 / 2, 1 / 4, H) :=
    hlineR (((1 / 2 : ℝ), (1 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), p, true)
      (by rw [boundary_wordRow_pts]; exact ⟨⟨0, Nat.succ_pos _⟩, by norm_num [wordPos]⟩)
  have hBl : ∀ i < B.length, ∀ H ∈ Ioo (0 : ℝ) 2, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ)
      (𝓡∂ (2 + 1)) ∞ χR (1 / 2, wordPos (i + 1) + 1 / 2, H) :=
    fun i hi => hlineR
      (((1 / 2 : ℝ), wordPos (i + 1) + 1 / 2), ((1 : ℝ), (0 : ℝ)), B.get ⟨i, hi⟩, true)
      (by rw [boundary_wordRow_pts]; exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, rfl⟩)
  have hB' : ∀ j < B.length, |wordPos (j + 1) - 1 / 4| < 1 / 4 := fun j hj =>
    (hB j hj).trans ((mul_lt_of_lt_one_left σ.wE_pos σ.core_mem.2).trans σ.wE_mem.2)
  have cL := carries_leftBall hδ hδ' hFl hregL u hA hq
  have cR := carries_rightBall hδ hδ' hFr hcore hB hregR g hBl hp
  have cC := carries_column hδ hδ' hl hFl hFr harc hregc q p
  rw [left_source u hD₁ h₁, right_source g hD₂ h₂ hB',
    columnFigure_coupon_arc (q, true) (p, false) c] at hfst
  rw [columnFigure_coupon_arc (q, true) (p, false) c] at hsnd
  have hs₁ : D₁.figure.2 = (lowPart u).2 := by
    rw [hD₁, figure_leftExpr_eq]
    show (lowPart u).2 ∪ (rowLines _ _ _).2 ∪ ∅ = _
    rw [snd_rowLines, union_empty, union_empty]
  have hs₂ : D₂.figure.2 = (highPart g).2 := by
    rw [hD₂, figure_rightExpr_eq]
    show (highPart g).2 ∪ (rowLines _ _ _).2 ∪ ∅ = _
    rw [snd_rowLines, union_empty, union_empty]
  have hs : D.figure.2 = (lowPart u).2 ∪ (highPart g).2 ∪ (pairPlaque c).2 := by
    rw [hD, figure_fusedExpr_eq]
    show (lowPart u).2 ∪ (rowLines _ _ _).2 ∪ (highPart g).2 ∪ (rowLines _ _ _).2 ∪ ∅ ∪ _ ∪ ∅ = _
    rw [snd_rowLines, snd_rowLines, union_empty, union_empty, union_empty, union_empty]
  refine ⟨?_, Prod.ext ?_ ?_⟩
  · rintro x (⟨z, hz, rfl⟩ | hx)
    · rw [hfst] at hz
      rcases hz with (⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩) | ⟨z', hz', rfl⟩
      exacts [cL.1 z' hz', cR.1 z' hz', cC.1 z' hz']
    · obtain ⟨w, hw, s, rfl⟩ := mem_iUnion₂.1 hx
      rw [hsnd] at hw
      rcases hw with (⟨w₀, hw₀, -, ρ, hρ, -⟩ | ⟨w₀, hw₀, -, ρ, hρ, -⟩) | ⟨w₀, hw₀, -, ρ, hρ, -⟩ <;>
        rw [hρ]
      · exact regular_lowPlaque hδ hδ' hFl hregL u (hs₁.subset hw₀) _
      · exact regular_highPlaque hδ hδ' hFr hcore hB hregR g (hs₂.subset hw₀) _
      · rw [mem_singleton_iff.1 hw₀]
        exact regular_column hδ hδ' hl hFl hFr harc hregc hr (ρ s)
  · show movePoint F '' Φ.1 = pushPoint (faceChart M) '' {z ∈ D.figure.1 | z.1 ∈ openCube}
    rw [fused_target u c g hD hB', hfst, image_union, image_union, cL.2, cR.2]
    show _ ∪ movePoint F '' (pushPoint χc '' _) = _
    rw [cC.2]
    simp only [image_union]
  · show (fun w : (unitSquare → W) × Arrow C => (F ∘ w.1, w.2)) '' Φ.2 =
      (Figure.image (𝓡∂ (2 + 1)) (faceChart M) ({z ∈ D.figure.1 | z.1 ∈ openCube}, D.figure.2)).2
    rw [hsnd, image_union, image_union,
      snd_image_union (faceChart M) (T := ({z ∈ D.figure.1 | z.1 ∈ openCube}, D.figure.2)) hs,
      image_coupons_id (χ := faceChart M) (T' := lowPart u)
        (fun w hw s => apply_lowPlaque hδ hδ' hFl u (hs₁.subset hw) s) hs₁,
      image_coupons_id (χ := faceChart M) (T' := highPart g)
        (fun w hw s => apply_highPlaque hδ hδ' hFr hcore hB g (hs₂.subset hw) s) hs₂,
      image_coupons (χ := faceChart M) (T' := pairPlaque c) σ.columnMap]
    · rintro w rfl s
      exact (eventually_column hδ hδ' hl hFl hFr harc hr s).self_of_nhds
    · rw [pairPlaque, image_singleton]
      refine congrArg singleton (Prod.ext (funext fun s => columnMap_square s) ?_)
      show Arrow.mk (𝟙 q ≫ c ≫ 𝟙 pᘁ) = Arrow.mk c
      rw [Category.id_comp, Category.comp_id]

end BordismPresentation.ModularFunctor

end
