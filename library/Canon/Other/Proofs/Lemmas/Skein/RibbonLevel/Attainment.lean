import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Existence
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Faces
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SliceSpan
import Canon.Other.Proofs.Lemmas.Skein.SlabDiagram

/-!
# Every class is attained

Between two rows every class of sliced diagrams is the class of a ribbon graph: spans of the
slices of a diagram of that class are stacked, joined to a graph and read over the plane.

## Main results

* `Canon.Skein.RibbonLevel.exists_span_word`: every word of slices is shown by a span.
* `Canon.Skein.RibbonLevel.exists_isClassOf_diagram`: every class is attained.
-/

noncomputable section

open CategoryTheory Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLevel

open RibbonGraphCategory (cubePoint rowEnds IsClassOf)
open RibbonExamples (Space framedPoint)
open SlabDiagram (spaceLinear spaceLinear_apply slabPoint contMDiff_slabPoint
  injective_mfderiv_slabPoint)

universe u v

section Word

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Every word of slices is shown by a span between any increasing places. -/
theorem exists_span_word (w : List (SlicedTangle.Slice κ Coupon)) {s t : List (TangleEnd κ)}
    (hw : SlicedTangle.IsPath s w t) {P : Fin s.length → ℝ} {R : Fin t.length → ℝ} {a b : ℝ}
    (hab : a < b) (hP : StrictMono P) (hR : StrictMono R) (hPm : ∀ i, P i ∈ Ioo (-1 : ℝ) 1)
    (hRm : ∀ i, R i ∈ Ioo (-1 : ℝ) 1) :
    ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space, IsSpan A s t P R a b ∧
      IsWordPicture A.picture w s a b := by
  induction w generalizing s a with
  | nil =>
    obtain rfl : s = t := hw
    obtain ⟨A, hA, hv, -⟩ := exists_span_vertical (Coupon := Coupon) s (α := -1) (α' := 1)
      (β := -1) (β' := 1) hab ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hP hR hPm hRm
    refine ⟨A, hA, ?_⟩
    show IsVertical _ _ _ _
    rwa [RibbonPicture.restrict_eq_self (P := A.picture) (U := {z | z 1 ∈ Icc a b})
      fun z hz => (hA.points_mem hz).2.1]
  | cons x w ih =>
    obtain ⟨rfl, hw⟩ := hw
    set m := (a + b) / 2 with hm
    have ham : a < m := by linarith
    have hmb : m < b := by linarith
    have hQm : ∀ i, SlabDiagram.axisPlace x.tgt.length i ∈ Ioo (-1 : ℝ) 1 := fun i =>
      abs_lt.1 (SlabDiagram.abs_axisPlace_lt _ i)
    obtain ⟨A, hA, hs⟩ := exists_span_slice x ham hP (SlabDiagram.axisPlace_strictMono _) hPm hQm
    obtain ⟨B, hB, hBw⟩ := ih hw hmb (SlabDiagram.axisPlace_strictMono _) hQm
    exact ⟨A.sum B, hA.sum hB (SlabDiagram.axisPlace_strictMono _).injective ham hmb,
      hA.isWordPicture_sum hB ham hmb rfl hs hBw⟩

end Word

section Rows

variable {V : Type u}

/-- The places of a row on the first axis. -/
def rowPlace (X : SkeinObject V (𝓡 2) Plane) (i : Fin (rowEnds X).length) : ℝ :=
  (X.point (i.cast List.length_ofFn)).proj 0

variable {X : SkeinObject V (𝓡 2) Plane}

/-- The places of a row increase and lie between the sides. -/
lemma rowPlace_spec (hX : RibbonGraphCategory.IsRow X) :
    StrictMono (rowPlace X) ∧ ∀ i, rowPlace X i ∈ Ioo (-1 : ℝ) 1 :=
  ⟨fun _ _ h => hX.1 h, fun _ => abs_lt.1 (hX.2 _).1⟩

/-- The end at a place of a row. -/
lemma get_rowEnds (i : Fin (rowEnds X).length) :
    (rowEnds X).get i =
      (X.colour (i.cast List.length_ofFn), X.upward (i.cast List.length_ofFn)) := by
  exact List.get_ofFn _ _

/-- The vertical ribbons over a row, seen in the cube, are lines through its places. -/
lemma column_map_cubePoint [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
    (hX : RibbonGraphCategory.IsRow X) (J : Set ℝ) :
    ((X.column (CouponColour V) J).map cubePoint : SpacePicture V (CouponColour V)) =
      (lineRibbons (rowEnds X) (rowPlace X) ((fun h => 2 * h - 1) '' J), ∅) := by
  have key : ∀ (i : Fin X.size) (h r : ℝ),
      (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint
          ⟨((X.point i).proj, h), ((X.point i).2, (0 : ℝ))⟩,
        tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint
          ⟨((X.point i).proj, h), ((0 : Plane), if X.upward i then r else -r)⟩, X.colour i) =
      ((framedPoint !₂[(X.point i).proj 0, 2 * h - 1, 0] (lineFraming (X.upward i)),
        framedPoint !₂[(X.point i).proj 0, 2 * h - 1, 0]
          ((bif X.upward i then 2 * r else -(2 * r)) • EuclideanSpace.single 1 1), X.colour i) :
        RibbonPoint V (𝓡 3) Space) := by
    intro i h r
    obtain ⟨-, h1, hf⟩ := hX.2 i
    have hp : cubePoint ((X.point i).proj, h) = !₂[(X.point i).proj 0, 2 * h - 1, 0] := by
      simp [cubePoint, h1]
    have ht : ∀ v : Plane × ℝ, tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint
        ⟨((X.point i).proj, h), v⟩ =
          framedPoint !₂[(X.point i).proj 0, 2 * h - 1, 0] (spaceLinear v) := fun v => by
      rw [← hp]
      simp only [tangentMap, mfderiv_cubePoint]
      rfl
    erw [ht, ht]
    refine Prod.ext (congrArg (framedPoint _) ?_) (Prod.ext (congrArg (framedPoint _) ?_) rfl)
    · rw [hf]
      ext n
      cases X.upward i <;> fin_cases n <;> simp [spaceLinear_apply, lineFraming]
    · ext n
      cases X.upward i <;> fin_cases n <;> simp [spaceLinear_apply]
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (image_empty _)
  · rintro ⟨_, ⟨i, h, hh, r, hr, rfl⟩, rfl⟩
    refine ⟨i.cast List.length_ofFn.symm, 2 * h - 1, mem_image_of_mem _ hh, 2 * r,
      by linarith, ?_⟩
    rw [get_rowEnds]
    exact key i h r
  · rintro ⟨i, _, ⟨h, hh, rfl⟩, r, hr, rfl⟩
    refine ⟨_, ⟨i.cast List.length_ofFn, h, hh, r / 2, half_pos hr, rfl⟩, ?_⟩
    simp only [RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour]
    rw [get_rowEnds, key, show 2 * (r / 2) = r by ring]
    rfl

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {Y : SkeinObject V (𝓡 2) Plane}

/-- Every class of sliced diagrams between two rows is the class of a diagram between them. -/
theorem exists_isClassOf_diagram (hX : RibbonGraphCategory.IsRow X)
    (hY : RibbonGraphCategory.IsRow Y)
    (c : (⟨rowEnds X⟩ : SlicedTangle.DiagramCategory V (CouponColour V)) ⟶ ⟨rowEnds Y⟩) :
    ∃ T : SkeinDiagram X Y, IsClassOf c T := by
  induction c using SlicedTangle.DiagramCategory.hom_ind with
  | h d =>
  obtain ⟨A, hA, hw⟩ := exists_span_word d.slices d.isPath (show (-1 : ℝ) < 1 by norm_num)
    (rowPlace_spec hX).1 (rowPlace_spec hY).1 (rowPlace_spec hX).2 (rowPlace_spec hY).2
  obtain ⟨G, hG, hfree⟩ := hA.joinable.exists_graph hA.paired
  have hmem : ∀ z ∈ (RibbonPicture.ofGraph G).points, |z 0| < 1 ∧ z 1 ∈ Icc (-1 : ℝ) 1 ∧
      |z 2| < 1 := fun z hz => hA.points_mem (hG ▸ hz)
  have hbot := hA.eventually_restrict_face bottomEnd (.inl rfl) hA.bottom hA.exists_bottom
    fun e y c hy hc hle => by
      have h1 : (y - -1) / c ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hy.1]) hc.le, (div_le_one hc).2 (le_of_abs_le hle)⟩
      rw [sub_neg_eq_add] at h1
      obtain ⟨h0, h1⟩ := h1
      cases he : e.2 <;> simp [bottomEnd, he, div_neg] <;> constructor <;> linarith
  have htop := hA.eventually_restrict_face topEnd (.inr rfl) hA.top hA.exists_top
    fun e y c hy hc hle => by
      have h1 : (1 - y) / c ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hy.2]) hc.le,
          (div_le_one hc).2 (by linarith [neg_abs_le (y - 1)])⟩
      have h2 : (y - 1) / c = -((1 - y) / c) := by ring
      obtain ⟨h0, h1⟩ := h1
      cases he : e.2 <;> simp [topEnd, he, div_neg] <;> constructor <;> linarith
  obtain ⟨ε, ⟨hb, ht, hε1⟩, hε⟩ := (((hbot.and (htop.and (eventually_lt_nhds
    (show (0 : ℝ) < 1 / 2 by norm_num)))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  change 0 < ε at hε
  have hfree' : ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      (slabPoint (G.edge i ((b : ℕ) : ℝ)).proj).2 = 0 ∨
        (slabPoint (G.edge i ((b : ℕ) : ℝ)).proj).2 = 1 := by
    intro i b k hk
    obtain ⟨-, ⟨h0, h1⟩, -⟩ := hmem _ (.inl ⟨_, ⟨Sum.inr i, _, arcEnd_mem_Icc b, 1, one_pos,
      rfl⟩, rfl⟩)
    change -1 ≤ (G.edge i ((b : ℕ) : ℝ)).proj 1 at h0
    change (G.edge i ((b : ℕ) : ℝ)).proj 1 ≤ 1 at h1
    show ((G.edge i ((b : ℕ) : ℝ)).proj 1 + 1) / 2 = 0 ∨ _ = (1 : ℝ)
    rcases h0.eq_or_lt with h | h
    · exact .inl (by rw [← h]; norm_num)
    · rcases h1.eq_or_lt with h' | h'
      · exact .inr (by simp [slabPoint, h'])
      · exact absurd ⟨h, h'⟩ (hfree i b k hk)
  have hsplit : A.picture.restrict (slabPoint ⁻¹' {w | w.2 ∉ Ioo (ε / 2) (1 - ε / 2)}) =
      (A.picture.restrict {z | |z 1 - -1| ≤ ε}).union (A.picture.restrict {z | |z 1 - 1| ≤ ε}) := by
    have key : ∀ z : Space, z ∈ A.picture.points →
        ((slabPoint z).2 ∉ Ioo (ε / 2) (1 - ε / 2) ↔ |z 1 - -1| ≤ ε ∨ |z 1 - 1| ≤ ε) := by
      intro z hz
      obtain ⟨h0, h1⟩ := (hA.points_mem hz).2.1
      show (z 1 + 1) / 2 ∉ _ ↔ _
      rw [abs_of_nonneg (show 0 ≤ z 1 - -1 by linarith),
        abs_of_nonpos (show z 1 - 1 ≤ 0 by linarith)]
      constructor
      · intro hn
        by_contra hor
        obtain ⟨e0, e1⟩ := not_or.1 hor
        exact hn ⟨by linarith, by linarith⟩
      · rintro (hle | hle) ⟨e0, e1⟩ <;> linarith
    refine Prod.ext (Set.ext fun p => ⟨fun ⟨hp, hU⟩ => ?_, ?_⟩) (Set.ext fun q => ⟨?_, ?_⟩)
    · exact ((key _ (.inl ⟨p, hp, rfl⟩)).1 hU).imp (⟨hp, ·⟩) (⟨hp, ·⟩)
    · rintro (⟨hp, hU⟩ | ⟨hp, hU⟩)
      exacts [⟨hp, (key _ (.inl ⟨p, hp, rfl⟩)).2 (.inl hU)⟩,
        ⟨hp, (key _ (.inl ⟨p, hp, rfl⟩)).2 (.inr hU)⟩]
    · rintro ⟨hq, x, hU⟩
      exact ((key _ (.inr (mem_iUnion₂.2 ⟨q, hq, x, rfl⟩))).1 hU).imp (fun h => ⟨hq, x, h⟩)
        fun h => ⟨hq, x, h⟩
    · rintro (⟨hq, x, hU⟩ | ⟨hq, x, hU⟩)
      exacts [⟨hq, x, (key _ (.inr (mem_iUnion₂.2 ⟨q, hq, x, rfl⟩))).2 (.inl hU)⟩,
        ⟨hq, x, (key _ (.inr (mem_iUnion₂.2 ⟨q, hq, x, rfl⟩))).2 (.inr hU)⟩]
  have hJ₀ : {y : ℝ | |y - -1| ≤ ε ∧ y ∈ Icc (-1 : ℝ) 1} =
      (fun h => 2 * h - 1) '' Icc 0 (ε / 2) := by
    ext y
    constructor
    · rintro ⟨h, h0, -⟩
      exact ⟨(y + 1) / 2, ⟨by linarith, by linarith [le_of_abs_le h]⟩, by ring⟩
    · rintro ⟨h, ⟨h0, h1⟩, rfl⟩
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hJ₁ : {y : ℝ | |y - 1| ≤ ε ∧ y ∈ Icc (-1 : ℝ) 1} =
      (fun h => 2 * h - 1) '' Icc (1 - ε / 2) 1 := by
    ext y
    constructor
    · rintro ⟨h, -, h1⟩
      exact ⟨(y + 1) / 2, ⟨by linarith [(abs_le.1 h).1], by linarith⟩, by ring⟩
    · rintro ⟨h, ⟨h0, h1⟩, rfl⟩
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  let T : SkeinDiagram X Y :=
    { graph := G.map contMDiff_slabPoint (LeftInverse.injective cubePoint_slabPoint)
        injective_mfderiv_slabPoint
      free_end := hfree'
      collar := ⟨ε / 2, half_pos hε, by linarith, by
        rw [EmbeddedRibbonGraph.ofGraph_map, RibbonPicture.restrict_map, hG, hsplit, hb, ht, hJ₀,
          hJ₁, ← column_map_cubePoint hX, ← column_map_cubePoint hY, ← RibbonPicture.map_union,
          picture_map_slabPoint]⟩ }
  have hpic : T.picture.map cubePoint = RibbonPicture.ofGraph G :=
    (congrArg (RibbonPicture.map cubePoint) (G.ofGraph_map contMDiff_slabPoint
      (LeftInverse.injective cubePoint_slabPoint) injective_mfderiv_slabPoint)).trans
        (picture_map_cubePoint _)
  exact ⟨T, T, d, Relation.EqvGen.refl _, hpic ▸ ⟨fun z hz => ⟨(hmem z hz).1,
    abs_le.2 (hmem z hz).2.1, (hmem z hz).2.2⟩, hG ▸ hw, RibbonPicture.isOfArcs_ofGraph G⟩, rfl⟩

end Rows

end Canon.Skein.RibbonLevel
