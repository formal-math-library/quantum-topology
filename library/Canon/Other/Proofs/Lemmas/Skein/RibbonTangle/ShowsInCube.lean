import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Layered
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.Placement
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow
import Canon.Other.Proofs.Skein.ModelBox

/-!
# Graphs that show a diagram in the cube of a chart

A ribbon graph in a three-manifold shows a sliced diagram in the cube of a chart when in a column
round the cube its picture is carried by the chart from one that draws the diagram in the cube and
runs straight below and above it. Then the graph meets the boundary of the column in the middle
plane only and each coupon lies in the column or off it.

## Main definitions

* `Canon.Skein.ShowsInCube`

## Main results

* `Canon.Skein.ShowsInCube.side`, `Canon.Skein.ShowsInCube.coupon_side`
* `Canon.Skein.ShowsInCube.mono`, `Canon.Skein.ShowsInCube.map`, `Canon.Skein.ShowsInCube.of_map`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {s t : List (TangleEnd κ)}

/-- In the column of the chart `φ` between the heights `±(1 + δ)` the graph shows what the chart
carries there from the picture `P`, which draws the diagram `d` in the cube and runs straight
below and above it at the places `x` and `x'`. -/
structure ShowsInCube (φ : Space → M) (G : EmbeddedRibbonGraph κ Coupon I M)
    (d : SlicedTangle κ Coupon s t) (δ : ℝ) (x : Fin s.length → ℝ) (x' : Fin t.length → ℝ)
    (P : SpacePicture κ Coupon) : Prop where
  restrict_eq : (RibbonPicture.ofGraph G).restrict (φ '' columnBox (-(1 + δ)) (1 + δ)) = P.map φ
  isDrawing : IsDrawing (P.restrict closedBox) d
  below : IsStraightRow P s x (-(1 + δ)) (-1)
  above : IsStraightRow P t x' 1 (1 + δ)

/-- The cube lies in the column. -/
lemma closedBox_subset_columnBox {δ : ℝ} (hδ : 0 ≤ δ) :
    closedBox ⊆ columnBox (-(1 + δ)) (1 + δ) := fun z hz =>
  ⟨hz 0, hz 2, by linarith [(abs_le.1 (hz 1)).1], by linarith [(abs_le.1 (hz 1)).2]⟩

/-- A column is compact. -/
lemma isCompact_columnBox (a b : ℝ) : IsCompact (columnBox a b) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := (0 : Space))
    (r := 2 + |a| + |b|)).subset fun z hz => ?_)
  · simp only [columnBox, ofPred_and]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_Icc.preimage (by fun_prop)))
  · have h1 : |z 1| ≤ |a| + |b| := abs_le.2
      ⟨by linarith [hz.2.2.1, neg_abs_le a, abs_nonneg b],
        by linarith [hz.2.2.2, le_abs_self b, abs_nonneg a]⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [hz.1, hz.2.1, abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2)]

/-- A point of the column lies in the cube or in one of the two outer parts. -/
lemma mem_closedBox_or_of_mem_columnBox {a b : ℝ} {z : Space} (hz : z ∈ columnBox a b) :
    z ∈ closedBox ∨ z ∈ columnBox a (-1) ∨ z ∈ columnBox 1 b := by
  rcases le_or_gt (z 1) (-1) with h | h
  · exact .inr (.inl ⟨hz.1, hz.2.1, hz.2.2.1, h⟩)
  rcases le_or_gt 1 (z 1) with h' | h'
  · exact .inr (.inr ⟨hz.1, hz.2.1, h', hz.2.2.2⟩)
  · refine .inl fun k => ?_
    fin_cases k
    exacts [hz.1, abs_le.2 ⟨h.le, h'.le⟩, hz.2.1]

/-- A straight row stays one in a shorter part of the column, for a picture that agrees there. -/
lemma IsStraightRow.restrict {P : SpacePicture κ Coupon} {l : List (TangleEnd κ)}
    {x : Fin l.length → ℝ} {a b a' b' : ℝ} (h : IsStraightRow P l x a b) (ha : a ≤ a')
    (hb : b' ≤ b) {U : Set Space} (hU : columnBox a' b' ⊆ U) :
    IsStraightRow (P.restrict U) l x a' b' where
  strictMono := h.strictMono
  abs_lt := h.abs_lt
  coupons := eq_empty_of_forall_notMem fun c hc => by
    obtain ⟨⟨hc, -⟩, p, hp⟩ := hc
    exact h.coupons.subset ⟨hc, p, columnBox_subset ha hb hp⟩
  covered j y hy := by
    obtain ⟨e, he, he'⟩ := h.covered j y ⟨ha.trans hy.1, hy.2.trans hb⟩
    refine ⟨e, ⟨he, ?_⟩, he'⟩
    rw [show e.framed.proj = _ from he']
    exact hU ⟨by simpa using (h.abs_lt j).le, by simp, by simpa using hy⟩
  straight e he hp := h.straight e he.1 (columnBox_subset ha hb hp)

namespace ShowsInCube

variable {φ : Space → M} {G : EmbeddedRibbonGraph κ Coupon I M}
  {d : SlicedTangle κ Coupon s t} {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
  {P : SpacePicture κ Coupon} (h : ShowsInCube φ G d δ x x' P)
include h

/-- The ribbons of the picture lie in the column. -/
theorem ribbon_mem (hφ : Function.Injective φ) {e : RibbonPoint κ (𝓡 3) Space}
    (he : e ∈ P.ribbons) : e.framed.proj ∈ columnBox (-(1 + δ)) (1 + δ) := by
  have h' := (congrArg RibbonPicture.ribbons h.restrict_eq).symm.subset
    (mem_image_of_mem _ he)
  exact hφ.mem_set_image.1 h'.2

/-- The coupons of the picture lie in the cube, away from its sides. -/
theorem coupon_mem (hφ : Function.Injective φ)
    {c : (Icc (0 : ℝ × ℝ) 1 → Space) × CouponLabel κ Coupon} (hc : c ∈ P.coupons)
    (q : Icc (0 : ℝ × ℝ) 1) : |c.1 q 0| < 1 ∧ |c.1 q 1| ≤ 1 ∧ |c.1 q 2| < 1 := by
  obtain ⟨-, p, hp⟩ := (congrArg RibbonPicture.coupons h.restrict_eq).symm.subset
    (mem_image_of_mem (fun c => (φ ∘ c.1, c.2)) hc)
  rcases mem_closedBox_or_of_mem_columnBox (hφ.mem_set_image.1 hp) with hm | hm | hm
  · exact h.isDrawing.1 _ (.inr (mem_iUnion₂.2 ⟨c, ⟨hc, p, hm⟩, q, rfl⟩))
  · exact absurd (h.below.coupons.subset ⟨hc, p, hm⟩) (notMem_empty c)
  · exact absurd (h.above.coupons.subset ⟨hc, p, hm⟩) (notMem_empty c)

/-- A point of the column that the picture covers is inside or in the middle plane. -/
theorem point_side (hφ : Function.Injective φ) (hδ : 0 < δ) {z : Space}
    (hz : z ∈ P.points) : (|z 0| < 1 ∧ |z 1| < 1 + δ ∧ |z 2| < 1) ∨ z 2 = 0 := by
  rcases hz with ⟨e, he, rfl⟩ | hz
  · rcases mem_closedBox_or_of_mem_columnBox (h.ribbon_mem hφ he) with hm | hm | hm
    · obtain ⟨h0, h1, h2⟩ := h.isDrawing.1 _ (.inl ⟨e, ⟨he, hm⟩, rfl⟩)
      exact .inl ⟨h0, h1.trans_lt (by linarith), h2⟩
    · obtain ⟨j, -, h2, -⟩ := h.below.straight e he hm
      exact .inr h2
    · obtain ⟨j, -, h2, -⟩ := h.above.straight e he hm
      exact .inr h2
  · obtain ⟨c, hc, q, rfl⟩ := mem_iUnion₂.1 hz
    obtain ⟨h0, h1, h2⟩ := h.coupon_mem hφ hc q
    exact .inl ⟨h0, h1.trans_lt (by linarith), h2⟩

/-- What the graph covers in the column is covered by the picture. -/
theorem mem_points (hφ : Function.Injective φ) {z : Space}
    (hz : z ∈ columnBox (-(1 + δ)) (1 + δ)) (hG : φ z ∈ G.image) : z ∈ P.points := by
  rw [← hφ.mem_set_image, ← RibbonPicture.points_map (I := 𝓡 3) (J := I) φ P,
    ← h.restrict_eq]
  rw [← RibbonPicture.points_ofGraph] at hG
  rcases hG with ⟨e, he, he'⟩ | hG
  · exact .inl ⟨e, ⟨he, (show e.framed.proj = φ z from he').symm ▸ mem_image_of_mem φ hz⟩, he'⟩
  · obtain ⟨c, hc, q, hq⟩ := mem_iUnion₂.1 hG
    exact .inr (mem_iUnion₂.2 ⟨c, ⟨hc, q, hq ▸ mem_image_of_mem φ hz⟩, q, hq⟩)

/-- The graph meets the boundary of the column in the middle plane only. -/
theorem side (hφ : Function.Injective φ) (hδ : 0 < δ) :
    ∀ z ∈ columnBox (-(1 + δ)) (1 + δ), φ z ∈ G.image →
      (|z 0| < 1 ∧ |z 1| < 1 + δ ∧ |z 2| < 1) ∨ z 2 = 0 :=
  fun _ hz hG => h.point_side hφ hδ (h.mem_points hφ hz hG)

/-- A coupon lies in the cube or off the column. -/
theorem coupon_side (hφ : Function.Injective φ) (c : Fin G.numCoupons) :
    Disjoint (G.coupon c '' Icc 0 1) (φ '' columnBox (-(1 + δ)) (1 + δ)) ∨
      G.coupon c '' Icc 0 1 ⊆ φ '' closedBox := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  obtain ⟨_, ⟨p, hp, rfl⟩, hy⟩ := not_disjoint_iff.1 hn
  obtain ⟨c', hc', e⟩ := (congrArg RibbonPicture.coupons h.restrict_eq).subset
    (show ((fun q : Icc (0 : ℝ × ℝ) 1 => G.coupon c q), G.label c) ∈ _ from
      ⟨⟨c, rfl⟩, ⟨p, hp⟩, hy⟩)
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨h0, h1, h2⟩ := h.coupon_mem hφ hc' ⟨q, hq⟩
  refine ⟨c'.1 ⟨q, hq⟩, fun k => ?_, congrFun (congrArg Prod.fst e) ⟨q, hq⟩⟩
  fin_cases k
  exacts [h0.le, h1, h2.le]

/-- A coupon lies in the column or off it. -/
theorem coupon_column (hφ : Function.Injective φ) (hδ : 0 ≤ δ) (c : Fin G.numCoupons) :
    Disjoint (G.coupon c '' Icc 0 1) (φ '' columnBox (-(1 + δ)) (1 + δ)) ∨
      G.coupon c '' Icc 0 1 ⊆ φ '' columnBox (-(1 + δ)) (1 + δ) :=
  (h.coupon_side hφ c).imp_right
    fun hc => hc.trans (image_mono (closedBox_subset_columnBox hδ))

/-- A graph that agrees in a shorter column with one that shows a diagram shows it there. -/
theorem mono (hφ : Function.Injective φ) {δ' : ℝ} (hδ' : 0 ≤ δ') (hle : δ' ≤ δ)
    {G' : EmbeddedRibbonGraph κ Coupon I M}
    (hG : (RibbonPicture.ofGraph G').restrict (φ '' columnBox (-(1 + δ')) (1 + δ')) =
      (RibbonPicture.ofGraph G).restrict (φ '' columnBox (-(1 + δ')) (1 + δ'))) :
    ShowsInCube φ G' d δ' x x' (P.restrict (columnBox (-(1 + δ')) (1 + δ'))) where
  restrict_eq := by
    rw [hG, ← RibbonPicture.restrict_restrict _
      (image_mono (columnBox_subset (by linarith) (by linarith) :
        columnBox (-(1 + δ')) (1 + δ') ⊆ columnBox (-(1 + δ)) (1 + δ))), h.restrict_eq,
      RibbonPicture.restrict_map, hφ.preimage_image]
  isDrawing := by
    rw [RibbonPicture.restrict_restrict _ (closedBox_subset_columnBox hδ')]
    exact h.isDrawing
  below := h.below.restrict (by linarith) le_rfl (columnBox_subset le_rfl (by linarith))
  above := h.above.restrict le_rfl (by linarith) (columnBox_subset (by linarith) le_rfl)

/-- Along a row the graph runs inside strands of the colours of the ends, when it has no free end
in the column. -/
theorem exists_strand_mem_interior (hφ : Function.Injective φ)
    (hend : ∀ i k m, G.endpoint (i, k) = Sum.inr m →
      G.curve (Sum.inr i) ((k : ℕ) : ℝ) ∉ φ '' columnBox (-(1 + δ)) (1 + δ))
    (hδ : 0 ≤ δ)
    {e : TangleEnd κ} (he : e ∈ s ++ t) {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 1 + δ) :
    ∃ (z : Space) (i : G.Strand) (u : ℝ), |z 0| < 1 ∧ |z 1| = a ∧ z 2 = 0 ∧
      u ∈ interior (G.domain i) ∧ G.curve i u = φ z ∧ G.strandColour i = e.1 := by
  suffices key : ∀ (l : List (TangleEnd κ)) (y : Fin l.length → ℝ) (b c w : ℝ),
      IsStraightRow P l y b c → w ∈ Icc b c → |w| = a → e ∈ l → ∃ (z : Space) (i : G.Strand)
        (u : ℝ), |z 0| < 1 ∧ |z 1| = a ∧ z 2 = 0 ∧ u ∈ interior (G.domain i) ∧
          G.curve i u = φ z ∧ G.strandColour i = e.1 by
    rcases List.mem_append.1 he with he | he
    · exact key s x _ _ (-a) h.below ⟨by linarith, by linarith⟩
        (by rw [abs_neg, abs_of_nonneg (by linarith)]) he
    · exact key t x' _ _ a h.above ⟨ha, ha'⟩ (abs_of_nonneg (by linarith)) he
  intro l y b c w hrow hw hwa hel
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hel
  obtain ⟨p, hp, hpz⟩ := hrow.covered j w hw
  have hcol : p.colour = (l.get j).1 := (hrow.isEnd hw hp hpz).1
  obtain ⟨⟨i, u, hu, r, hr, hpq⟩, -⟩ := (congrArg RibbonPicture.ribbons h.restrict_eq).symm.subset
    (mem_image_of_mem _ hp)
  have hcur : G.curve i u = φ !₂[y j, w, 0] := by
    rw [← hpz]
    exact (congrArg (fun q : RibbonPoint κ I M => q.framed.proj) hpq).symm
  refine ⟨!₂[y j, w, 0], i, u, by simpa using hrow.abs_lt j, by simpa using hwa, by simp, ?_,
    hcur, ((congrArg (fun q : RibbonPoint κ I M => q.colour) hpq).symm.trans hcol :)⟩
  have hcp : ∀ q, φ !₂[y j, w, 0] ∉ G.coupon q '' Icc 0 1 := fun q hq => by
    obtain ⟨v, hv, hv'⟩ := hq
    have hcol' : !₂[y j, w, 0] ∈ columnBox b c := hrow.mem_columnBox j hw
    rcases h.coupon_side hφ q with hd | hd
    · refine disjoint_left.1 hd ⟨v, hv, hv'⟩ (mem_image_of_mem φ ⟨hcol'.1, hcol'.2.1, ?_⟩)
      rw [show (!₂[y j, w, 0] : Space) 1 = w by simp]
      exact abs_le.1 (hwa.le.trans ha')
    · obtain ⟨c', hc', e'⟩ := (congrArg RibbonPicture.coupons h.restrict_eq).subset
        (show ((fun q' : Icc (0 : ℝ × ℝ) 1 => G.coupon q q'), G.label q) ∈ _ from
          ⟨⟨q, rfl⟩, ⟨v, hv⟩, image_mono (closedBox_subset_columnBox hδ) (hd ⟨v, hv, rfl⟩)⟩)
      have hv'' : c'.1 ⟨v, hv⟩ = !₂[y j, w, 0] :=
        hφ ((congrFun (congrArg Prod.fst e') ⟨v, hv⟩).trans hv')
      exact (hrow.coupons.subset ⟨hc', ⟨v, hv⟩, hv''.symm ▸ hcol'⟩).elim
  rcases i with i | i
  · show u ∈ interior univ
    simp
  · change u ∈ Icc (0 : ℝ) 1 at hu
    show u ∈ interior (Icc (0 : ℝ) 1)
    rw [interior_Icc]
    by_contra hn
    have hu' : u = 0 ∨ u = 1 := by
      rcases hu.1.eq_or_lt with h' | h'
      · exact .inl h'.symm
      · exact .inr (hu.2.eq_or_lt.resolve_right fun h'' => hn ⟨h', h''⟩)
    obtain ⟨q, hq⟩ : ∃ q, G.curve (.inr i) u ∈ G.coupon q '' Icc 0 1 := by
      obtain ⟨b, rfl⟩ : ∃ b : Fin 2, ((b : ℕ) : ℝ) = u := by
        rcases hu' with h' | h'
        exacts [⟨0, by simp [h']⟩, ⟨1, by simp [h']⟩]
      rcases hb : G.endpoint (i, b) with ⟨c, p⟩ | e
      · exact ⟨c, _, RibbonLinking.portPoint_mem _ p, (G.attached i b c p hb).2.2.1.symm⟩
      · refine absurd (hcur ▸ mem_image_of_mem φ ?_) (hend i b e hb)
        exact ⟨by simpa using (hrow.abs_lt j).le, by simp,
          by simpa using abs_le.1 (hwa.le.trans ha')⟩
    exact hcp q (hcur ▸ hq)

omit h

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- A graph whose picture is that of one that shows a diagram, moved by an injective map, and more
off the moved column, shows the diagram there. -/
theorem map (h : ShowsInCube φ G d δ x x' P) (hφ : MDifferentiable (𝓡 3) I φ) {j : M → N}
    (hj : Function.Injective j) (hjd : MDifferentiable I J j)
    {G' : EmbeddedRibbonGraph κ Coupon J N} {Q : RibbonPicture κ Coupon J N}
    (hG : RibbonPicture.ofGraph G' = ((RibbonPicture.ofGraph G).map j).union Q)
    (hQ : Disjoint Q.points ((j ∘ φ) '' columnBox (-(1 + δ)) (1 + δ))) :
    ShowsInCube (j ∘ φ) G' d δ x x' P where
  restrict_eq := by
    rw [hG, RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty hQ,
      RibbonPicture.restrict_map, image_comp, hj.preimage_image, h.restrict_eq,
      RibbonPicture.map_map _ hφ hjd]
    exact Prod.ext (union_empty _) (union_empty _)
  isDrawing := h.isDrawing
  below := h.below
  above := h.above

/-- A graph whose image under an injective immersion is the part in a set of one that shows a
diagram there shows the diagram. -/
theorem of_map {φ₀ : Space → N} {j : N → M} (h : ShowsInCube (j ∘ φ₀) G d δ x x' P)
    (hinj : Function.Injective φ₀) (hφ : MDifferentiable (𝓡 3) J φ₀) (hj : Function.Injective j)
    (hjd : MDifferentiable J I j) (hji : ∀ y, Function.Injective (mfderiv J I j y))
    {G' : EmbeddedRibbonGraph κ Coupon J N} {U : Set M} (hU : range j ⊆ U)
    (hG : (RibbonPicture.ofGraph G').map j = (RibbonPicture.ofGraph G).restrict U) :
    ShowsInCube φ₀ G' d δ x x' P where
  restrict_eq := by
    refine RibbonPicture.eq_of_map_eq (I := J) (J := I) hj.injOn (fun y _ => hji y)
      (subset_univ _) (subset_univ _)
      (fun e he => RibbonPicture.proj_direction_ofGraph G' e he.1) ?_ ?_
    · rintro _ ⟨e, he, rfl⟩
      obtain ⟨⟨_, _, -, _, -, hq⟩, -⟩ := (congrArg RibbonPicture.ribbons h.restrict_eq).symm.subset
        (mem_image_of_mem _ he)
      obtain ⟨h1, h2⟩ := Prod.mk.inj hq
      exact congrArg φ₀ (hinj (hj ((congrArg (fun q : TangentBundle I M => q.proj)
        (Prod.mk.inj h2).1).trans (congrArg (fun q : TangentBundle I M => q.proj) h1).symm)))
    · rw [RibbonPicture.map_map _ hφ hjd, ← h.restrict_eq, image_comp,
        ← RibbonPicture.restrict_restrict _ ((image_subset_range j _).trans hU), ← hG,
        RibbonPicture.restrict_map, hj.preimage_image]
  isDrawing := h.isDrawing
  below := h.below
  above := h.above

end Map

end ShowsInCube

end Canon.Skein

end
