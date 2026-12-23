import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RegionClass
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningRows
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CollaredDrawing

/-!
# Collared graphs and their pictures

Whether a graph is collared along an embedded cube depends only on its picture in the closed cube.
A collared graph in an open piece of a manifold has the class in the piece of one that shows a
drawing in the cube, with the same bottom ends.

## Main statements

* `Canon.Skein.RibbonTangle.isCollared_iff`: collaredness in terms of the picture.
* `Canon.Skein.RibbonTangle.IsCollared.exists_drawing_of_subset`: drawings in a piece.
* `Canon.Skein.RibbonTangle.bottom_eq_of_rowPicture`: the bottom ends of a drawing that shows a row
  of strands at the bottom face.
-/

noncomputable section

open Set Function Filter TensorProduct
open scoped Manifold ContDiff Topology
open CategoryTheory

namespace Canon.Skein.RibbonTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {φ : Space → M} {T S : ClosedEmbeddedRibbonGraph κ Coupon I M} {δ : ℝ}

/-- A graph is collared exactly if the ribbon points and coupons of its picture are so. -/
theorem isCollared_iff :
    IsCollared φ T δ ↔ 0 < δ ∧
      (∀ d ∈ (RibbonPicture.ofGraph T.1).ribbons, ∀ z ∈ closedBox, d.framed.proj = φ z →
        |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1 ∧ (z 1 ≤ -1 + δ → z 2 = 0 ∧ ∃ v w : Space,
          (d.direction.2 : E) = mfderiv (𝓡 3) I φ z v ∧
          (d.framed.2 : E) = mfderiv (𝓡 3) I φ z w ∧
          v 1 ≠ 0 ∧ w 2 = 0 ∧ 0 < v 0 * w 1 - v 1 * w 0)) ∧
      ∀ c ∈ (RibbonPicture.ofGraph T.1).coupons, ∀ p, ∀ z ∈ closedBox, c.1 p = φ z →
        z ∈ modelBox ∧ -1 + δ < z 1 := by
  constructor
  · refine fun h => ⟨h.pos, ?_, ?_⟩
    · rintro d ⟨e, t, ht, r, hr, rfl⟩ z hz he
      obtain ⟨h0, h2, h1⟩ := h.strand_mem e t ht z hz he
      refine ⟨h0, h2, h1, fun hle => ?_⟩
      obtain ⟨hz2, v, w, hv, hw, hv1, hw2, hpos⟩ := h.collar e t ht z hz he hle
      let L : Space →L[ℝ] E := mfderiv (𝓡 3) I φ z
      refine ⟨hz2, r • v, w, ?_, hw, ?_, hw2, ?_⟩
      · show (r • (T.1.velocity e t : E) : E) = L (r • v)
        rw [map_smul]
        exact congrArg (r • ·) hv
      · simp [hr.ne', hv1]
      · have := mul_pos hr hpos
        simp only [PiLp.smul_apply, smul_eq_mul]
        linarith
    · rintro _ ⟨c, rfl⟩ p z hz he
      exact h.coupon_mem c p p.2 z hz he
  · rintro ⟨hpos, hrib, hcoup⟩
    have key : ∀ e, ∀ t ∈ T.1.domain e,
        ((T.1.band e t, ⟨T.1.curve e t, (1 : ℝ) • T.1.velocity e t⟩, T.1.strandColour e) :
          RibbonPoint κ I M) ∈ (RibbonPicture.ofGraph T.1).ribbons :=
      fun e t ht => ⟨e, t, ht, 1, one_pos, rfl⟩
    refine ⟨hpos, fun e t ht z hz he => ?_, fun e t ht z hz he hle => ?_,
      fun c p hp z hz he => hcoup _ ⟨c, rfl⟩ ⟨p, hp⟩ z hz he⟩
    · obtain ⟨h0, h2, h1, -⟩ := hrib _ (key e t ht) z hz he
      exact ⟨h0, h2, h1⟩
    · obtain ⟨hz2, v, w, hv, hw, hrest⟩ := (hrib _ (key e t ht) z hz he).2.2.2 hle
      exact ⟨hz2, v, w, (one_smul ℝ (T.1.velocity e t : E)).symm.trans hv, hw, hrest⟩

/-- Collaredness depends only on the picture in the closed cube. -/
theorem IsCollared.of_restrict_eq (hS : IsCollared φ S δ)
    (h : (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox) =
      (RibbonPicture.ofGraph S.1).restrict (φ '' closedBox)) : IsCollared φ T δ := by
  obtain ⟨hpos, hrib, hcoup⟩ := isCollared_iff.1 hS
  refine isCollared_iff.2 ⟨hpos, fun d hd z hz he => ?_, fun c hc p z hz he => ?_⟩
  · exact hrib d ((Set.ext_iff.1 (congrArg Prod.fst h) d).1 ⟨hd, he ▸ mem_image_of_mem φ hz⟩).1
      z hz he
  · exact hcoup c ((Set.ext_iff.1 (congrArg Prod.snd h) c).1
      ⟨hc, p, he ▸ mem_image_of_mem φ hz⟩).1 p z hz he

/-- A drawing whose picture shows at the bottom face a row of strands has the ends of the row. -/
theorem bottom_eq_of_rowPicture {P : SpacePicture κ Coupon} {s t s' : List (TangleEnd κ)}
    {d : SlicedTangle κ Coupon s t} (hd : IsDrawing P d) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν)
    {x : Fin s'.length → ℝ} (hx : StrictMono x) (hx1 : ∀ i, x i ∈ Ioo (-1 : ℝ) 1)
    (h : P.restrict (bottomSlab ε) = (rowPicture s' hν x).restrict (bottomSlab ε)) :
    s = s' := by
  have hrow : IsWordPicture (rowPicture (Coupon := Coupon) s' hν x) [] s' (-1) 1 :=
    isWordPicture_nil_stepPicture id ⟨fun i => ⟨rfl, by norm_num [StepStrand.vertical],
      by norm_num [StepStrand.vertical]⟩, fun i j hij y _ => hx hij⟩
      (fun i _ _ => ⟨i, rfl⟩) fun c => c.elim
  obtain ⟨c, hc, hP⟩ := exists_hasEnds (by norm_num) hd.2.1 d.isPath
  obtain ⟨c', hc', hR⟩ := exists_hasEnds (t := s') (by norm_num) hrow rfl
  obtain ⟨y, hy1, hy2⟩ := exists_between
    (lt_min (lt_min hc.1 hc'.1) (show (-1 : ℝ) < min (-1 + ε) 1 by
      exact lt_min (by linarith) (by norm_num)))
  simp only [lt_min_iff] at hy2
  have hy : ∀ z : Space, z 1 = y → |z 1| ≤ 1 ∧ z 1 ≤ -1 + ε := fun z hz => by
    rw [hz]
    exact ⟨abs_le.2 ⟨hy1.le, hy2.2.2.le⟩, hy2.2.1.le⟩
  have hPslab : ∀ z ∈ P.ribbonSet, z 1 = y → z ∈ bottomSlab ε := fun z hz hzy => by
    obtain ⟨h0, -, h2⟩ := hd.1 z (.inl hz)
    refine ⟨fun j => ?_, (hy z hzy).2⟩
    fin_cases j
    exacts [h0.le, (hy z hzy).1, h2.le]
  have hRslab : ∀ z ∈ (rowPicture (Coupon := Coupon) s' hν x).ribbonSet, z 1 = y →
      z ∈ bottomSlab ε := fun z hz hzy => by
    obtain ⟨i, u, -, rfl⟩ := (mem_ribbonSet_stepPicture _ _).1 hz
    refine ⟨fun j => ?_, (hy _ hzy).2⟩
    fin_cases j
    · exact abs_le.2 ⟨(hx1 i).1.le, (hx1 i).2.le⟩
    · exact (hy _ hzy).1
    · simp [StepStrand.vertical, StepStrand.point]
  have key : ∀ {A B : SpacePicture κ Coupon},
      A.restrict (bottomSlab ε) = B.restrict (bottomSlab ε) →
      (∀ z ∈ A.ribbonSet, z 1 = y → z ∈ bottomSlab ε) → ∀ d ∈ A.ribbons,
        d.framed.proj 1 = y → d ∈ B.ribbons := fun hAB hA d hd hdy =>
    ((Set.ext_iff.1 (congrArg Prod.fst hAB) d).1 ⟨hd, hA _ ⟨d, hd, rfl⟩ hdy⟩).1
  have hset : {z ∈ P.ribbonSet | z 1 = y} =
      {z ∈ (rowPicture (Coupon := Coupon) s' hν x).ribbonSet | z 1 = y} := by
    ext z
    constructor <;> rintro ⟨⟨e, he, rfl⟩, hzy⟩
    exacts [⟨⟨e, key h hPslab e he hzy, rfl⟩, hzy⟩, ⟨⟨e, key h.symm hRslab e he hzy, rfl⟩, hzy⟩]
  have hR' := (hR y ⟨hy1, hy2.1.2⟩).congr (Q := P) (hset ▸ fun z hz => hz.1) fun e he hm =>
    ⟨e, key h hPslab e he hm.2, rfl, rfl, 1, one_pos, (one_mul _).symm⟩
  exact (hP y ⟨hy1, hy2.1.1⟩).unique (hset ▸ hR')

/-- Tangles isotopic relative to their free ends have as many coupons. -/
lemma RelIsotopic.numCoupons_eq {G G' : Tangle κ Coupon} (h : RelIsotopic G G') :
    G.numCoupons = G'.numCoupons := by
  induction h with
  | rel S S' h =>
    obtain ⟨m⟩ := h
    obtain ⟨-, -, eC, -⟩ := m.exists_equiv_one
    exact Fin.equiv_iff_eq.1 ⟨eC⟩
  | refl S => rfl
  | symm S S' _ ih => exact ih.symm
  | trans S S' S'' _ _ ih ih' => exact ih.trans ih'

section Cube

variable [FiniteDimensional ℝ E] [T2Space M] {o : ManifoldOrientation I M} {G : Tangle κ Coupon}

/-- In the closed cube a collared graph shows the whole image of a tangle cut out of it. -/
lemma IsCutOut.restrict_closedBox_eq (h : IsCutOut φ T G) (hφ : IsPositiveEmbedding o φ)
    (hT : IsCollared φ T δ) {δ' : ℝ} (hG : IsBoxed G δ') :
    (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox) =
      (RibbonPicture.ofGraph G).map φ := by
  have heq := h.union_eq_closed hφ hT hG hG (Relation.EqvGen.refl G)
  rw [← h.restrict_ofGraph_eq, RibbonPicture.union_restrict_compl] at heq
  refine Prod.ext (Set.ext fun x => ⟨?_, ?_⟩) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨hx, hK⟩
    exact ((Set.ext_iff.1 (congrArg Prod.fst heq) x).1 hx).resolve_left fun h' => h'.2 hK
  · intro hx
    refine ⟨(Set.ext_iff.1 (congrArg Prod.fst heq) x).2 (.inr hx), ?_⟩
    obtain ⟨_, ⟨e, t, ht, r, -, rfl⟩, rfl⟩ := hx
    refine mem_image_of_mem φ fun j => ?_
    obtain ⟨h0, h1, h1', h2⟩ := hG.curve_mem e ht
    fin_cases j
    exacts [h0.le, abs_le.2 ⟨h1, h1'⟩, h2.le]
  · rintro ⟨hx, p, hp⟩
    refine ((Set.ext_iff.1 (congrArg Prod.snd heq) x).1 hx).resolve_left fun h' => ?_
    exact (hT.disjoint_points h).notMem_of_mem_left (.inr (mem_iUnion₂.2 ⟨x, h', p, rfl⟩)) hp
  · intro hx
    refine ⟨(Set.ext_iff.1 (congrArg Prod.snd heq) x).2 (.inr hx), ?_⟩
    obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hx
    exact ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, mem_image_of_mem φ
      (modelBox_subset_closedBox (hG.coupon_mem c _ (left_mem_Icc.2 zero_le_one)).1)⟩

end Cube

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A graph whose image under an immersion is collared is collared in coordinates that factor
through it. -/
lemma IsCollared.of_map {f : M → N} (hf : ContMDiff I J ∞ f)
    (himm : ∀ x, Injective (mfderiv I J f x)) (hφ : ContMDiff (𝓡 3) I ∞ φ)
    {T' : ClosedEmbeddedRibbonGraph κ Coupon J N}
    (hpic : RibbonPicture.ofGraph T'.1 = (RibbonPicture.ofGraph T.1).map f)
    (h : IsCollared (f ∘ φ) T' δ) : IsCollared φ T δ := by
  obtain ⟨hpos, hrib, hcoup⟩ := isCollared_iff.1 h
  refine isCollared_iff.2 ⟨hpos, fun d hd z hz he => ?_, fun c hc p z hz he => ?_⟩
  · obtain ⟨h0, h2, h1, hcol⟩ := hrib _
      ((Set.ext_iff.1 (congrArg Prod.fst hpic) _).2 ⟨d, hd, rfl⟩) z hz (congrArg f he)
    refine ⟨h0, h2, h1, fun hle => ?_⟩
    obtain ⟨hz2, v, w, hv, hw, hrest⟩ := hcol hle
    have he' : d.direction.proj = φ z := by
      obtain ⟨e, t, ht, r, hr, rfl⟩ := hd
      exact he
    let L : E →L[ℝ] E' := mfderiv I J f (φ z)
    let D : Space →L[ℝ] E := mfderiv (𝓡 3) I φ z
    have hcomp : ∀ u : Space, (mfderiv (𝓡 3) J (f ∘ φ) z u : E') = L (D u) := fun u =>
      DFunLike.congr_fun (mfderiv_comp z (hf.mdifferentiableAt (by simp))
        (hφ.mdifferentiableAt (by simp))) u
    refine ⟨hz2, v, w, ?_, ?_, hrest⟩
    · refine himm (φ z) (Eq.trans ?_ (hv.trans (hcomp v)))
      show _ = (mfderiv I J f d.direction.proj d.direction.2 : E')
      rw [he']
    · refine himm (φ z) (Eq.trans ?_ (hw.trans (hcomp w)))
      show _ = (mfderiv I J f d.framed.proj d.framed.2 : E')
      rw [he]
  · exact hcoup _ ((Set.ext_iff.1 (congrArg Prod.snd hpic) _).2 ⟨c, hc, rfl⟩) p z hz
      (congrArg f he)

end Map

section Piece

variable [FiniteDimensional ℝ E] [T2Space M] {o : ManifoldOrientation I M} {R : Type*}
  [CommRing R] {K : Type*} [Field K] [Algebra R K]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]
  {U : TopologicalSpace.Opens M} {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}

/-- A collared graph in a piece has the class in the piece of a graph of the piece that consists
of the old one off the closed cube and the image of a drawing with nothing on the top, which shows
the old graph near the bottom face and has no coupons if the old one has none in the cube. -/
theorem IsCollared.exists_drawing_of_subset (hT : IsCollared φ T δ)
    (hφ : IsPositiveEmbedding o φ) (hφU : ∀ z, φ z ∈ U) (hTU : T.1.image ⊆ U) :
    ∃ (G : Tangle V (CouponColour V)) (δ' : ℝ) (s : List (TangleEnd V))
      (d : SlicedTangle V (CouponColour V) s [])
      (T' : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) (hT' : T'.1.image ⊆ U) (ε : ℝ),
      0 < ε ∧ IsBoxed G δ' ∧ IsDrawing (RibbonPicture.ofGraph G) d ∧
      HasEnds (RibbonPicture.ofGraph G) (levelSet G (-1)) s ∧
      (∀ x ∈ (RibbonPicture.ofGraph G).ribbons,
        |x.framed.proj 1| = 1 → coord 1 x.direction ≠ 0) ∧
      Disjoint ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).points (φ '' closedBox) ∧
      RibbonPicture.ofGraph T'.1 =
        ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).union
          ((RibbonPicture.ofGraph G).map φ) ∧
      RibbonSkeinModule.classIn o R K U T hTU = RibbonSkeinModule.classIn o R K U T' hT' ∧
      (RibbonPicture.ofGraph T.1).restrict (φ '' bottomSlab ε) =
        ((RibbonPicture.ofGraph G).restrict (bottomSlab ε)).map φ ∧
      (((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)).coupons = ∅ →
        (RibbonPicture.ofGraph G).coupons = ∅) := by
  set φU : Space → U := fun z => ⟨φ z, hφU z⟩
  have hs : ContMDiff (𝓡 3) I ∞ φU := fun z =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U φU univ z).1 (hφ.2.1 z).contMDiffWithinAt
  have hval : ContMDiff I I ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have himm := injective_mfderiv_opens_val_of_isManifold (I := I) U
  have hφ' : IsPositiveEmbedding (o.restrict U) φU :=
    hφ.of_comp (f := (Subtype.val : U → M)) (φ := φU) hs hval Subtype.val_injective
      (o.isOrientationPreserving_restrict U)
  set x := (T.exists_map_val U hTU).choose
  have hpic : RibbonPicture.ofGraph T.1 = (RibbonPicture.ofGraph x.1).map Subtype.val :=
    (EmbeddedRibbonGraph.HasPieces.ofGraph_eq (T.exists_map_val U hTU).choose_spec).symm.trans
      (EmbeddedRibbonGraph.ofGraph_map x.1 hval Subtype.val_injective himm)
  have hx : IsCollared φU x δ := hT.of_map (φ := φU) hval himm hs hpic
  obtain ⟨G₀, δ₀, hbox, hcut⟩ := hx.exists_isCutOut hφ'
  obtain ⟨G, δ', s, d, hrel, hG, hd, hends⟩ :=
    hbox.exists_drawing_of_top_empty (hcut.levelSet_one_eq_empty hx hbox)
  obtain ⟨x', hiso, -, heq⟩ := hcut.exists_glued hrel
  have hpic' := heq.trans (hcut.union_eq_closed hφ' hx hbox hG hrel)
  have himg : (Subtype.val : U → M) '' (φU '' closedBox) = φ '' closedBox := image_image ..
  have hmm : ∀ P : SpacePicture V (CouponColour V),
      (P.map φU : RibbonPicture V (CouponColour V) I U).map Subtype.val =
        (P.map φ : RibbonPicture V (CouponColour V) I M) := fun P =>
    RibbonPicture.map_map P (hs.mdifferentiable (by simp)) (hval.mdifferentiable (by simp))
  have hK : (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox) =
      (RibbonPicture.ofGraph G₀).map φ := by
    rw [hpic, RibbonPicture.restrict_map, ← himg, preimage_image_eq _ Subtype.val_injective,
      hcut.restrict_closedBox_eq hφ' hx hbox, hmm]
  obtain ⟨ε, hε, hstrip⟩ := hrel.exists_restrict_eq
  obtain ⟨G₁, -, -, hcut₁⟩ := hT.exists_isCutOut hφ
  refine ⟨G, δ', s, d, pieceGraph x', image_pieceGraph_subset x', ε / 2, half_pos hε, hG, hd,
    hends, fun y hy => hG.transversal hy, hT.disjoint_points hcut₁, ?_, ?_, ?_, ?_⟩
  · show RibbonPicture.ofGraph (x'.1.map hval Subtype.val_injective himm) = _
    rw [EmbeddedRibbonGraph.ofGraph_map, hpic', RibbonPicture.map_union, hmm, hpic,
      RibbonPicture.restrict_map, ← himg, preimage_compl,
      preimage_image_eq _ Subtype.val_injective]
  · exact (RibbonSkeinModule.classOver_eq_of_isIsotopic hiso).trans
      (RibbonSkeinModule.classOver_eq_classIn x' _ (EmbeddedRibbonGraph.hasPieces_self _))
  · have hsub : bottomSlab (ε / 2) ⊆ bottomStrip ε := fun z hz =>
      show z 1 < -1 + ε by linarith [hz.2]
    have hss : φ '' bottomSlab (ε / 2) ⊆ φ '' closedBox := image_mono fun z hz => hz.1
    rw [restrict_eq_of_subset hsub hstrip]
    calc (RibbonPicture.ofGraph T.1).restrict (φ '' bottomSlab (ε / 2))
      _ = ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)).restrict
            (φ '' bottomSlab (ε / 2)) := Prod.ext
          (Set.ext fun _ => ⟨fun h => ⟨⟨h.1, hss h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩)
          (Set.ext fun _ => ⟨fun ⟨hc, p, hp⟩ => ⟨⟨hc, p, hss hp⟩, p, hp⟩,
            fun h => ⟨h.1.1, h.2⟩⟩)
      _ = _ := by rw [hK, RibbonPicture.restrict_map, preimage_image_eq _ hφ.1.injective]
  · intro h0
    rw [hK] at h0
    have hG0 : (RibbonPicture.ofGraph G₀).coupons = ∅ := image_eq_empty.1 h0
    refine range_eq_empty_iff.2 ?_
    have : IsEmpty (Fin G₀.numCoupons) := range_eq_empty_iff.1 hG0
    exact hrel.numCoupons_eq ▸ this

end Piece

end Canon.Skein.RibbonTangle

end
