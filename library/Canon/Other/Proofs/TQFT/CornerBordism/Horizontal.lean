import Canon.Other.Proofs.Lemmas.Manifold.Glue.Faces
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Faces

/-!
# Horizontal composition of bordisms with corners

A bordism with corners over bordisms from `X` to `Y` and one over bordisms from `Y` to `Z` are
glued along their sides over `Y`. The bottom and top of the result are the composites of the two
bottoms and of the two tops.

## Main definitions

* `Canon.CornerBordism.hcomp M N`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y Z : ClosedOrientedManifold d} {W W' : Bordism X Y} {V V' : Bordism Y Z}

/-- The gluing datum of two bordisms with corners along their common side. -/
def hgluing (M : CornerBordism W W') (N : CornerBordism V V') :
    CollarGluing (collarModel d) (Y.carrier × Icc (0 : ℝ) 1) M.carrier N.carrier where
  collar₁ := M.outSide
  collar₂ := N.inSide
  injective₁ := M.isOpenEmbedding_outSide.injective
  injective₂ := N.isOpenEmbedding_inSide.injective
  isLocalDiffeomorph₁ := M.isLocalDiffeomorph_outSide
  isLocalDiffeomorph₂ := N.isLocalDiffeomorph_inSide
  isClosed₁ :=
    (isCompact_range (M.isOpenEmbedding_outSide.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  isClosed₂ :=
    (isCompact_range (N.isOpenEmbedding_inSide.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed

/-- The orientation of the glued manifold, extending those of the two bordisms with corners. -/
def hcompOrientation (M : CornerBordism W W') (N : CornerBordism V V') :
    ManifoldOrientation (cornerModel d) (M.hgluing N).Space :=
  (M.hgluing N).orientation M.isOrientationPreserving_outSide N.isOrientationReversing_inSide

/-- The two bottoms glued: a face of the horizontal composite. -/
def botFace (M : CornerBordism W W') (N : CornerBordism V V') :
    CollarGluing.FaceData (W.gluing V) (M.hgluing N) :=
  ⟨(cylinderCollarBot Y.carrier, M.botCollar, N.botCollar),
    isOpenEmbedding_cylinderCollarBot.injective,
    isLocalDiffeomorph_cylinderCollarBot,
    M.isOpenEmbedding_botCollar.injective,
    N.isOpenEmbedding_botCollar.injective,
    M.isLocalDiffeomorph_botCollar,
    N.isLocalDiffeomorph_botCollar,
    M.botCollar_outCollar,
    N.botCollar_inCollar,
    (fun _ ha ⟨⟨y, _⟩, hw⟩ ↦ ha ⟨y, (M.botCollar_eq_outSide hw.symm).2.symm⟩),
    (fun _ hb ⟨⟨y, _⟩, hw⟩ ↦ hb ⟨y, (N.botCollar_eq_inSide hw.symm).2.symm⟩)⟩

/-- The two tops glued: a face of the horizontal composite. -/
def topFace (M : CornerBordism W W') (N : CornerBordism V V') :
    CollarGluing.FaceData (W'.gluing V') (M.hgluing N) :=
  ⟨(cylinderCollarTop Y.carrier, M.topCollar, N.topCollar),
    cylinderCollarTop_injective,
    isLocalDiffeomorph_cylinderCollarTop,
    M.isOpenEmbedding_topCollar.injective,
    N.isOpenEmbedding_topCollar.injective,
    M.isLocalDiffeomorph_topCollar,
    N.isLocalDiffeomorph_topCollar,
    M.topCollar_outCollar,
    N.topCollar_inCollar,
    (fun _ ha ⟨⟨y, _⟩, hw⟩ ↦ ha ⟨y, (M.topCollar_eq_outSide hw.symm).2.symm⟩),
    (fun _ hb ⟨⟨y, _⟩, hw⟩ ↦ hb ⟨y, (N.topCollar_eq_inSide hw.symm).2.symm⟩)⟩

theorem exists_botWidth (M : CornerBordism W W') (N : CornerBordism V V') : ∃ δ > 0,
    (∀ y r s, halfLineCoord r < δ → halfLineCoord s < δ →
      M.botCollar (W.outCollar (y, r), s) = M.outSide (cylinderCollarBot Y.carrier (y, s), r) ∧
      N.botCollar (V.inCollar (y, r), s) = N.inSide (cylinderCollarBot Y.carrier (y, s), r)) ∧
    ∀ s, halfLineCoord s < δ →
      (∀ a ∈ (W.gluing V).away₁, M.botCollar (a, s) ∈ (M.hgluing N).away₁) ∧
      ∀ b ∈ (W.gluing V).away₂, N.botCollar (b, s) ∈ (M.hgluing N).away₂ :=
  (botFace M N).exists_isWidth

theorem exists_topWidth (M : CornerBordism W W') (N : CornerBordism V V') : ∃ δ > 0,
    (∀ y r s, halfLineCoord r < δ → halfLineCoord s < δ →
      M.topCollar (W'.outCollar (y, r), s) = M.outSide (cylinderCollarTop Y.carrier (y, s), r) ∧
      N.topCollar (V'.inCollar (y, r), s) = N.inSide (cylinderCollarTop Y.carrier (y, s), r)) ∧
    ∀ s, halfLineCoord s < δ →
      (∀ a ∈ (W'.gluing V').away₁, M.topCollar (a, s) ∈ (M.hgluing N).away₁) ∧
      ∀ b ∈ (W'.gluing V').away₂, N.topCollar (b, s) ∈ (M.hgluing N).away₂ :=
  (topFace M N).exists_isWidth

/-- The collar of the composite bottom: the two bottom collars, shrunk. -/
def hcompBot (M : CornerBordism W W') (N : CornerBordism V V')
    (p : (W.comp V).Collar) : (M.hgluing N).Space :=
  (W.gluing V).desc
    (fun a ↦ (M.hgluing N).inl (M.botCollar (a, shrinkCoord (M.exists_botWidth N).choose p.2)))
    (fun b ↦ (M.hgluing N).inr (N.botCollar (b, shrinkCoord (M.exists_botWidth N).choose p.2)))
    (fun y ↦ congrArg (fun q ↦ (botFace M N).collar (q, p.2)) ((W.gluing V).inl_collar_zero y))
    p.1

/-- The collar of the composite top: the two top collars, shrunk. -/
def hcompTop (M : CornerBordism W W') (N : CornerBordism V V')
    (p : (W'.comp V').Collar) : (M.hgluing N).Space :=
  (W'.gluing V').desc
    (fun a ↦ (M.hgluing N).inl (M.topCollar (a, shrinkCoord (M.exists_topWidth N).choose p.2)))
    (fun b ↦ (M.hgluing N).inr (N.topCollar (b, shrinkCoord (M.exists_topWidth N).choose p.2)))
    (fun y ↦ congrArg (fun q ↦ (topFace M N).collar (q, p.2)) ((W'.gluing V').inl_collar_zero y))
    p.1

theorem inSide_mem_hgluing_away₁ (M : CornerBordism W W') (N : CornerBordism V V')
    (p : X.SideCollar) : M.inSide p ∈ (M.hgluing N).away₁ :=
  fun ⟨_, h⟩ ↦ disjoint_left.1 M.disjoint_sides ⟨p, rfl⟩ ⟨_, h⟩

theorem outSide_mem_hgluing_away₂ (M : CornerBordism W W') (N : CornerBordism V V')
    (p : Z.SideCollar) : N.outSide p ∈ (M.hgluing N).away₂ :=
  fun ⟨_, h⟩ ↦ disjoint_left.1 N.disjoint_sides ⟨_, h⟩ ⟨p, rfl⟩

theorem hcomp_boundary_eq (M : CornerBordism W W') (N : CornerBordism V V') :
    (cornerModel d).boundary (M.hgluing N).Space =
      (M.hcompBot N '' {p | p.2 = 0} ∪ M.hcompTop N '' {p | p.2 = 0}) ∪
      (((M.hgluing N).inl ∘ M.inSide) '' {p | p.2 = 0} ∪
        ((M.hgluing N).inr ∘ N.outSide) '' {p | p.2 = 0}) := by
  set G := M.hgluing N with hG
  have hin : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ (G.inl ∘ M.inSide) :=
    fun p ↦ IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := G.Space)
      (M.isLocalDiffeomorph_inSide p)
      (G.isLocalDiffeomorphAt_inl (M.inSide_mem_hgluing_away₁ N p))
  have hout : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ (G.inr ∘ N.outSide) :=
    fun p ↦ IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := G.Space)
      (N.isLocalDiffeomorph_outSide p)
      (G.isLocalDiffeomorphAt_inr (M.outSide_mem_hgluing_away₂ N p))
  have hbl : ∀ a, G.inl (M.botCollar (a, 0)) ∈ (botFace M N).collar '' {p | p.2 = 0} := fun a ↦
    ⟨((W.gluing V).inl a, 0), rfl, (botFace M N).collar_zero_inl a⟩
  have hbr : ∀ a, G.inr (N.botCollar (a, 0)) ∈ (botFace M N).collar '' {p | p.2 = 0} := fun a ↦
    ⟨((W.gluing V).inr a, 0), rfl, (botFace M N).collar_zero_inr a⟩
  have htl : ∀ a, G.inl (M.topCollar (a, 0)) ∈ (topFace M N).collar '' {p | p.2 = 0} := fun a ↦
    ⟨((W'.gluing V').inl a, 0), rfl, (topFace M N).collar_zero_inl a⟩
  have htr : ∀ a, G.inr (N.topCollar (a, 0)) ∈ (topFace M N).collar '' {p | p.2 = 0} := fun a ↦
    ⟨((W'.gluing V').inr a, 0), rfl, (topFace M N).collar_zero_inr a⟩
  have hY : ∀ q : Y.carrier × Icc (0 : ℝ) 1, (collarModel d).IsBoundaryPoint q →
      (∃ y, q = (y, ⟨0, by norm_num⟩)) ∨ ∃ y, q = (y, ⟨1, by norm_num⟩) := fun q hq ↦ by
    change q ∈ (collarModel d).boundary _ at hq
    rw [boundary_cylinder] at hq
    rcases hq with ⟨y, h⟩ | ⟨y, h⟩
    · exact Or.inl ⟨y, by rw [← h]; exact cylinderCollarBot_zero y⟩
    · exact Or.inr ⟨y, by rw [← h]; exact cylinderCollarTop_zero y⟩
  refine Subset.antisymm (fun p hp ↦ ?_) ?_
  · rcases G.exists_of_isBoundaryPoint hp with ⟨w, rfl, hw, hwy⟩ | ⟨w, rfl, hw, hwy⟩
    · change w ∈ (cornerModel d).boundary M.carrier at hw
      rw [M.boundary_eq] at hw
      rcases hw with (⟨⟨a, t⟩, ht, rfl⟩ | ⟨⟨a, t⟩, ht, rfl⟩) | (⟨q, hq, rfl⟩ | ⟨⟨a, t⟩, ht, rfl⟩)
      · obtain rfl : t = 0 := ht
        exact Or.inl (Or.inl (hbl a))
      · obtain rfl : t = 0 := ht
        exact Or.inl (Or.inr (htl a))
      · exact Or.inr (Or.inl ⟨q, hq, rfl⟩)
      · obtain rfl : t = 0 := ht
        rcases hY a (hwy a rfl) with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · rw [← M.botCollar_outCollar_zero]; exact Or.inl (Or.inl (hbl _))
        · rw [← M.topCollar_outCollar_zero]; exact Or.inl (Or.inr (htl _))
    · change w ∈ (cornerModel d).boundary N.carrier at hw
      rw [N.boundary_eq] at hw
      rcases hw with (⟨⟨a, t⟩, ht, rfl⟩ | ⟨⟨a, t⟩, ht, rfl⟩) | (⟨⟨a, t⟩, ht, rfl⟩ | ⟨q, hq, rfl⟩)
      · obtain rfl : t = 0 := ht
        exact Or.inl (Or.inl (hbr a))
      · obtain rfl : t = 0 := ht
        exact Or.inl (Or.inr (htr a))
      · obtain rfl : t = 0 := ht
        rcases hY a (hwy a rfl) with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · rw [← N.botCollar_inCollar_zero]; exact Or.inl (Or.inl (hbr _))
        · rw [← N.topCollar_inCollar_zero]; exact Or.inl (Or.inr (htr _))
      · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
  · exact union_subset (union_subset
      (show (botFace M N).collar '' _ ⊆ _ from
        image_zero_subset_boundary (botFace M N).isLocalDiffeomorph_collar)
      (show (topFace M N).collar '' _ ⊆ _ from
        image_zero_subset_boundary (topFace M N).isLocalDiffeomorph_collar))
      (union_subset (image_zero_subset_boundary hin) (image_zero_subset_boundary hout))

/-- The horizontal composite of two bordisms with corners: the second glued to the first along
their sides over the common object, with bottom and top the composites of bottoms and tops.

-/
def hcomp (M : CornerBordism W W') (N : CornerBordism V V') :
    CornerBordism (W.comp V) (W'.comp V') where
  carrier := (M.hgluing N).Space
  orientation := M.hcompOrientation N
  botCollar := M.hcompBot N
  topCollar := M.hcompTop N
  inSide := (M.hgluing N).inl ∘ M.inSide
  outSide := (M.hgluing N).inr ∘ N.outSide
  isOpenEmbedding_botCollar := (botFace M N).isOpenEmbedding_collar
  isOpenEmbedding_topCollar := (topFace M N).isOpenEmbedding_collar
  isOpenEmbedding_inSide := (IsLocalDiffeomorph.isOpenEmbedding fun p ↦
    IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (M.hgluing N).Space)
      (M.isLocalDiffeomorph_inSide p)
      ((M.hgluing N).isLocalDiffeomorphAt_inl (M.inSide_mem_hgluing_away₁ N p)))
    ((M.hgluing N).inl_injective.comp M.isOpenEmbedding_inSide.injective)
  isOpenEmbedding_outSide := (IsLocalDiffeomorph.isOpenEmbedding fun p ↦
    IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (M.hgluing N).Space)
      (N.isLocalDiffeomorph_outSide p)
      ((M.hgluing N).isLocalDiffeomorphAt_inr (M.outSide_mem_hgluing_away₂ N p)))
    ((M.hgluing N).inr_injective.comp N.isOpenEmbedding_outSide.injective)
  isLocalDiffeomorph_botCollar := (botFace M N).isLocalDiffeomorph_collar
  isLocalDiffeomorph_topCollar := (topFace M N).isLocalDiffeomorph_collar
  isLocalDiffeomorph_inSide := fun p ↦
    IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (M.hgluing N).Space)
      (M.isLocalDiffeomorph_inSide p)
      ((M.hgluing N).isLocalDiffeomorphAt_inl (M.inSide_mem_hgluing_away₁ N p))
  isLocalDiffeomorph_outSide := fun p ↦
    IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (M.hgluing N).Space)
      (N.isLocalDiffeomorph_outSide p)
      ((M.hgluing N).isLocalDiffeomorphAt_inr (M.outSide_mem_hgluing_away₂ N p))
  isOrientationPreserving_botCollar :=
    (botFace M N).isOrientationPreserving_collar
      (hc₁ := W.isOrientationPreserving_gluing₁ V) (hc₂ := W.isOrientationReversing_gluing₂ V)
      (oM := M.orientation) (oN := N.orientation) (oT := M.hcompOrientation N)
      M.isOrientationPreserving_botCollar N.isOrientationPreserving_botCollar
      (fun _ hw ↦ (M.hgluing N).preservesOrientationAt_inl hw)
      (fun _ hw ↦ (M.hgluing N).preservesOrientationAt_inr hw)
  isOrientationReversing_topCollar :=
    (topFace M N).isOrientationPreserving_collar
      (hc₁ := W'.isOrientationPreserving_gluing₁ V') (hc₂ := W'.isOrientationReversing_gluing₂ V')
      (oM := -M.orientation) (oN := -N.orientation) (oT := -M.hcompOrientation N)
      M.isOrientationReversing_topCollar N.isOrientationReversing_topCollar
      (fun _ hw ↦ preservesOrientationAt_neg_neg_iff.2
        ((M.hgluing N).preservesOrientationAt_inl hw))
      (fun _ hw ↦ preservesOrientationAt_neg_neg_iff.2
        ((M.hgluing N).preservesOrientationAt_inr hw))
  isOrientationReversing_inSide := fun p ↦
    (preservesOrientationAt_neg_neg_iff.2
      ((M.hgluing N).preservesOrientationAt_inl (M.inSide_mem_hgluing_away₁ N p))).comp
      (M.isOrientationReversing_inSide p)
      (((M.hgluing N).isLocalDiffeomorphAt_inl
        (M.inSide_mem_hgluing_away₁ N p)).mdifferentiableAt (by simp))
      ((M.isLocalDiffeomorph_inSide p).mdifferentiableAt (by simp))
  isOrientationPreserving_outSide := fun p ↦
    ((M.hgluing N).preservesOrientationAt_inr (M.outSide_mem_hgluing_away₂ N p)).comp
      (N.isOrientationPreserving_outSide p)
      (((M.hgluing N).isLocalDiffeomorphAt_inr
        (M.outSide_mem_hgluing_away₂ N p)).mdifferentiableAt (by simp))
      ((N.isLocalDiffeomorph_outSide p).mdifferentiableAt (by simp))
  disjoint_faces := (botFace M N).disjoint_range_collar (topFace M N) M.disjoint_faces
    N.disjoint_faces disjoint_range_cylinderCollar
  disjoint_sides := by
    rw [disjoint_left]
    rintro q ⟨p, hp⟩ ⟨p', hp'⟩
    exact (M.hgluing N).inl_ne_inr (M.inSide_mem_hgluing_away₁ N p) (hp.trans hp'.symm)
  boundary_eq := M.hcomp_boundary_eq N
  botCollar_inCollar x := by
    filter_upwards [M.botCollar_inCollar x, Bordism.eventually_halfLineCoord_lt (x, 0)
      (show 0 < (botFace M N).width / 8 by linarith [(botFace M N).width_pos])] with q h hq
    exact ((botFace M N).collar_inl_of_le hq.le).trans (congrArg (M.hgluing N).inl h)
  botCollar_outCollar y := by
    filter_upwards [N.botCollar_outCollar y, Bordism.eventually_halfLineCoord_lt (y, 0)
      (show 0 < (botFace M N).width / 8 by linarith [(botFace M N).width_pos])] with q h hq
    exact ((botFace M N).collar_inr_of_le hq.le).trans (congrArg (M.hgluing N).inr h)
  topCollar_inCollar x := by
    filter_upwards [M.topCollar_inCollar x, Bordism.eventually_halfLineCoord_lt (x, 0)
      (show 0 < (topFace M N).width / 8 by linarith [(topFace M N).width_pos])] with q h hq
    exact ((topFace M N).collar_inl_of_le hq.le).trans (congrArg (M.hgluing N).inl h)
  topCollar_outCollar y := by
    filter_upwards [N.topCollar_outCollar y, Bordism.eventually_halfLineCoord_lt (y, 0)
      (show 0 < (topFace M N).width / 8 by linarith [(topFace M N).width_pos])] with q h hq
    exact ((topFace M N).collar_inr_of_le hq.le).trans (congrArg (M.hgluing N).inr h)

end Canon.CornerBordism
