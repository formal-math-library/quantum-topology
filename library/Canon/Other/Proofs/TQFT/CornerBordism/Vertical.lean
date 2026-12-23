import Canon.Other.Proofs.Lemmas.Manifold.Glue.Faces
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderDouble
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Faces

/-!
# Vertical composition of bordisms with corners

A bordism with corners from `W` to `W'` and one from `W'` to `W''` are glued along the collars of
`W'`. Each side of the result is the two old sides glued, reparametrised by the fibrewise
diffeomorphism from one cylinder to two.

## Main definitions

* `Canon.CornerBordism.vcomp M N`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' W'' : Bordism X Y}

/-- The gluing datum of two bordisms with corners along the bordism between them. -/
def vgluing (M : CornerBordism W W') (N : CornerBordism W' W'') :
    CollarGluing (collarModel d) W'.carrier M.carrier N.carrier where
  collar₁ := M.topCollar
  collar₂ := N.botCollar
  injective₁ := M.isOpenEmbedding_topCollar.injective
  injective₂ := N.isOpenEmbedding_botCollar.injective
  isLocalDiffeomorph₁ := M.isLocalDiffeomorph_topCollar
  isLocalDiffeomorph₂ := N.isLocalDiffeomorph_botCollar
  isClosed₁ :=
    (isCompact_range (M.isOpenEmbedding_topCollar.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  isClosed₂ :=
    (isCompact_range (N.isOpenEmbedding_botCollar.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed

theorem isOrientationPreserving_vgluing₁ (M : CornerBordism W W') (N : CornerBordism W' W'') :
    IsOrientationPreserving (-W'.collarOrientation) M.orientation (M.vgluing N).collar₁ := fun p ↦
  preservesOrientationAt_neg_left_iff.2 (M.isOrientationReversing_topCollar p)

theorem isOrientationReversing_vgluing₂ (M : CornerBordism W W') (N : CornerBordism W' W'') :
    IsOrientationReversing (-W'.collarOrientation) N.orientation (M.vgluing N).collar₂ :=
  isOrientationPreserving_neg_neg_iff.2 N.isOrientationPreserving_botCollar

/-- The orientation of the glued manifold, extending those of the two bordisms with corners. -/
def vcompOrientation (M : CornerBordism W W') (N : CornerBordism W' W'') :
    ManifoldOrientation (cornerModel d) (M.vgluing N).Space :=
  (M.vgluing N).orientation (M.isOrientationPreserving_vgluing₁ N)
    (M.isOrientationReversing_vgluing₂ N)

/-- Exchanging the two coordinates of a corner. -/
theorem eventually_swap {Z : Type*} [TopologicalSpace Z] {z : Z}
    {P : (Z × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 → Prop}
    (h : ∀ᶠ q in 𝓝 ((z, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)), P q) :
    ∀ᶠ q : (Z × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((z, 0), 0),
      P ((q.1.1, q.2), q.1.2) := by
  have hc : Continuous fun q : (Z × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 ↦
      ((q.1.1, q.2), q.1.2) := by fun_prop
  exact (hc.tendsto' ((z, 0), 0) ((z, 0), 0) rfl).eventually h

/-- Near a corner the glued collar of the second bordism agrees with its side. -/
theorem eventually_vgluing₂_inCollar (M : CornerBordism W W') (N : CornerBordism W' W'')
    (x : X.carrier) :
    ∀ᶠ q : (X.carrier × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((x, 0), 0),
      N.inSide (X.doubleGluing.collar₂ q.1, q.2) =
        (M.vgluing N).collar₂ (W'.inCollar (q.1.1, q.2), q.1.2) :=
  (eventually_swap (N.botCollar_inCollar x)).mono fun _ h ↦ h.symm

/-- Near a corner the glued collar of the second bordism agrees with its side. -/
theorem eventually_vgluing₂_outCollar (M : CornerBordism W W') (N : CornerBordism W' W'')
    (y : Y.carrier) :
    ∀ᶠ q : (Y.carrier × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((y, 0), 0),
      N.outSide (Y.doubleGluing.collar₂ q.1, q.2) =
        (M.vgluing N).collar₂ (W'.outCollar (q.1.1, q.2), q.1.2) :=
  (eventually_swap (N.botCollar_outCollar y)).mono fun _ h ↦ h.symm

/-- The two sides over the source glued: a face of the vertical composite. -/
def inFace (M : CornerBordism W W') (N : CornerBordism W' W'') :
    CollarGluing.FaceData X.doubleGluing (M.vgluing N) :=
  ⟨(W'.inCollar, M.inSide, N.inSide),
    W'.isOpenEmbedding_inCollar.injective,
    W'.isLocalDiffeomorph_inCollar,
    M.isOpenEmbedding_inSide.injective,
    N.isOpenEmbedding_inSide.injective,
    M.isLocalDiffeomorph_inSide,
    N.isLocalDiffeomorph_inSide,
    (fun x ↦ (eventually_swap (M.topCollar_inCollar x)).mono fun _ h ↦ h.symm),
    (M.eventually_vgluing₂_inCollar N),
    (by
      rintro ⟨x, u⟩ ha ⟨w, hw⟩
      obtain ⟨hu, -⟩ := M.topCollar_eq_inSide hw
      obtain rfl : u = ⟨1, by norm_num⟩ := Subtype.ext hu
      exact ha ⟨x, cylinderCollarTop_zero x⟩),
    (by
      rintro ⟨x, u⟩ ha ⟨w, hw⟩
      obtain ⟨hu, -⟩ := N.botCollar_eq_inSide hw
      obtain rfl : u = ⟨0, by norm_num⟩ := Subtype.ext hu
      exact ha ⟨x, cylinderCollarBot_zero x⟩)⟩

/-- The two sides over the target glued: a face of the vertical composite. -/
def outFace (M : CornerBordism W W') (N : CornerBordism W' W'') :
    CollarGluing.FaceData Y.doubleGluing (M.vgluing N) :=
  ⟨(W'.outCollar, M.outSide, N.outSide),
    W'.isOpenEmbedding_outCollar.injective,
    W'.isLocalDiffeomorph_outCollar,
    M.isOpenEmbedding_outSide.injective,
    N.isOpenEmbedding_outSide.injective,
    M.isLocalDiffeomorph_outSide,
    N.isLocalDiffeomorph_outSide,
    (fun y ↦ (eventually_swap (M.topCollar_outCollar y)).mono fun _ h ↦ h.symm),
    (M.eventually_vgluing₂_outCollar N),
    (by
      rintro ⟨y, u⟩ ha ⟨w, hw⟩
      obtain ⟨hu, -⟩ := M.topCollar_eq_outSide hw
      obtain rfl : u = ⟨1, by norm_num⟩ := Subtype.ext hu
      exact ha ⟨y, cylinderCollarTop_zero y⟩),
    (by
      rintro ⟨y, u⟩ ha ⟨w, hw⟩
      obtain ⟨hu, -⟩ := N.botCollar_eq_outSide hw
      obtain rfl : u = ⟨0, by norm_num⟩ := Subtype.ext hu
      exact ha ⟨y, cylinderCollarBot_zero y⟩)⟩

theorem exists_inWidth (M : CornerBordism W W') (N : CornerBordism W' W'') : ∃ δ > 0,
    (∀ z r s, halfLineCoord r < δ → halfLineCoord s < δ →
      M.inSide (X.doubleGluing.collar₁ (z, r), s) = M.topCollar (W'.inCollar (z, s), r) ∧
      N.inSide (X.doubleGluing.collar₂ (z, r), s) = N.botCollar (W'.inCollar (z, s), r)) ∧
    ∀ s, halfLineCoord s < δ →
      (∀ a ∈ X.doubleGluing.away₁, M.inSide (a, s) ∈ (M.vgluing N).away₁) ∧
      ∀ b ∈ X.doubleGluing.away₂, N.inSide (b, s) ∈ (M.vgluing N).away₂ :=
  (inFace M N).exists_isWidth

/-- The collar of the composite side over the source: the two old side collars, shrunk. -/
def vcompIn (M : CornerBordism W W') (N : CornerBordism W' W'')
    (p : X.doubleGluing.Space × EuclideanHalfSpace 1) : (M.vgluing N).Space :=
  X.doubleGluing.desc
    (fun a ↦ (M.vgluing N).inl (M.inSide (a, shrinkCoord (M.exists_inWidth N).choose p.2)))
    (fun b ↦ (M.vgluing N).inr (N.inSide (b, shrinkCoord (M.exists_inWidth N).choose p.2)))
    (fun z ↦ congrArg (fun q ↦ (inFace M N).collar (q, p.2)) (X.doubleGluing.inl_collar_zero z))
    p.1

theorem exists_outWidth (M : CornerBordism W W') (N : CornerBordism W' W'') : ∃ δ > 0,
    (∀ z r s, halfLineCoord r < δ → halfLineCoord s < δ →
      M.outSide (Y.doubleGluing.collar₁ (z, r), s) = M.topCollar (W'.outCollar (z, s), r) ∧
      N.outSide (Y.doubleGluing.collar₂ (z, r), s) = N.botCollar (W'.outCollar (z, s), r)) ∧
    ∀ s, halfLineCoord s < δ →
      (∀ a ∈ Y.doubleGluing.away₁, M.outSide (a, s) ∈ (M.vgluing N).away₁) ∧
      ∀ b ∈ Y.doubleGluing.away₂, N.outSide (b, s) ∈ (M.vgluing N).away₂ :=
  (outFace M N).exists_isWidth

/-- The collar of the composite side over the target: the two old side collars, shrunk. -/
def vcompOut (M : CornerBordism W W') (N : CornerBordism W' W'')
    (p : Y.doubleGluing.Space × EuclideanHalfSpace 1) : (M.vgluing N).Space :=
  Y.doubleGluing.desc
    (fun a ↦ (M.vgluing N).inl (M.outSide (a, shrinkCoord (M.exists_outWidth N).choose p.2)))
    (fun b ↦ (M.vgluing N).inr (N.outSide (b, shrinkCoord (M.exists_outWidth N).choose p.2)))
    (fun z ↦ congrArg (fun q ↦ (outFace M N).collar (q, p.2)) (Y.doubleGluing.inl_collar_zero z))
    p.1

theorem botCollar_mem_vgluing_away₁ (M : CornerBordism W W') (N : CornerBordism W' W'')
    (p : W.Collar) : M.botCollar p ∈ (M.vgluing N).away₁ :=
  fun ⟨_, h⟩ ↦ disjoint_left.1 M.disjoint_faces ⟨p, rfl⟩ ⟨_, h⟩

theorem topCollar_mem_vgluing_away₂ (M : CornerBordism W W') (N : CornerBordism W' W'')
    (p : W''.Collar) : N.topCollar p ∈ (M.vgluing N).away₂ :=
  fun ⟨_, h⟩ ↦ disjoint_left.1 N.disjoint_faces ⟨_, h⟩ ⟨p, rfl⟩

theorem eventually_doubled_bot {Z : ClosedOrientedManifold d} {A B C : Type*}
    [TopologicalSpace A] [ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d))
      (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) A]
    [IsManifold (cornerModel d) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d))
      (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) B]
    [IsManifold (cornerModel d) ∞ B]
    [TopologicalSpace C] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d))
      (EuclideanHalfSpace 1)) C] [IsManifold (collarModel d) ∞ C]
    {G : CollarGluing (collarModel d) C A B} (F : CollarGluing.FaceData Z.doubleGluing G)
    (z : Z.carrier) :
    ∀ᶠ q : (Z.carrier × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((z, 0), 0),
      F.collar (Z.cylinderDouble (cylinderCollarBot Z.carrier (q.1.1, q.2)), q.1.2) =
        G.inl (F.face₁ (cylinderCollarBot Z.carrier (q.1.1, q.2), q.1.2)) := by
  have h₁ : Tendsto (fun q : (Z.carrier × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 ↦
      (q.1.1, q.2)) (𝓝 ((z, 0), 0)) (𝓝 (z, 0)) :=
    (by fun_prop : Continuous fun q : (Z.carrier × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 ↦
      (q.1.1, q.2)).tendsto' _ _ rfl
  have h₂ : Tendsto (fun q : (Z.carrier × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 ↦ q.1)
      (𝓝 ((z, 0), 0)) (𝓝 (z, 0)) := continuous_fst.tendsto' _ _ rfl
  filter_upwards [h₁.eventually (Z.eventually_cylinderDouble_bot z),
    h₂.eventually (Bordism.eventually_halfLineCoord_lt z
      (show 0 < F.width / 8 by linarith [F.width_pos]))] with q hq hs
  rw [hq]
  exact F.collar_inl_of_le hs.le

theorem eventually_doubled_top {Z : ClosedOrientedManifold d} {A B C : Type*}
    [TopologicalSpace A] [ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d))
      (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) A]
    [IsManifold (cornerModel d) ∞ A]
    [TopologicalSpace B] [ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d))
      (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) B]
    [IsManifold (cornerModel d) ∞ B]
    [TopologicalSpace C] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d))
      (EuclideanHalfSpace 1)) C] [IsManifold (collarModel d) ∞ C]
    {G : CollarGluing (collarModel d) C A B} (F : CollarGluing.FaceData Z.doubleGluing G)
    (z : Z.carrier) :
    ∀ᶠ q : (Z.carrier × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((z, 0), 0),
      F.collar (Z.cylinderDouble (cylinderCollarTop Z.carrier (q.1.1, q.2)), q.1.2) =
        G.inr (F.face₂ (cylinderCollarTop Z.carrier (q.1.1, q.2), q.1.2)) := by
  have h₁ : Tendsto (fun q : (Z.carrier × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 ↦
      (q.1.1, q.2)) (𝓝 ((z, 0), 0)) (𝓝 (z, 0)) :=
    (by fun_prop : Continuous fun q : (Z.carrier × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 ↦
      (q.1.1, q.2)).tendsto' _ _ rfl
  have h₂ : Tendsto (fun q : (Z.carrier × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 ↦ q.1)
      (𝓝 ((z, 0), 0)) (𝓝 (z, 0)) := continuous_fst.tendsto' _ _ rfl
  filter_upwards [h₁.eventually (Z.eventually_cylinderDouble_top z),
    h₂.eventually (Bordism.eventually_halfLineCoord_lt z
      (show 0 < F.width / 8 by linarith [F.width_pos]))] with q hq hs
  rw [hq]
  exact F.collar_inr_of_le hs.le

/-- The inclusion of two sides glued, reparametrised as one side, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_doubled {Z : ClosedOrientedManifold d} {A : Type*}
    [TopologicalSpace A] [ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d))
      (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) A]
    {f : Z.doubleGluing.Space × EuclideanHalfSpace 1 → A}
    (hf : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ f) :
    IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞
      (f ∘ Prod.map Z.cylinderDouble id) :=
  hf.comp (Z.cylinderDouble.isLocalDiffeomorph.prodMap
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph)

theorem isOpenEmbedding_doubled {Z : ClosedOrientedManifold d} {A : Type*} [TopologicalSpace A]
    {f : Z.doubleGluing.Space × EuclideanHalfSpace 1 → A} (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (f ∘ Prod.map Z.cylinderDouble id) :=
  hf.comp (Z.cylinderDouble.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id)

theorem isOrientationPreserving_inFace (M : CornerBordism W W') (N : CornerBordism W' W'') :
    IsOrientationPreserving X.sideCollarOrientation (-M.vcompOrientation N)
      (M.vcompIn N ∘ Prod.map X.cylinderDouble id) :=
  ((inFace M N).isOrientationPreserving_collar
      (hc₁ := X.isOrientationPreserving_doubleGluing₁)
      (hc₂ := X.isOrientationReversing_doubleGluing₂)
      (oM := -M.orientation) (oN := -N.orientation) (oT := -M.vcompOrientation N)
      M.isOrientationReversing_inSide N.isOrientationReversing_inSide
      (fun _ hw ↦ preservesOrientationAt_neg_neg_iff.2
        ((M.vgluing N).preservesOrientationAt_inl hw))
      (fun _ hw ↦ preservesOrientationAt_neg_neg_iff.2
        ((M.vgluing N).preservesOrientationAt_inr hw))).comp
    (X.isOrientationPreserving_cylinderDouble.prodMap (isOrientationPreserving_id _)
      (X.cylinderDouble.mdifferentiable (by simp)) mdifferentiable_id)
    ((inFace M N).isLocalDiffeomorph_collar.mdifferentiable (by simp))
    ((X.cylinderDouble.mdifferentiable (by simp)).prodMap mdifferentiable_id)

theorem isOrientationPreserving_outFace (M : CornerBordism W W') (N : CornerBordism W' W'') :
    IsOrientationPreserving Y.sideCollarOrientation (M.vcompOrientation N)
      (M.vcompOut N ∘ Prod.map Y.cylinderDouble id) :=
  ((outFace M N).isOrientationPreserving_collar
      (hc₁ := Y.isOrientationPreserving_doubleGluing₁)
      (hc₂ := Y.isOrientationReversing_doubleGluing₂)
      (oM := M.orientation) (oN := N.orientation) (oT := M.vcompOrientation N)
      M.isOrientationPreserving_outSide N.isOrientationPreserving_outSide
      (fun _ hw ↦ (M.vgluing N).preservesOrientationAt_inl hw)
      (fun _ hw ↦ (M.vgluing N).preservesOrientationAt_inr hw)).comp
    (Y.isOrientationPreserving_cylinderDouble.prodMap (isOrientationPreserving_id _)
      (Y.cylinderDouble.mdifferentiable (by simp)) mdifferentiable_id)
    ((outFace M N).isLocalDiffeomorph_collar.mdifferentiable (by simp))
    ((Y.cylinderDouble.mdifferentiable (by simp)).prodMap mdifferentiable_id)

theorem vcomp_boundary_eq (M : CornerBordism W W') (N : CornerBordism W' W'') :
    (cornerModel d).boundary (M.vgluing N).Space =
      (((M.vgluing N).inl ∘ M.botCollar) '' {p | p.2 = 0} ∪
        ((M.vgluing N).inr ∘ N.topCollar) '' {p | p.2 = 0}) ∪
      ((M.vcompIn N ∘ Prod.map X.cylinderDouble id) '' {p | p.2 = 0} ∪
        (M.vcompOut N ∘ Prod.map Y.cylinderDouble id) '' {p | p.2 = 0}) := by
  set G := M.vgluing N with hG
  have hbot : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ (G.inl ∘ M.botCollar) :=
    fun p ↦ IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := G.Space)
      (M.isLocalDiffeomorph_botCollar p)
      (G.isLocalDiffeomorphAt_inl (M.botCollar_mem_vgluing_away₁ N p))
  have htop : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ (G.inr ∘ N.topCollar) :=
    fun p ↦ IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := G.Space)
      (N.isLocalDiffeomorph_topCollar p)
      (G.isLocalDiffeomorphAt_inr (M.topCollar_mem_vgluing_away₂ N p))
  have hinl : ∀ a : X.carrier × Icc (0 : ℝ) 1, G.inl (M.inSide (a, 0)) ∈
      ((inFace M N).collar ∘ Prod.map X.cylinderDouble id) '' {p | p.2 = 0} := fun a ↦
    ⟨(X.cylinderDouble.symm (X.doubleGluing.inl a), 0), rfl, by
      rw [comp_apply, Prod.map_apply, Diffeomorph.apply_symm_apply]
      exact (inFace M N).collar_zero_inl a⟩
  have hinr : ∀ a : X.carrier × Icc (0 : ℝ) 1, G.inr (N.inSide (a, 0)) ∈
      ((inFace M N).collar ∘ Prod.map X.cylinderDouble id) '' {p | p.2 = 0} := fun a ↦
    ⟨(X.cylinderDouble.symm (X.doubleGluing.inr a), 0), rfl, by
      rw [comp_apply, Prod.map_apply, Diffeomorph.apply_symm_apply]
      exact (inFace M N).collar_zero_inr a⟩
  have houtl : ∀ a : Y.carrier × Icc (0 : ℝ) 1, G.inl (M.outSide (a, 0)) ∈
      ((outFace M N).collar ∘ Prod.map Y.cylinderDouble id) '' {p | p.2 = 0} := fun a ↦
    ⟨(Y.cylinderDouble.symm (Y.doubleGluing.inl a), 0), rfl, by
      rw [comp_apply, Prod.map_apply, Diffeomorph.apply_symm_apply]
      exact (outFace M N).collar_zero_inl a⟩
  have houtr : ∀ a : Y.carrier × Icc (0 : ℝ) 1, G.inr (N.outSide (a, 0)) ∈
      ((outFace M N).collar ∘ Prod.map Y.cylinderDouble id) '' {p | p.2 = 0} := fun a ↦
    ⟨(Y.cylinderDouble.symm (Y.doubleGluing.inr a), 0), rfl, by
      rw [comp_apply, Prod.map_apply, Diffeomorph.apply_symm_apply]
      exact (outFace M N).collar_zero_inr a⟩
  refine Subset.antisymm (fun p hp ↦ ?_) ?_
  · rcases G.exists_of_isBoundaryPoint hp with ⟨w, rfl, hw, hwy⟩ | ⟨w, rfl, hw, hwy⟩
    · change w ∈ (cornerModel d).boundary M.carrier at hw
      rw [M.boundary_eq] at hw
      rcases hw with (⟨q, hq, rfl⟩ | ⟨⟨v, t⟩, ht, rfl⟩) | (⟨⟨a, t⟩, ht, rfl⟩ | ⟨⟨a, t⟩, ht, rfl⟩)
      · exact Or.inl (Or.inl ⟨q, hq, rfl⟩)
      · obtain rfl : t = 0 := ht
        rcases W'.exists_of_isBoundaryPoint (hwy v rfl) with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · rw [M.topCollar_inCollar_zero]; exact Or.inr (Or.inl (hinl _))
        · rw [M.topCollar_outCollar_zero]; exact Or.inr (Or.inr (houtl _))
      · obtain rfl : t = 0 := ht
        exact Or.inr (Or.inl (hinl a))
      · obtain rfl : t = 0 := ht
        exact Or.inr (Or.inr (houtl a))
    · change w ∈ (cornerModel d).boundary N.carrier at hw
      rw [N.boundary_eq] at hw
      rcases hw with (⟨⟨v, t⟩, ht, rfl⟩ | ⟨q, hq, rfl⟩) | (⟨⟨a, t⟩, ht, rfl⟩ | ⟨⟨a, t⟩, ht, rfl⟩)
      · obtain rfl : t = 0 := ht
        rcases W'.exists_of_isBoundaryPoint (hwy v rfl) with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · rw [N.botCollar_inCollar_zero]; exact Or.inr (Or.inl (hinr _))
        · rw [N.botCollar_outCollar_zero]; exact Or.inr (Or.inr (houtr _))
      · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
      · obtain rfl : t = 0 := ht
        exact Or.inr (Or.inl (hinr a))
      · obtain rfl : t = 0 := ht
        exact Or.inr (Or.inr (houtr a))
  · exact union_subset (union_subset (image_zero_subset_boundary hbot)
      (image_zero_subset_boundary htop)) (union_subset
        (show ((inFace M N).collar ∘ Prod.map X.cylinderDouble id) '' _ ⊆ _ from
          image_zero_subset_boundary (isLocalDiffeomorph_doubled
            (inFace M N).isLocalDiffeomorph_collar))
        (show ((outFace M N).collar ∘ Prod.map Y.cylinderDouble id) '' _ ⊆ _ from
          image_zero_subset_boundary
            (isLocalDiffeomorph_doubled (outFace M N).isLocalDiffeomorph_collar)))

/-- The vertical composite of two bordisms with corners: the second glued to the first along the
collars of the bordism between them. The bottom is that of the first, the top that of the second,
and each side is the two old sides one after the other.

-/
def vcomp (M : CornerBordism W W') (N : CornerBordism W' W'') : CornerBordism W W'' where
  carrier := (M.vgluing N).Space
  orientation := M.vcompOrientation N
  botCollar := (M.vgluing N).inl ∘ M.botCollar
  topCollar := (M.vgluing N).inr ∘ N.topCollar
  inSide := M.vcompIn N ∘ Prod.map X.cylinderDouble id
  outSide := M.vcompOut N ∘ Prod.map Y.cylinderDouble id
  isOpenEmbedding_botCollar := (IsLocalDiffeomorph.isOpenEmbedding fun p ↦
    IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (M.vgluing N).Space)
      (M.isLocalDiffeomorph_botCollar p)
      ((M.vgluing N).isLocalDiffeomorphAt_inl (M.botCollar_mem_vgluing_away₁ N p)))
    ((M.vgluing N).inl_injective.comp M.isOpenEmbedding_botCollar.injective)
  isOpenEmbedding_topCollar := (IsLocalDiffeomorph.isOpenEmbedding fun p ↦
    IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (M.vgluing N).Space)
      (N.isLocalDiffeomorph_topCollar p)
      ((M.vgluing N).isLocalDiffeomorphAt_inr (M.topCollar_mem_vgluing_away₂ N p)))
    ((M.vgluing N).inr_injective.comp N.isOpenEmbedding_topCollar.injective)
  isOpenEmbedding_inSide := isOpenEmbedding_doubled (inFace M N).isOpenEmbedding_collar
  isOpenEmbedding_outSide := isOpenEmbedding_doubled (outFace M N).isOpenEmbedding_collar
  isLocalDiffeomorph_botCollar := fun p ↦
    IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (M.vgluing N).Space)
      (M.isLocalDiffeomorph_botCollar p)
      ((M.vgluing N).isLocalDiffeomorphAt_inl (M.botCollar_mem_vgluing_away₁ N p))
  isLocalDiffeomorph_topCollar := fun p ↦
    IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (M.vgluing N).Space)
      (N.isLocalDiffeomorph_topCollar p)
      ((M.vgluing N).isLocalDiffeomorphAt_inr (M.topCollar_mem_vgluing_away₂ N p))
  isLocalDiffeomorph_inSide := isLocalDiffeomorph_doubled (inFace M N).isLocalDiffeomorph_collar
  isLocalDiffeomorph_outSide := isLocalDiffeomorph_doubled (outFace M N).isLocalDiffeomorph_collar
  isOrientationPreserving_botCollar := fun p ↦
    ((M.vgluing N).preservesOrientationAt_inl (M.botCollar_mem_vgluing_away₁ N p)).comp
      (M.isOrientationPreserving_botCollar p)
      (((M.vgluing N).isLocalDiffeomorphAt_inl
        (M.botCollar_mem_vgluing_away₁ N p)).mdifferentiableAt (by simp))
      ((M.isLocalDiffeomorph_botCollar p).mdifferentiableAt (by simp))
  isOrientationReversing_topCollar := fun p ↦
    (preservesOrientationAt_neg_neg_iff.2
      ((M.vgluing N).preservesOrientationAt_inr (M.topCollar_mem_vgluing_away₂ N p))).comp
      (N.isOrientationReversing_topCollar p)
      (((M.vgluing N).isLocalDiffeomorphAt_inr
        (M.topCollar_mem_vgluing_away₂ N p)).mdifferentiableAt (by simp))
      ((N.isLocalDiffeomorph_topCollar p).mdifferentiableAt (by simp))
  isOrientationReversing_inSide := M.isOrientationPreserving_inFace N
  isOrientationPreserving_outSide := M.isOrientationPreserving_outFace N
  disjoint_faces := by
    rw [disjoint_left]
    rintro q ⟨p, hp⟩ ⟨p', hp'⟩
    exact (M.vgluing N).inl_ne_inr (M.botCollar_mem_vgluing_away₁ N p) (hp.trans hp'.symm)
  disjoint_sides :=
    ((inFace M N).disjoint_range_collar (outFace M N) M.disjoint_sides N.disjoint_sides
      W'.disjoint_collars).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  boundary_eq := M.vcomp_boundary_eq N
  botCollar_inCollar x := by
    filter_upwards [M.botCollar_inCollar x, eventually_doubled_bot (inFace M N) x] with q h h'
    exact (congrArg (M.vgluing N).inl h).trans h'.symm
  botCollar_outCollar y := by
    filter_upwards [M.botCollar_outCollar y, eventually_doubled_bot (outFace M N) y] with q h h'
    exact (congrArg (M.vgluing N).inl h).trans h'.symm
  topCollar_inCollar x := by
    filter_upwards [N.topCollar_inCollar x, eventually_doubled_top (inFace M N) x] with q h h'
    exact (congrArg (M.vgluing N).inr h).trans h'.symm
  topCollar_outCollar y := by
    filter_upwards [N.topCollar_outCollar y, eventually_doubled_top (outFace M N) y] with q h h'
    exact (congrArg (M.vgluing N).inr h).trans h'.symm

end Canon.CornerBordism
