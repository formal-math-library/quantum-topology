import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.TQFT.CornerBordism

/-!
# Disjoint unions of bordisms with corners

A bordism with corners from `W` to `W'` and one from `V` to `V'` have a disjoint union, a bordism
with corners from `W ⊔ V` to `W' ⊔ V'`. Its sides use the identification of `(X ⊔ X') × [0, 1]`
with `X × [0, 1] ⊔ X' × [0, 1]`.

## Main definitions

* `Canon.CornerBordism.sum M N`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.Manifold

variable {A A' B Q Q' : Type*}

/-- The images of the zero sections of two collars make up that of their combination. -/
theorem sumProdMap_image_zero [Zero B] (f : A × B → Q) (g : A' × B → Q') :
    sumProdMap f g '' {p | p.2 = 0} =
      Sum.inl '' (f '' {p | p.2 = 0}) ∪ Sum.inr '' (g '' {p | p.2 = 0}) := by
  ext q
  constructor
  · rintro ⟨⟨a | a, t⟩, ht, rfl⟩
    · exact Or.inl ⟨_, ⟨(a, t), ht, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨(a, t), ht, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨⟨a, t⟩, ht, rfl⟩, rfl⟩ | ⟨_, ⟨⟨a, t⟩, ht, rfl⟩, rfl⟩)
    · exact ⟨(Sum.inl a, t), ht, rfl⟩
    · exact ⟨(Sum.inr a, t), ht, rfl⟩

/-- Combinations of pairs of maps with disjoint ranges have disjoint ranges. -/
theorem disjoint_range_sumProdMap {C C' : Type*} {f : A × B → Q} {g : A' × B → Q'}
    {f' : C × B → Q} {g' : C' × B → Q'} (hf : Disjoint (range f) (range f'))
    (hg : Disjoint (range g) (range g')) :
    Disjoint (range (sumProdMap f g)) (range (sumProdMap f' g')) := by
  rw [disjoint_left]
  rintro _ ⟨⟨a | a, t⟩, rfl⟩ ⟨⟨c | c, u⟩, h⟩
  · exact disjoint_left.1 hf ⟨(a, t), rfl⟩ ⟨(c, u), Sum.inl_injective h⟩
  · exact Sum.inr_ne_inl h
  · exact Sum.inl_ne_inr h
  · exact disjoint_left.1 hg ⟨(a, t), rfl⟩ ⟨(c, u), Sum.inr_injective h⟩

variable [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B]

/-- A property holds near a point of the first summand if it does so in that summand. -/
theorem eventually_nhds_inl_prod {P : (A ⊕ A') × B → Prop} {a : A} {b : B}
    (h : ∀ᶠ q : A × B in 𝓝 (a, b), P (Sum.inl q.1, q.2)) :
    ∀ᶠ q in 𝓝 ((Sum.inl a : A ⊕ A'), b), P q := by
  have he : IsOpenEmbedding (Prod.map (Sum.inl : A → A ⊕ A') (id : B → B)) :=
    IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id
  rw [show ((Sum.inl a : A ⊕ A'), b) = Prod.map (Sum.inl : A → A ⊕ A') id (a, b) from rfl,
    ← he.map_nhds_eq, eventually_map]
  exact h

/-- A property holds near a point of the second summand if it does so in that summand. -/
theorem eventually_nhds_inr_prod {P : (A ⊕ A') × B → Prop} {a : A'} {b : B}
    (h : ∀ᶠ q : A' × B in 𝓝 (a, b), P (Sum.inr q.1, q.2)) :
    ∀ᶠ q in 𝓝 ((Sum.inr a : A ⊕ A'), b), P q := by
  have he : IsOpenEmbedding (Prod.map (Sum.inr : A' → A ⊕ A') (id : B → B)) :=
    IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id
  rw [show ((Sum.inr a : A ⊕ A'), b) = Prod.map (Sum.inr : A' → A ⊕ A') id (a, b) from rfl,
    ← he.map_nhds_eq, eventually_map]
  exact h

/-- A property holds near a corner over a point of the first summand if it does so there. -/
theorem eventually_corner_inl {C : Type*} [TopologicalSpace C]
    {P : ((A ⊕ A') × B) × C → Prop} {a : A} {b : B} {c : C}
    (h : ∀ᶠ q : (A × B) × C in 𝓝 ((a, b), c), P ((Sum.inl q.1.1, q.1.2), q.2)) :
    ∀ᶠ q in 𝓝 (((Sum.inl a : A ⊕ A'), b), c), P q := by
  have he : IsOpenEmbedding
      (Prod.map (Prod.map (Sum.inl : A → A ⊕ A') (id : B → B)) (id : C → C)) :=
    (IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id).prodMap IsOpenEmbedding.id
  rw [show (((Sum.inl a : A ⊕ A'), b), c) =
    Prod.map (Prod.map (Sum.inl : A → A ⊕ A') id) id ((a, b), c) from rfl,
    ← he.map_nhds_eq, eventually_map]
  exact h

/-- A property holds near a corner over a point of the second summand if it does so there. -/
theorem eventually_corner_inr {C : Type*} [TopologicalSpace C]
    {P : ((A ⊕ A') × B) × C → Prop} {a : A'} {b : B} {c : C}
    (h : ∀ᶠ q : (A' × B) × C in 𝓝 ((a, b), c), P ((Sum.inr q.1.1, q.1.2), q.2)) :
    ∀ᶠ q in 𝓝 (((Sum.inr a : A ⊕ A'), b), c), P q := by
  have he : IsOpenEmbedding
      (Prod.map (Prod.map (Sum.inr : A' → A ⊕ A') (id : B → B)) (id : C → C)) :=
    (IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id).prodMap IsOpenEmbedding.id
  rw [show (((Sum.inr a : A ⊕ A'), b), c) =
    Prod.map (Prod.map (Sum.inr : A' → A ⊕ A') id) id ((a, b), c) from rfl,
    ← he.map_nhds_eq, eventually_map]
  exact h

end Canon.Manifold

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y X' Y' : ClosedOrientedManifold d}

/-- `(Z ⊔ Z') × [0, 1]` is `Z × [0, 1] ⊔ Z' × [0, 1]`. -/
def sumCylinder (Z Z' : ClosedOrientedManifold d) :
    ((Z.disjointUnion Z').carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮collarModel d, collarModel d⟯
      ((Z.carrier × Icc (0 : ℝ) 1) ⊕ (Z'.carrier × Icc (0 : ℝ) 1)) :=
  have h : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞
      (sumProdMap (id : Z.carrier × Icc (0 : ℝ) 1 → _) (id : Z'.carrier × Icc (0 : ℝ) 1 → _)) :=
    isLocalDiffeomorph_sumProdMap (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
      (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph
  h.diffeomorphOfBijective
    ⟨(isOpenEmbedding_sumProdMap IsOpenEmbedding.id IsOpenEmbedding.id).injective, fun q ↦ by
      rcases q with ⟨a, t⟩ | ⟨a, t⟩
      exacts [⟨(Sum.inl a, t), rfl⟩, ⟨(Sum.inr a, t), rfl⟩]⟩

theorem sumCylinder_apply (Z Z' : ClosedOrientedManifold d)
    (p : (Z.disjointUnion Z').carrier × Icc (0 : ℝ) 1) :
    sumCylinder Z Z' p = sumProdMap id id p :=
  rfl

theorem isOrientationPreserving_sumCylinder (Z Z' : ClosedOrientedManifold d) :
    IsOrientationPreserving (Z.disjointUnion Z').cylinderOrientation
      (Z.cylinderOrientation.sum Z'.cylinderOrientation) (sumCylinder Z Z') :=
  isOrientationPreserving_sumProdMap (isOrientationPreserving_id _) (isOrientationPreserving_id _)
    (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph (Diffeomorph.refl _ _ ∞).isLocalDiffeomorph

/-- Two collars of sides combined into a collar of the side over the disjoint union. -/
def sumSide {Z Z' : ClosedOrientedManifold d} {A A' : Type} (f : Z.SideCollar → A)
    (g : Z'.SideCollar → A') : (Z.disjointUnion Z').SideCollar → A ⊕ A' :=
  sumProdMap f g ∘ Prod.map (sumCylinder Z Z') id

section Side

variable {Z Z' : ClosedOrientedManifold d}

@[simp]
theorem sumSide_inl {A A' : Type} (f : Z.SideCollar → A) (g : Z'.SideCollar → A') (x : Z.carrier)
    (u : Icc (0 : ℝ) 1) (t : EuclideanHalfSpace 1) :
    sumSide f g ((Sum.inl x, u), t) = Sum.inl (f ((x, u), t)) :=
  rfl

@[simp]
theorem sumSide_inr {A A' : Type} (f : Z.SideCollar → A) (g : Z'.SideCollar → A') (x : Z'.carrier)
    (u : Icc (0 : ℝ) 1) (t : EuclideanHalfSpace 1) :
    sumSide f g ((Sum.inr x, u), t) = Sum.inr (g ((x, u), t)) :=
  rfl

theorem sumSide_image_zero {A A' : Type} (f : Z.SideCollar → A) (g : Z'.SideCollar → A') :
    sumSide f g '' {p | p.2 = 0} =
      Sum.inl '' (f '' {p | p.2 = 0}) ∪ Sum.inr '' (g '' {p | p.2 = 0}) := by
  rw [sumSide, image_comp, ← sumProdMap_image_zero]
  congr 1
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hq
    exact ⟨((sumCylinder Z Z').symm q.1, q.2), hq,
        Prod.ext ((sumCylinder Z Z').apply_symm_apply _) rfl⟩

variable {A A' : Type} [TopologicalSpace A] [TopologicalSpace A']
  {f : Z.SideCollar → A} {g : Z'.SideCollar → A'}

theorem isOpenEmbedding_sumSide (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) :
    IsOpenEmbedding (sumSide f g) :=
  (isOpenEmbedding_sumProdMap hf hg).comp
    ((sumCylinder Z Z').toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id)

variable [ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d))
    (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) A] [IsManifold (cornerModel d) ∞ A]
  [ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d))
    (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) A'] [IsManifold (cornerModel d) ∞ A']

omit [IsManifold (cornerModel d) ∞ A] [IsManifold (cornerModel d) ∞ A'] in
theorem isLocalDiffeomorph_sumSide
    (hf : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ f)
    (hg : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ g) :
    IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ (sumSide f g) :=
  (isLocalDiffeomorph_sumProdMap hf hg).comp ((sumCylinder Z Z').isLocalDiffeomorph.prodMap
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph)

theorem isOrientationPreserving_sumSide {o : ManifoldOrientation (cornerModel d) A}
    {o' : ManifoldOrientation (cornerModel d) A'}
    (hf : IsOrientationPreserving Z.sideCollarOrientation o f)
    (hg : IsOrientationPreserving Z'.sideCollarOrientation o' g)
    (hfd : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ f)
    (hgd : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ g) :
    IsOrientationPreserving (Z.disjointUnion Z').sideCollarOrientation (o.sum o') (sumSide f g) :=
  (isOrientationPreserving_sumProdMap hf hg hfd hgd).comp
    ((isOrientationPreserving_sumCylinder Z Z').prodMap (isOrientationPreserving_id _)
      ((sumCylinder Z Z').mdifferentiable (by simp)) mdifferentiable_id)
    ((isLocalDiffeomorph_sumProdMap hfd hgd).mdifferentiable (by simp))
    (((sumCylinder Z Z').mdifferentiable (by simp)).prodMap mdifferentiable_id)

end Side

variable {W W' : Bordism X Y} {V V' : Bordism X' Y'}

/-- The disjoint union of two bordisms with corners, from the disjoint union of their bottoms to
that of their tops.

-/
def sum (M : CornerBordism W W') (N : CornerBordism V V') :
    CornerBordism (W.sum V) (W'.sum V') where
  carrier := M.carrier ⊕ N.carrier
  orientation := M.orientation.sum N.orientation
  botCollar := sumProdMap M.botCollar N.botCollar
  topCollar := sumProdMap M.topCollar N.topCollar
  inSide := sumSide M.inSide N.inSide
  outSide := sumSide M.outSide N.outSide
  isOpenEmbedding_botCollar :=
    isOpenEmbedding_sumProdMap M.isOpenEmbedding_botCollar N.isOpenEmbedding_botCollar
  isOpenEmbedding_topCollar :=
    isOpenEmbedding_sumProdMap M.isOpenEmbedding_topCollar N.isOpenEmbedding_topCollar
  isOpenEmbedding_inSide :=
    isOpenEmbedding_sumSide M.isOpenEmbedding_inSide N.isOpenEmbedding_inSide
  isOpenEmbedding_outSide :=
    isOpenEmbedding_sumSide M.isOpenEmbedding_outSide N.isOpenEmbedding_outSide
  isLocalDiffeomorph_botCollar :=
    isLocalDiffeomorph_sumProdMap M.isLocalDiffeomorph_botCollar N.isLocalDiffeomorph_botCollar
  isLocalDiffeomorph_topCollar :=
    isLocalDiffeomorph_sumProdMap M.isLocalDiffeomorph_topCollar N.isLocalDiffeomorph_topCollar
  isLocalDiffeomorph_inSide :=
    isLocalDiffeomorph_sumSide M.isLocalDiffeomorph_inSide N.isLocalDiffeomorph_inSide
  isLocalDiffeomorph_outSide :=
    isLocalDiffeomorph_sumSide M.isLocalDiffeomorph_outSide N.isLocalDiffeomorph_outSide
  isOrientationPreserving_botCollar :=
    isOrientationPreserving_sumProdMap M.isOrientationPreserving_botCollar
      N.isOrientationPreserving_botCollar M.isLocalDiffeomorph_botCollar
      N.isLocalDiffeomorph_botCollar
  isOrientationReversing_topCollar := by
    unfold IsOrientationReversing
    rw [ManifoldOrientation.neg_sum]
    exact isOrientationPreserving_sumProdMap M.isOrientationReversing_topCollar
      N.isOrientationReversing_topCollar M.isLocalDiffeomorph_topCollar
      N.isLocalDiffeomorph_topCollar
  isOrientationReversing_inSide := by
    unfold IsOrientationReversing
    rw [ManifoldOrientation.neg_sum]
    exact isOrientationPreserving_sumSide M.isOrientationReversing_inSide
      N.isOrientationReversing_inSide M.isLocalDiffeomorph_inSide N.isLocalDiffeomorph_inSide
  isOrientationPreserving_outSide :=
    isOrientationPreserving_sumSide M.isOrientationPreserving_outSide
      N.isOrientationPreserving_outSide M.isLocalDiffeomorph_outSide N.isLocalDiffeomorph_outSide
  disjoint_faces := disjoint_range_sumProdMap M.disjoint_faces N.disjoint_faces
  disjoint_sides := (disjoint_range_sumProdMap M.disjoint_sides N.disjoint_sides).mono
    (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  boundary_eq := by
    erw [ModelWithCorners.boundary_disjointUnion, sumProdMap_image_zero, sumProdMap_image_zero,
      sumSide_image_zero, sumSide_image_zero]
    rw [M.boundary_eq, N.boundary_eq]
    simp only [image_union]
    ac_rfl
  botCollar_inCollar := by
    rintro (x | x)
    · exact eventually_corner_inl ((M.botCollar_inCollar x).mono fun _ h ↦ congrArg Sum.inl h)
    · exact eventually_corner_inr ((N.botCollar_inCollar x).mono fun _ h ↦ congrArg Sum.inr h)
  botCollar_outCollar := by
    rintro (y | y)
    · exact eventually_corner_inl ((M.botCollar_outCollar y).mono fun _ h ↦ congrArg Sum.inl h)
    · exact eventually_corner_inr ((N.botCollar_outCollar y).mono fun _ h ↦ congrArg Sum.inr h)
  topCollar_inCollar := by
    rintro (x | x)
    · exact eventually_corner_inl ((M.topCollar_inCollar x).mono fun _ h ↦ congrArg Sum.inl h)
    · exact eventually_corner_inr ((N.topCollar_inCollar x).mono fun _ h ↦ congrArg Sum.inr h)
  topCollar_outCollar := by
    rintro (y | y)
    · exact eventually_corner_inl ((M.topCollar_outCollar y).mono fun _ h ↦ congrArg Sum.inl h)
    · exact eventually_corner_inr ((N.topCollar_outCollar y).mono fun _ h ↦ congrArg Sum.inr h)

end Canon.CornerBordism
