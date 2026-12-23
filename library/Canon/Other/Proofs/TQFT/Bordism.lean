import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Lemmas.Manifold.GlueOrientation
import Canon.Other.Proofs.Lemmas.Manifold.SumCollar
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.ProductOrientation
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Oriented bordisms with collars

A bordism from a closed oriented `d`-manifold `X` to `Y` is a compact oriented `(d + 1)`-manifold
with collars of its incoming boundary `X` and of its outgoing boundary `Y`. The collars make
gluing well defined without any choice.

## Main definitions

* `Canon.Bordism X Y`, with `inBoundary`, `outBoundary`;
* `Canon.Bordism.IsEquivalent`: orientation-preserving diffeomorphisms relative to the boundary;
* `Canon.Bordism.cylinder φ`, `Canon.Bordism.sum`, `Canon.Bordism.comp`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Canon

/-- The model with corners of collared `(d + 1)`-manifolds: `ℝ^d × [0, ∞)`. -/
abbrev collarModel (d : ℕ) : ModelWithCorners ℝ
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) :=
  (𝓡 d).prod (𝓡∂ 1)

namespace ClosedOrientedManifold

variable {d : ℕ} (X : ClosedOrientedManifold d)

/-- The space `X × [0, ∞)` of collars of `X`. -/
abbrev Collar : Type := X.carrier × EuclideanHalfSpace 1

/-- `X × [0, ∞)` with the product orientation, the factor `X` first. -/
def collarOrientation : ManifoldOrientation (collarModel d) X.Collar :=
  X.orientation.prod (ManifoldOrientation.halfSpace 1)

/-- `X × [0, 1]` with the product orientation, the factor `X` first. -/
def cylinderOrientation : ManifoldOrientation (collarModel d) (X.carrier × Icc (0 : ℝ) 1) :=
  X.orientation.prod (ManifoldOrientation.Icc 0 1)

end ClosedOrientedManifold

/-- An oriented bordism from `X` to `Y`: a compact oriented `(d + 1)`-manifold with boundary,
with disjoint collars `X × [0, ∞) → W` of the incoming and `Y × [0, ∞) → W` of the outgoing
boundary, whose zero sections make up the whole boundary. With `X × [0, ∞)` and `Y × [0, ∞)`
oriented as products, the manifold first, the incoming collar preserves orientation and the
outgoing collar reverses it.

-/
structure Bordism {d : ℕ} (X Y : ClosedOrientedManifold d) : Type 1 where
  /-- The underlying type. -/
  carrier : Type
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The atlas of charts into `ℝ^d × [0, ∞)`. -/
  [chartedSpace :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) carrier]
  /-- The atlas is smooth. -/
  [isManifold : IsManifold (collarModel d) ∞ carrier]
  /-- The manifold is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- The manifold is compact. -/
  [compactSpace : CompactSpace carrier]
  /-- The orientation. -/
  orientation : ManifoldOrientation (collarModel d) carrier
  /-- The collar of the incoming boundary. -/
  inCollar : X.Collar → carrier
  /-- The collar of the outgoing boundary. -/
  outCollar : Y.Collar → carrier
  isOpenEmbedding_inCollar : IsOpenEmbedding inCollar
  isOpenEmbedding_outCollar : IsOpenEmbedding outCollar
  isLocalDiffeomorph_inCollar : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ inCollar
  isLocalDiffeomorph_outCollar : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ outCollar
  isOrientationPreserving_inCollar :
    IsOrientationPreserving X.collarOrientation orientation inCollar
  isOrientationReversing_outCollar :
    IsOrientationReversing Y.collarOrientation orientation outCollar
  disjoint_collars : Disjoint (range inCollar) (range outCollar)
  boundary_eq : (collarModel d).boundary carrier =
    (inCollar '' {p | p.2 = 0}) ∪ (outCollar '' {p | p.2 = 0})

instance {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y) :
    TopologicalSpace W.carrier :=
  W.topologicalSpace

instance {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y) :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W.carrier :=
  W.chartedSpace

instance {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y) :
    IsManifold (collarModel d) ∞ W.carrier :=
  W.isManifold

instance {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y) : T2Space W.carrier :=
  W.t2Space

instance {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y) : CompactSpace W.carrier :=
  W.compactSpace

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- The incoming boundary of a bordism: the image of the zero section of the incoming collar.
-/
def inBoundary (W : Bordism X Y) : Set W.carrier := range fun x ↦ W.inCollar (x, 0)

/-- The outgoing boundary of a bordism: the image of the zero section of the outgoing collar.
-/
def outBoundary (W : Bordism X Y) : Set W.carrier := range fun y ↦ W.outCollar (y, 0)

/-- Two bordisms are equivalent if an orientation-preserving diffeomorphism between them agrees
with both pairs of collars near the zero sections.

-/
def IsEquivalent (W W' : Bordism X Y) : Prop :=
  ∃ φ : W.carrier ≃ₘ^∞⟮collarModel d, collarModel d⟯ W'.carrier,
    IsOrientationPreserving W.orientation W'.orientation φ ∧
    (∀ x, φ ∘ W.inCollar =ᶠ[𝓝 (x, 0)] W'.inCollar) ∧
    ∀ y, φ ∘ W.outCollar =ᶠ[𝓝 (y, 0)] W'.outCollar

theorem IsEquivalent.refl (W : Bordism X Y) : IsEquivalent W W :=
  ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ .rfl, fun _ ↦ .rfl⟩

theorem IsEquivalent.symm {W W' : Bordism X Y} (h : IsEquivalent W W') : IsEquivalent W' W := by
  obtain ⟨φ, hφ, hin, hout⟩ := h
  exact ⟨φ.symm, hφ.symm_diffeomorph,
    fun x ↦ (hin x).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm,
    fun y ↦ (hout y).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm⟩

theorem IsEquivalent.trans {W W' W'' : Bordism X Y} (h : IsEquivalent W W')
    (h' : IsEquivalent W' W'') : IsEquivalent W W'' := by
  obtain ⟨φ, hφ, hin, hout⟩ := h
  obtain ⟨ψ, hψ, hin', hout'⟩ := h'
  refine ⟨φ.trans ψ, hψ.comp hφ (ψ.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)),
    fun x ↦ ?_, fun y ↦ ?_⟩
  · filter_upwards [hin x, hin' x] with p hp hp'
    simp_all
  · filter_upwards [hout y, hout' y] with p hp hp'
    simp_all

variable {X' Y' : ClosedOrientedManifold d}

/-- The disjoint union of two bordisms.
-/
def sum (W : Bordism X Y) (W' : Bordism X' Y') :
    Bordism (X.disjointUnion X') (Y.disjointUnion Y') where
  carrier := W.carrier ⊕ W'.carrier
  orientation := W.orientation.sum W'.orientation
  inCollar := Manifold.sumProdMap W.inCollar W'.inCollar
  outCollar := Manifold.sumProdMap W.outCollar W'.outCollar
  isOpenEmbedding_inCollar :=
    Manifold.isOpenEmbedding_sumProdMap W.isOpenEmbedding_inCollar W'.isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar :=
    Manifold.isOpenEmbedding_sumProdMap W.isOpenEmbedding_outCollar W'.isOpenEmbedding_outCollar
  isLocalDiffeomorph_inCollar :=
    Manifold.isLocalDiffeomorph_sumProdMap W.isLocalDiffeomorph_inCollar
      W'.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outCollar :=
    Manifold.isLocalDiffeomorph_sumProdMap W.isLocalDiffeomorph_outCollar
      W'.isLocalDiffeomorph_outCollar
  isOrientationPreserving_inCollar :=
    isOrientationPreserving_sumProdMap W.isOrientationPreserving_inCollar
      W'.isOrientationPreserving_inCollar W.isLocalDiffeomorph_inCollar
      W'.isLocalDiffeomorph_inCollar
  isOrientationReversing_outCollar := by
    unfold IsOrientationReversing
    rw [ManifoldOrientation.neg_sum]
    exact isOrientationPreserving_sumProdMap W.isOrientationReversing_outCollar
      W'.isOrientationReversing_outCollar W.isLocalDiffeomorph_outCollar
      W'.isLocalDiffeomorph_outCollar
  disjoint_collars := by
    refine Disjoint.mono (Manifold.range_sumProdMap W.inCollar W'.inCollar).le
      (Manifold.range_sumProdMap W.outCollar W'.outCollar).le ?_
    simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨disjoint_image_of_injective Sum.inl_injective W.disjoint_collars, by
        rw [disjoint_left]; rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩; exact Sum.inr_ne_inl h.symm ⟩,
      ⟨by rw [disjoint_left]; rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩; exact Sum.inr_ne_inl h,
        disjoint_image_of_injective Sum.inr_injective W'.disjoint_collars⟩⟩
  boundary_eq := by
    rw [ModelWithCorners.boundary_disjointUnion, W.boundary_eq, W'.boundary_eq]
    ext q
    rcases q with q | q <;> constructor
    · rintro (⟨_, (⟨⟨a, t⟩, ha, rfl⟩ | ⟨⟨a, t⟩, ha, rfl⟩), h⟩ | ⟨_, _, h⟩)
      · exact Or.inl ⟨(Sum.inl a, t), ha, h⟩
      · exact Or.inr ⟨(Sum.inl a, t), ha, h⟩
      · exact absurd h Sum.inr_ne_inl
    · rintro (⟨⟨a | a, t⟩, ha, h⟩ | ⟨⟨a | a, t⟩, ha, h⟩)
      · exact Or.inl ⟨_, Or.inl ⟨(a, t), ha, rfl⟩, h⟩
      · exact absurd h Sum.inr_ne_inl
      · exact Or.inl ⟨_, Or.inr ⟨(a, t), ha, rfl⟩, h⟩
      · exact absurd h Sum.inr_ne_inl
    · rintro (⟨_, _, h⟩ | ⟨_, (⟨⟨a, t⟩, ha, rfl⟩ | ⟨⟨a, t⟩, ha, rfl⟩), h⟩)
      · exact absurd h Sum.inl_ne_inr
      · exact Or.inl ⟨(Sum.inr a, t), ha, h⟩
      · exact Or.inr ⟨(Sum.inr a, t), ha, h⟩
    · rintro (⟨⟨a | a, t⟩, ha, h⟩ | ⟨⟨a | a, t⟩, ha, h⟩)
      · exact absurd h Sum.inl_ne_inr
      · exact Or.inr ⟨_, Or.inl ⟨(a, t), ha, rfl⟩, h⟩
      · exact absurd h Sum.inl_ne_inr
      · exact Or.inr ⟨_, Or.inr ⟨(a, t), ha, rfl⟩, h⟩

/-- The collar of the top of a cylinder reverses orientation. -/
theorem isOrientationReversing_cylinderCollarTop (X : ClosedOrientedManifold d) :
    IsOrientationReversing X.collarOrientation X.cylinderOrientation
      (Manifold.cylinderCollarTop X.carrier) := by
  have hd : MDifferentiable (𝓡∂ 1) (𝓡∂ 1) Manifold.intervalCollar :=
    Manifold.contMDiff_intervalCollar.mdifferentiable (by simp)
  have hf : IsOrientationPreserving (ManifoldOrientation.halfSpace 1) (-ManifoldOrientation.Icc 0 1)
      (Manifold.intervalFlip ∘ Manifold.intervalCollar) :=
    isOrientationReversing_intervalFlip.comp isOrientationPreserving_intervalCollar
      (Manifold.intervalFlip.mdifferentiable (by simp)) hd
  show IsOrientationPreserving _ (-(X.orientation.prod (ManifoldOrientation.Icc 0 1))) _
  rw [ManifoldOrientation.neg_prod_right]
  exact (isOrientationPreserving_id X.orientation).prodMap hf mdifferentiable_id
    ((Manifold.intervalFlip.mdifferentiable (by simp)).comp hd)

open Canon.Manifold in
/-- The cylinder `X × [0, 1]` of an orientation-preserving diffeomorphism `φ : X → Y`, entered
by `x ↦ (x, 0)` and left by `y ↦ (φ⁻¹ y, 1)`.

-/
def cylinder (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ) : Bordism X Y where
  carrier := X.carrier × Icc (0 : ℝ) 1
  orientation := X.cylinderOrientation
  inCollar := cylinderCollarBot X.carrier
  outCollar := cylinderCollarTop X.carrier ∘ Prod.map φ.symm id
  isOpenEmbedding_inCollar := isOpenEmbedding_cylinderCollarBot
  isOpenEmbedding_outCollar := isOpenEmbedding_cylinderCollarTop.comp
    (φ.symm.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_cylinderCollarBot
  isLocalDiffeomorph_outCollar := fun p ↦
    ((φ.symm.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _
      (isLocalDiffeomorph_cylinderCollarTop _)
  isOrientationPreserving_inCollar :=
    (isOrientationPreserving_id X.orientation).prodMap isOrientationPreserving_intervalCollar
      mdifferentiable_id (contMDiff_intervalCollar.mdifferentiable (by simp))
  isOrientationReversing_outCollar :=
    (isOrientationReversing_cylinderCollarTop X).comp
      (hφ.symm_diffeomorph.prodMap (isOrientationPreserving_id _)
        (φ.symm.mdifferentiable (by simp)) mdifferentiable_id)
      (isLocalDiffeomorph_cylinderCollarTop.mdifferentiable (by simp))
      ((φ.symm.mdifferentiable (by simp)).prodMap mdifferentiable_id)
  disjoint_collars :=
    disjoint_range_cylinderCollar.mono_right (range_comp_subset_range _ _)
  boundary_eq := by
    refine boundary_cylinder.trans ?_
    congr 1
    · ext q
      exact ⟨fun ⟨x, h⟩ ↦ ⟨(x, 0), rfl, h⟩, fun ⟨⟨x, t⟩, ht, h⟩ ↦ ⟨x, by cases ht; exact h⟩⟩
    · ext q
      refine ⟨fun ⟨x, h⟩ ↦ ⟨(φ x, 0), rfl, ?_⟩, fun ⟨⟨y, t⟩, ht, h⟩ ↦
        ⟨φ.symm y, by cases ht; exact h⟩⟩
      rw [← h]
      simp

variable {Z : ClosedOrientedManifold d}

/-- The gluing datum of two composable bordisms. -/
def gluing (W : Bordism X Y) (W' : Bordism Y Z) :
    Canon.Manifold.CollarGluing (𝓡 d) Y.carrier W.carrier W'.carrier where
  collar₁ := W.outCollar
  collar₂ := W'.inCollar
  injective₁ := W.isOpenEmbedding_outCollar.injective
  injective₂ := W'.isOpenEmbedding_inCollar.injective
  isLocalDiffeomorph₁ := W.isLocalDiffeomorph_outCollar
  isLocalDiffeomorph₂ := W'.isLocalDiffeomorph_inCollar
  isClosed₁ :=
    (isCompact_range (W.isOpenEmbedding_outCollar.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  isClosed₂ :=
    (isCompact_range (W'.isOpenEmbedding_inCollar.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed

theorem inCollar_mem_away₁ (W : Bordism X Y) (W' : Bordism Y Z) (p : X.Collar) :
    W.inCollar p ∈ (W.gluing W').away₁ :=
  fun ⟨_, h⟩ ↦ disjoint_left.1 W.disjoint_collars ⟨p, rfl⟩ ⟨_, h⟩

theorem outCollar_mem_away₂ (W : Bordism X Y) (W' : Bordism Y Z) (p : Z.Collar) :
    W'.outCollar p ∈ (W.gluing W').away₂ :=
  fun ⟨_, h⟩ ↦ disjoint_left.1 W'.disjoint_collars ⟨_, h⟩ ⟨p, rfl⟩

theorem isLocalDiffeomorph_inl_inCollar (W : Bordism X Y) (W' : Bordism Y Z) :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ ((W.gluing W').inl ∘ W.inCollar) :=
  fun p ↦ (W.isLocalDiffeomorph_inCollar p).comp _ _
    ((W.gluing W').isLocalDiffeomorphAt_inl (W.inCollar_mem_away₁ W' p))

theorem isLocalDiffeomorph_inr_outCollar (W : Bordism X Y) (W' : Bordism Y Z) :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ ((W.gluing W').inr ∘ W'.outCollar) :=
  fun p ↦ (W'.isLocalDiffeomorph_outCollar p).comp _ _
    ((W.gluing W').isLocalDiffeomorphAt_inr (W.outCollar_mem_away₂ W' p))

theorem isOrientationPreserving_gluing₁ (W : Bordism X Y) (W' : Bordism Y Z) :
    IsOrientationPreserving (-Y.collarOrientation) W.orientation (W.gluing W').collar₁ := fun p ↦
  preservesOrientationAt_neg_left_iff.2 (W.isOrientationReversing_outCollar p)

theorem isOrientationReversing_gluing₂ (W : Bordism X Y) (W' : Bordism Y Z) :
    IsOrientationReversing (-Y.collarOrientation) W'.orientation (W.gluing W').collar₂ :=
  isOrientationPreserving_neg_neg_iff.2 W'.isOrientationPreserving_inCollar

/-- The orientation of the glued manifold, extending those of the two bordisms. -/
def compOrientation (W : Bordism X Y) (W' : Bordism Y Z) :
    ManifoldOrientation (collarModel d) (W.gluing W').Space :=
  (W.gluing W').orientation (W.isOrientationPreserving_gluing₁ W')
    (W.isOrientationReversing_gluing₂ W')

theorem isOrientationPreserving_inl_inCollar (W : Bordism X Y) (W' : Bordism Y Z) :
    IsOrientationPreserving X.collarOrientation (W.compOrientation W')
      ((W.gluing W').inl ∘ W.inCollar) := fun p ↦
  ((W.gluing W').preservesOrientationAt_inl (W.inCollar_mem_away₁ W' p)).comp
    (W.isOrientationPreserving_inCollar p)
    (((W.gluing W').isLocalDiffeomorphAt_inl (W.inCollar_mem_away₁ W' p)).mdifferentiableAt
      (by simp))
    ((W.isLocalDiffeomorph_inCollar p).mdifferentiableAt (by simp))

theorem isOrientationReversing_inr_outCollar (W : Bordism X Y) (W' : Bordism Y Z) :
    IsOrientationReversing Z.collarOrientation (W.compOrientation W')
      ((W.gluing W').inr ∘ W'.outCollar) := fun p ↦
  (preservesOrientationAt_neg_neg_iff.2
    ((W.gluing W').preservesOrientationAt_inr (W.outCollar_mem_away₂ W' p))).comp
    (W'.isOrientationReversing_outCollar p)
    (((W.gluing W').isLocalDiffeomorphAt_inr (W.outCollar_mem_away₂ W' p)).mdifferentiableAt
      (by simp))
    ((W'.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp))

/-- The composite of two bordisms: the second glued to the first along the collars of their
common boundary.

-/
def comp (W : Bordism X Y) (W' : Bordism Y Z) : Bordism X Z where
  carrier := (W.gluing W').Space
  orientation := W.compOrientation W'
  inCollar := (W.gluing W').inl ∘ W.inCollar
  outCollar := (W.gluing W').inr ∘ W'.outCollar
  isOpenEmbedding_inCollar := (W.isLocalDiffeomorph_inl_inCollar W').isOpenEmbedding
    ((W.gluing W').inl_injective.comp W.isOpenEmbedding_inCollar.injective)
  isOpenEmbedding_outCollar := (W.isLocalDiffeomorph_inr_outCollar W').isOpenEmbedding
    ((W.gluing W').inr_injective.comp W'.isOpenEmbedding_outCollar.injective)
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inl_inCollar W'
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_inr_outCollar W'
  isOrientationPreserving_inCollar := W.isOrientationPreserving_inl_inCollar W'
  isOrientationReversing_outCollar := W.isOrientationReversing_inr_outCollar W'
  disjoint_collars := by
    rw [disjoint_left]
    rintro q ⟨p, hp⟩ ⟨p', hp'⟩
    exact (W.gluing W').inl_ne_inr (W.inCollar_mem_away₁ W' p) (hp.trans hp'.symm)
  boundary_eq := by
    rw [(W.gluing W').boundary_eq, W.boundary_eq, W'.boundary_eq, image_comp, image_comp]
    congr 2
    · ext w
      refine ⟨?_, ?_⟩
      · rintro ⟨(h | ⟨⟨y, t⟩, ht, rfl⟩), hw⟩
        · exact h
        · exact absurd ⟨y, by cases ht; rfl⟩ hw
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Or.inl ⟨p, hp, rfl⟩, W.inCollar_mem_away₁ W' p⟩
    · ext w
      refine ⟨?_, ?_⟩
      · rintro ⟨(⟨⟨y, t⟩, ht, rfl⟩ | h), hw⟩
        · exact absurd ⟨y, by cases ht; rfl⟩ hw
        · exact h
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Or.inr ⟨p, hp, rfl⟩, W.outCollar_mem_away₂ W' p⟩

/-- The bordism with its incoming boundary reparametrised. -/
def precomp {X₀ : ClosedOrientedManifold d} (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
    (hφ : IsOrientationPreserving X₀.orientation X.orientation φ) (W : Bordism X Y) :
    Bordism X₀ Y where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := W.inCollar ∘ Prod.map φ id
  outCollar := W.outCollar
  isOpenEmbedding_inCollar := W.isOpenEmbedding_inCollar.comp
    (φ.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  isOpenEmbedding_outCollar := W.isOpenEmbedding_outCollar
  isLocalDiffeomorph_inCollar := fun p ↦
    ((φ.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _
      (W.isLocalDiffeomorph_inCollar _)
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  isOrientationPreserving_inCollar := W.isOrientationPreserving_inCollar.comp
    (hφ.prodMap (isOrientationPreserving_id _)
      (φ.mdifferentiable (by simp)) mdifferentiable_id)
    (W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp))
    ((φ.mdifferentiable (by simp)).prodMap mdifferentiable_id)
  isOrientationReversing_outCollar := W.isOrientationReversing_outCollar
  disjoint_collars := W.disjoint_collars.mono_left (range_comp_subset_range _ _)
  boundary_eq := by
    rw [W.boundary_eq]
    congr 1
    ext q
    exact ⟨fun ⟨⟨x, t⟩, ht, h⟩ ↦ ⟨(φ.symm x, t), ht, by simpa using h⟩,
      fun ⟨⟨x, t⟩, ht, h⟩ ↦ ⟨(φ x, t), ht, h⟩⟩

/-- The bordism with its outgoing boundary reparametrised. -/
def postcomp {Y₁ : ClosedOrientedManifold d} (W : Bordism X Y)
    (φ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
    (hφ : IsOrientationPreserving Y.orientation Y₁.orientation φ) : Bordism X Y₁ where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := W.inCollar
  outCollar := W.outCollar ∘ Prod.map φ.symm id
  isOpenEmbedding_inCollar := W.isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar := W.isOpenEmbedding_outCollar.comp
    (φ.symm.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outCollar := fun p ↦
    ((φ.symm.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _
      (W.isLocalDiffeomorph_outCollar _)
  isOrientationPreserving_inCollar := W.isOrientationPreserving_inCollar
  isOrientationReversing_outCollar := IsOrientationPreserving.comp
    W.isOrientationReversing_outCollar
    (hφ.symm_diffeomorph.prodMap (isOrientationPreserving_id _)
      (φ.symm.mdifferentiable (by simp)) mdifferentiable_id)
    (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp))
    ((φ.symm.mdifferentiable (by simp)).prodMap mdifferentiable_id)
  disjoint_collars := W.disjoint_collars.mono_right (range_comp_subset_range _ _)
  boundary_eq := by
    rw [W.boundary_eq]
    congr 1
    ext q
    exact ⟨fun ⟨⟨y, t⟩, ht, h⟩ ↦ ⟨(φ y, t), ht, by simpa using h⟩,
      fun ⟨⟨y, t⟩, ht, h⟩ ↦ ⟨(φ.symm y, t), ht, h⟩⟩

end Bordism

end Canon
