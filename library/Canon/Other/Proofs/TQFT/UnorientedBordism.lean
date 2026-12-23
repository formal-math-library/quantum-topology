import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.SumCollar
import Canon.Other.Proofs.TQFT.Bordism
import Canon.Other.Proofs.TQFT.ClosedManifold

/-!
# Unoriented bordisms with collars

Collared bordisms between closed manifolds, without orientations.

## Main definitions

* `Canon.UnorientedBordism X Y`, with `IsEquivalent`, `cylinder`, `sum` and `comp`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Canon

/-- A bordism from `X` to `Y`: a compact `(d + 1)`-manifold with boundary and disjoint collars of
`X` and of `Y`, whose zero sections make up the whole boundary, so that they identify the boundary
with `X ⊔ Y`.


-/
structure UnorientedBordism {d : ℕ} (X Y : ClosedManifold d) : Type 1 where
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
  /-- The collar of the incoming boundary. -/
  inCollar : X.Collar → carrier
  /-- The collar of the outgoing boundary. -/
  outCollar : Y.Collar → carrier
  isOpenEmbedding_inCollar : IsOpenEmbedding inCollar
  isOpenEmbedding_outCollar : IsOpenEmbedding outCollar
  isLocalDiffeomorph_inCollar : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ inCollar
  isLocalDiffeomorph_outCollar : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ outCollar
  disjoint_collars : Disjoint (range inCollar) (range outCollar)
  boundary_eq : (collarModel d).boundary carrier =
    (inCollar '' {p | p.2 = 0}) ∪ (outCollar '' {p | p.2 = 0})

instance {d : ℕ} {X Y : ClosedManifold d} (W : UnorientedBordism X Y) :
    TopologicalSpace W.carrier :=
  W.topologicalSpace

instance {d : ℕ} {X Y : ClosedManifold d} (W : UnorientedBordism X Y) :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W.carrier :=
  W.chartedSpace

instance {d : ℕ} {X Y : ClosedManifold d} (W : UnorientedBordism X Y) :
    IsManifold (collarModel d) ∞ W.carrier :=
  W.isManifold

instance {d : ℕ} {X Y : ClosedManifold d} (W : UnorientedBordism X Y) : T2Space W.carrier :=
  W.t2Space

instance {d : ℕ} {X Y : ClosedManifold d} (W : UnorientedBordism X Y) : CompactSpace W.carrier :=
  W.compactSpace

namespace UnorientedBordism

variable {d : ℕ} {X Y : ClosedManifold d}

/-- The incoming boundary: the zero section of the incoming collar. -/
def inBoundary (W : UnorientedBordism X Y) : Set W.carrier := range fun x ↦ W.inCollar (x, 0)

/-- The outgoing boundary: the zero section of the outgoing collar. -/
def outBoundary (W : UnorientedBordism X Y) : Set W.carrier := range fun y ↦ W.outCollar (y, 0)

/-- Two bordisms are equivalent if a diffeomorphism between them agrees with both pairs of
collars near the zero sections.

-/
def IsEquivalent (W W' : UnorientedBordism X Y) : Prop :=
  ∃ φ : W.carrier ≃ₘ^∞⟮collarModel d, collarModel d⟯ W'.carrier,
    (∀ x, φ ∘ W.inCollar =ᶠ[𝓝 (x, 0)] W'.inCollar) ∧
    ∀ y, φ ∘ W.outCollar =ᶠ[𝓝 (y, 0)] W'.outCollar

theorem IsEquivalent.refl (W : UnorientedBordism X Y) : IsEquivalent W W :=
  ⟨Diffeomorph.refl _ _ _, fun _ ↦ .rfl, fun _ ↦ .rfl⟩

theorem IsEquivalent.symm {W W' : UnorientedBordism X Y}
    (h : IsEquivalent W W') : IsEquivalent W' W := by
  obtain ⟨φ, hin, hout⟩ := h
  exact ⟨φ.symm,
    fun x ↦ (hin x).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm,
    fun y ↦ (hout y).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm⟩

theorem IsEquivalent.trans {W W' W'' : UnorientedBordism X Y} (h : IsEquivalent W W')
    (h' : IsEquivalent W' W'') : IsEquivalent W W'' := by
  obtain ⟨φ, hin, hout⟩ := h
  obtain ⟨ψ, hin', hout'⟩ := h'
  refine ⟨φ.trans ψ,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · filter_upwards [hin x, hin' x] with p hp hp'
    simp_all
  · filter_upwards [hout y, hout' y] with p hp hp'
    simp_all

variable {X' Y' : ClosedManifold d}

/-- The disjoint union of two bordisms.

-/
def sum (W : UnorientedBordism X Y) (W' : UnorientedBordism X' Y') :
    UnorientedBordism (X.disjointUnion X') (Y.disjointUnion Y') where
  carrier := W.carrier ⊕ W'.carrier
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

open Canon.Manifold in
/-- The mapping cylinder of a diffeomorphism `φ : X → Y`: the product `X × [0, 1]`, entered at
`(x, 0)` and left at `(φ⁻¹ y, 1)`. That of the identity is the cylinder on `X`.

-/
def cylinder (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier) : UnorientedBordism X Y where
  carrier := X.carrier × Icc (0 : ℝ) 1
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

variable {Z : ClosedManifold d}

/-- The gluing datum of two composable bordisms. -/
def gluing (W : UnorientedBordism X Y) (W' : UnorientedBordism Y Z) :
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

theorem inCollar_mem_away₁ (W : UnorientedBordism X Y) (W' : UnorientedBordism Y Z) (p : X.Collar) :
    W.inCollar p ∈ (W.gluing W').away₁ :=
  fun ⟨_, h⟩ ↦ disjoint_left.1 W.disjoint_collars ⟨p, rfl⟩ ⟨_, h⟩

theorem outCollar_mem_away₂ (W : UnorientedBordism X Y) (W' : UnorientedBordism Y Z)
    (p : Z.Collar) :
    W'.outCollar p ∈ (W.gluing W').away₂ :=
  fun ⟨_, h⟩ ↦ disjoint_left.1 W'.disjoint_collars ⟨_, h⟩ ⟨p, rfl⟩

theorem isLocalDiffeomorph_inl_inCollar (W : UnorientedBordism X Y) (W' : UnorientedBordism Y Z) :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ ((W.gluing W').inl ∘ W.inCollar) :=
  fun p ↦ (W.isLocalDiffeomorph_inCollar p).comp _ _
    ((W.gluing W').isLocalDiffeomorphAt_inl (W.inCollar_mem_away₁ W' p))

theorem isLocalDiffeomorph_inr_outCollar (W : UnorientedBordism X Y) (W' : UnorientedBordism Y Z) :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ ((W.gluing W').inr ∘ W'.outCollar) :=
  fun p ↦ (W'.isLocalDiffeomorph_outCollar p).comp _ _
    ((W.gluing W').isLocalDiffeomorphAt_inr (W.outCollar_mem_away₂ W' p))

/-- The composite of two bordisms: the second glued to the first along the collars of their
common boundary.


-/
def comp (W : UnorientedBordism X Y) (W' : UnorientedBordism Y Z) : UnorientedBordism X Z where
  carrier := (W.gluing W').Space
  inCollar := (W.gluing W').inl ∘ W.inCollar
  outCollar := (W.gluing W').inr ∘ W'.outCollar
  isOpenEmbedding_inCollar := (W.isLocalDiffeomorph_inl_inCollar W').isOpenEmbedding
    ((W.gluing W').inl_injective.comp W.isOpenEmbedding_inCollar.injective)
  isOpenEmbedding_outCollar := (W.isLocalDiffeomorph_inr_outCollar W').isOpenEmbedding
    ((W.gluing W').inr_injective.comp W'.isOpenEmbedding_outCollar.injective)
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inl_inCollar W'
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_inr_outCollar W'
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
def precomp {X₀ : ClosedManifold d} (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
    (W : UnorientedBordism X Y) :
    UnorientedBordism X₀ Y where
  carrier := W.carrier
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
  disjoint_collars := W.disjoint_collars.mono_left (range_comp_subset_range _ _)
  boundary_eq := by
    rw [W.boundary_eq]
    congr 1
    ext q
    exact ⟨fun ⟨⟨x, t⟩, ht, h⟩ ↦ ⟨(φ.symm x, t), ht, by simpa using h⟩,
      fun ⟨⟨x, t⟩, ht, h⟩ ↦ ⟨(φ x, t), ht, h⟩⟩

/-- The bordism with its outgoing boundary reparametrised. -/
def postcomp {Y₁ : ClosedManifold d} (W : UnorientedBordism X Y)
    (φ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier) : UnorientedBordism X Y₁ where
  carrier := W.carrier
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
  disjoint_collars := W.disjoint_collars.mono_right (range_comp_subset_range _ _)
  boundary_eq := by
    rw [W.boundary_eq]
    congr 1
    ext q
    exact ⟨fun ⟨⟨y, t⟩, ht, h⟩ ↦ ⟨(φ y, t), ht, by simpa using h⟩,
      fun ⟨⟨y, t⟩, ht, h⟩ ↦ ⟨(φ.symm y, t), ht, h⟩⟩

end UnorientedBordism

end Canon

