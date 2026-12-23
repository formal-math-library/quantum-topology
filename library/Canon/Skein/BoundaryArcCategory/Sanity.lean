/-
Tests for the monoidal category of marked surfaces with boundary arcs.
-/
import Canon.Skein.BoundaryArcCategory
import Canon.Skein.BoundaryArcSurface.Sanity

/-!
# Tests for the monoidal category of marked surfaces with boundary arcs

The marked annuli and discs and the embeddings between them are those of the tests of
`Canon.Skein.BoundaryArcSurface`.

* Identities: the map of an identity morphism is the identity map; an embedding of a marked
  surface into itself whose map is the identity is the identity morphism, so that the identity
  needs no order data; the identity of the bigon relates each of its two arcs to itself only.
* Composites: the map of `f ≫ g` is `g ∘ f`, and its order is lexicographic, as for the
  embeddings of marked annuli with three, two and one arcs.
* Morphisms: there are two different morphisms from the punctured bigon to the punctured
  monogon with the same map; there is a morphism from the unmarked annulus to the punctured
  monogon, and no morphism from a marked surface with a boundary arc to an unmarked one; the
  collar map of a marked annulus is an endomorphism that is not an isomorphism.
* The monoidal product: the boundary arcs of a product are those of the two factors, so the
  product of the bigon and the triangle has five boundary arcs; the unit has no point, it is an
  initial object, and it receives no morphism from a marked surface with a point.
* Products of morphisms: the map is the disjoint union of the maps, and the order is that of
  each factor, as for the product of the two morphisms from the punctured bigon to the punctured
  monogon; in a product with the identity of the bigon, the two arcs of the bigon are related
  to themselves only; the maps of the associator and of the inverse unitors; each factor embeds
  into a product.
* Composites of products: the map of a composite of products is the disjoint union of the
  composites of the maps, and its order is lexicographic in each factor, as for the product of
  the embeddings of marked annuli with three, two and one arcs with the inclusion of the
  punctured bigon.
-/

namespace Skein.BoundaryArcCategorySanity

universe u

open scoped Manifold ContDiff Topology

open Set Manifold MarkedDisc CategoryTheory MonoidalCategory BoundaryArcSurface
  Surface.CutExamples BoundaryArcSurfaceSanity

/-! ### Identities -/

/-- The map of an identity morphism is the identity map. -/
theorem id_toFun (M : BoundaryArcSurface.{u}) : (𝟙 M : M ⟶ M).toFun = id :=
  rfl

/-- The identity needs no order data: an embedding of a marked surface into itself whose map
is the identity is the identity morphism. -/
theorem eq_id_of_toFun_eq_id {M : BoundaryArcSurface.{u}} (f : M ⟶ M) (hf : f.toFun = id) :
    f = 𝟙 M :=
  Embedding.ext hf (funext fun _ => funext fun _ =>
    propext (Embedding.le_iff_of_toFun_eq_id f hf))

/-- The identity morphism of the bigon: its map is the identity, and its order relates each
of the two boundary arcs to itself only. -/
theorem id_bigon : (𝟙 bigon : bigon ⟶ bigon).toFun = id ∧
    ∀ a₁ a₂ : unitInterval → bigon, Embedding.le (𝟙 bigon) a₁ a₂ ↔
      a₁ = a₂ ∧ (a₁ = edgeParam 0 1 ∨ a₁ = edgeParam 2 3) := by
  refine ⟨rfl, fun a₁ a₂ => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨p, hp, rfl⟩, rfl⟩
    rcases hp with rfl | rfl
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨⟨(0, 1), Or.inl rfl, rfl⟩, rfl⟩
    · exact ⟨⟨(2, 3), Or.inr rfl, rfl⟩, rfl⟩

/-! ### Composites -/

/-- The map of a composite in the category of marked surfaces is the composite of the maps,
the first morphism being applied first. -/
theorem comp_toFun {M N P : BoundaryArcSurface.{u}} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun :=
  rfl

/-- The composite of the morphisms `threeHom` and `longHom` of marked annuli.  The first sends
the arcs of angles `[0, 1]`, `[2, 3]` into the arc `[0, 3]`, in this order, and the arc `[4, 5]`
into itself; the second sends the arcs `[0, 3]` and `[4, 5]` into the arc `[0, 5]`, with
`[4, 5]` below `[0, 3]`. -/
noncomputable def threeLongHom : annulus _ isMarking_three ⟶ annulus _ isMarking_whole :=
  (threeHom : annulus _ isMarking_three ⟶ annulus _ isMarking_long) ≫ longHom

/-- The order of a composite in the category is lexicographic.  In the composite of `threeHom`
and `longHom` the arc `[4, 5]` is below the arc `[0, 1]`, as their targets are in this order
for `longHom`, and the arc `[0, 1]` is below the arc `[2, 3]`, as they have the same target and
are in this order for `threeHom`; the arc `[2, 3]` is not below the arc `[4, 5]`. -/
theorem comp_le_lexicographic :
    Embedding.le threeLongHom (annulusEdgeParam 4 5) (annulusEdgeParam 0 1) ∧
      Embedding.le threeLongHom (annulusEdgeParam 0 1) (annulusEdgeParam 2 3) ∧
        ¬ Embedding.le threeLongHom (annulusEdgeParam 2 3) (annulusEdgeParam 4 5) := by
  obtain ⟨h₁, h₂⟩ := BoundaryArcSurfaceSanity.comp_le_lexicographic
  refine ⟨h₁, h₂, fun h₃ => ?_⟩
  have h₄ := Embedding.le_antisymm threeLongHom _ _
    (Embedding.le_trans threeLongHom _ _ _ h₂ h₃) h₁
  have h₅ := ((annulusEdgeParam_eq_iff ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).1 h₄).1
  norm_num at h₅

/-! ### Morphisms -/

/-- A morphism is more than its map: there are two different morphisms from the punctured bigon
to the punctured monogon with the same map, one for each order of the two arcs. -/
theorem exists_ne_and_toFun_eq :
    ∃ f g : puncturedBigon ⟶ puncturedMonogon, f ≠ g ∧ f.toFun = g.toFun :=
  ⟨inclusion, inclusionRev, inclusion_ne_inclusionRev, rfl⟩

/-- There is no morphism from a marked surface with a boundary arc to an unmarked surface. -/
theorem isEmpty_hom {M N : BoundaryArcSurface.{u}} (hM : M.arcs.Nonempty) (hN : N.arcs = ∅) :
    IsEmpty (M ⟶ N) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨a, ha⟩ := hM
  obtain ⟨a', ha', -⟩ := f.exists_sendsInto a ha
  rw [hN] at ha'
  exact ha'

/-- There is a morphism from the unmarked annulus to the punctured monogon. -/
theorem nonempty_hom_puncturedMonogon :
    Nonempty (annulus ∅ isMarking_empty ⟶ puncturedMonogon) :=
  ⟨annulusHom isMarking_empty isMarking_one (fun _ h => absurd h (notMem_empty _)) Prod.fst
    (injOn_empty _)⟩

/-- The collar map of a marked annulus is an endomorphism that is not an isomorphism: its map
is not surjective, while the map of an isomorphism has an inverse. -/
theorem not_isIso_shrinkHom {s : Set (ℝ × ℝ)} (hs : IsMarking s) :
    ¬ IsIso (C := BoundaryArcSurface.{0}) (X := annulus s hs) (Y := annulus s hs)
      (shrinkHom hs) := by
  rintro ⟨g, -, h⟩
  have h' : annulusShrink ∘ g.toFun = id := congrArg Embedding.toFun h
  exact not_surjective_annulusShrink fun p => ⟨g.toFun p, congrFun h' p⟩

/-! ### The monoidal product -/

/-- The boundary arcs of a product are the boundary arcs of the two factors: a map into a
product is a boundary arc exactly when it is a boundary arc of one of the two factors, followed
by the inclusion of this factor. -/
theorem mem_arcs_tensorObj_iff (M N : BoundaryArcSurface.{u}) (c : unitInterval → M ⊕ N) :
    c ∈ (M ⊗ N).arcs ↔ (∃ a ∈ M.arcs, c = Sum.inl ∘ a) ∨ ∃ a ∈ N.arcs, c = Sum.inr ∘ a := by
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩

/-- A product of marked surfaces with `m` and `n` boundary arcs has `m + n` boundary arcs. -/
theorem ncard_arcs_tensorObj (M N : BoundaryArcSurface.{u}) :
    (M ⊗ N).arcs.ncard = M.arcs.ncard + N.arcs.ncard := by
  have h₁ : Function.Injective
      fun a : unitInterval → M => (Sum.inl ∘ a : unitInterval → M ⊕ N) :=
    Sum.inl_injective.comp_left
  have h₂ : Function.Injective
      fun a : unitInterval → N => (Sum.inr ∘ a : unitInterval → M ⊕ N) :=
    Sum.inr_injective.comp_left
  have hd : Disjoint
      ((fun a : unitInterval → M => (Sum.inl ∘ a : unitInterval → M ⊕ N)) '' M.arcs)
      ((fun a : unitInterval → N => (Sum.inr ∘ a : unitInterval → M ⊕ N)) '' N.arcs) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
    exact inl_comp_ne_inr_comp e.symm
  exact (Set.ncard_union_eq hd (M.finite_arcs.image _) (N.finite_arcs.image _)).trans
    (by rw [Set.ncard_image_of_injective _ h₁, Set.ncard_image_of_injective _ h₂])

/-- The product of the bigon and the triangle has five boundary arcs. -/
theorem ncard_arcs_bigon_tensor_triangle : (bigon ⊗ triangle).arcs.ncard = 5 := by
  rw [ncard_arcs_tensorObj, ncard_arcs.2.1, ncard_arcs.2.2]

/-- The first factor of a product is the left summand.  The arc of angles `[0, 3]` of the
annulus is a boundary arc of the punctured monogon and not of the punctured bigon; in the
product of the punctured bigon and the punctured monogon it is a boundary arc on the right
summand and not on the left one. -/
theorem annulusEdgeParam_mem_arcs_tensorObj :
    Sum.inr ∘ annulusEdgeParam 0 3 ∈ (puncturedBigon ⊗ puncturedMonogon).arcs ∧
      Sum.inl ∘ annulusEdgeParam 0 3 ∉ (puncturedBigon ⊗ puncturedMonogon).arcs := by
  refine ⟨Or.inr ⟨_, ⟨(0, 3), rfl, rfl⟩, rfl⟩, ?_⟩
  rintro (⟨a, ha, e⟩ | ⟨a, -, e⟩)
  · rw [inl_comp_inj.1 e] at ha
    have h := (annulusEdgeParam_mem_arcs_annulus_iff isMarking_two (u₀ := 0) (u₁ := 3)
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩).1 ha
    rcases h with h | h <;> norm_num [Prod.ext_iff] at h
  · exact inl_comp_ne_inr_comp e.symm

/-- The unit of the monoidal product is the empty marked surface: it has no point. -/
theorem isEmpty_tensorUnit : IsEmpty (𝟙_ BoundaryArcSurface.{u}) :=
  inferInstanceAs (IsEmpty BoundaryArcSurface.empty.{u})

/-- The unit is an initial object: there is exactly one morphism from it to a marked
surface. -/
theorem nonempty_unique_hom_tensorUnit (M : BoundaryArcSurface.{u}) :
    Nonempty (Unique (𝟙_ BoundaryArcSurface.{u} ⟶ M)) := by
  have h : IsEmpty (𝟙_ BoundaryArcSurface.{u}) := isEmpty_tensorUnit
  let f : 𝟙_ BoundaryArcSurface.{u} ⟶ M :=
    Embedding.ofInjective (fun x => isEmptyElim x) (fun x => isEmptyElim x)
      (fun x => isEmptyElim x) (Manifold.Orientation.preserves_of_isEmpty _ _ _)
      (fun _ ha => ha.elim)
  exact ⟨⟨⟨f⟩, fun g => Embedding.ext_of_le_iff (funext fun x => isEmptyElim x)
    fun _ ha => ha.elim⟩⟩

/-- There is no morphism from a marked surface with a point to the unit. -/
theorem isEmpty_hom_tensorUnit (M : BoundaryArcSurface.{u}) (hM : Nonempty M) :
    IsEmpty (M ⟶ 𝟙_ BoundaryArcSurface.{u}) := by
  have h : IsEmpty (𝟙_ BoundaryArcSurface.{u}) := isEmpty_tensorUnit
  exact ⟨fun f => hM.elim fun x => isEmptyElim (f.toFun x)⟩

/-! ### Products of morphisms -/

/-- The map of a product of morphisms is the disjoint union of the two maps. -/
theorem tensorHom_toFun {M N M' N' : BoundaryArcSurface.{u}} (f : M ⟶ N) (g : M' ⟶ N') :
    (f ⊗ₘ g).toFun = Sum.map f.toFun g.toFun :=
  rfl

/-- The first factor of a product of morphisms acts on the left summand: the product of an
endomorphism `f` of a marked surface with the identity applies `f` to the points of the left
summand and fixes the points of the right summand. -/
theorem tensorHom_id_toFun {M : BoundaryArcSurface.{u}} (f : M ⟶ M) (x : M) :
    (f ⊗ₘ 𝟙 M).toFun (Sum.inl x) = Sum.inl (f.toFun x) ∧
      (f ⊗ₘ 𝟙 M).toFun (Sum.inr x) = Sum.inr x :=
  ⟨rfl, rfl⟩

/-- The order of a product of morphisms: two arcs of the first factor are in the order of the
first morphism, two arcs of the second factor are in the order of the second morphism, and an
arc of one factor is not comparable with an arc of the other. -/
theorem tensorHom_le_iff {M N M' N' : BoundaryArcSurface.{u}} (f : M ⟶ N) (g : M' ⟶ N')
    (a₁ a₂ : unitInterval → M) (b₁ b₂ : unitInterval → M') :
    (Embedding.le (f ⊗ₘ g) (Sum.inl ∘ a₁) (Sum.inl ∘ a₂) ↔ Embedding.le f a₁ a₂) ∧
      (Embedding.le (f ⊗ₘ g) (Sum.inr ∘ b₁) (Sum.inr ∘ b₂) ↔ Embedding.le g b₁ b₂) ∧
        ¬ Embedding.le (f ⊗ₘ g) (Sum.inl ∘ a₁) (Sum.inr ∘ b₁) ∧
          ¬ Embedding.le (f ⊗ₘ g) (Sum.inr ∘ b₁) (Sum.inl ∘ a₁) :=
  ⟨Embedding.sumMap_le_inl_inl f g, Embedding.sumMap_le_inr_inr f g,
    Embedding.not_sumMap_le_inl_inr f g, Embedding.not_sumMap_le_inr_inl f g⟩

/-- The identity morphism of the bigon in a product.  In the product of the identity of the
bigon with a morphism `f`, the map on the bigon is the identity map, and each of the two
boundary arcs of the bigon is related to itself only: the identity carries no order data. -/
theorem id_bigon_tensorHom {M N : BoundaryArcSurface.{0}} (f : M ⟶ N) :
    (∀ x : bigon, (𝟙 bigon ⊗ₘ f).toFun (Sum.inl x) = Sum.inl x) ∧
      ∀ a₁ a₂ : unitInterval → bigon,
        Embedding.le (𝟙 bigon ⊗ₘ f) (Sum.inl ∘ a₁) (Sum.inl ∘ a₂) ↔
          a₁ = a₂ ∧ (a₁ = edgeParam 0 1 ∨ a₁ = edgeParam 2 3) :=
  ⟨fun _ => rfl, fun a₁ a₂ => (Embedding.sumMap_le_inl_inl _ _).trans (id_bigon.2 a₁ a₂)⟩

/-- The product of the morphisms `inclusion` and `inclusionRev` from the punctured bigon to the
punctured monogon, which have the same map and put the arcs `[0, 1]` and `[2, 3]` in the two
different orders. -/
noncomputable def inclusionTensor :
    puncturedBigon ⊗ puncturedBigon ⟶ puncturedMonogon ⊗ puncturedMonogon :=
  (inclusion : puncturedBigon ⟶ puncturedMonogon) ⊗ₘ
    (inclusionRev : puncturedBigon ⟶ puncturedMonogon)

/-- A product of morphisms keeps the order of each factor.  In the product of `inclusion` and
`inclusionRev` the arc `[0, 1]` of the first punctured bigon is below its arc `[2, 3]`, while
in the second punctured bigon the arc `[2, 3]` is below the arc `[0, 1]` and not above it. -/
theorem inclusionTensor_le :
    Embedding.le inclusionTensor (Sum.inl ∘ annulusEdgeParam 0 1)
        (Sum.inl ∘ annulusEdgeParam 2 3) ∧
      Embedding.le inclusionTensor (Sum.inr ∘ annulusEdgeParam 2 3)
        (Sum.inr ∘ annulusEdgeParam 0 1) ∧
      ¬ Embedding.le inclusionTensor (Sum.inr ∘ annulusEdgeParam 0 1)
        (Sum.inr ∘ annulusEdgeParam 2 3) := by
  have hq : ∃ q ∈ ({((0 : ℝ), (3 : ℝ))} : Set (ℝ × ℝ)),
      (q.1 ≤ ((0 : ℝ), (1 : ℝ)).1 ∧ ((0 : ℝ), (1 : ℝ)).2 ≤ q.2) ∧
        q.1 ≤ ((2 : ℝ), (3 : ℝ)).1 ∧ ((2 : ℝ), (3 : ℝ)).2 ≤ q.2 :=
    ⟨(0, 3), rfl, ⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩
  have hq' : ∃ q ∈ ({((0 : ℝ), (3 : ℝ))} : Set (ℝ × ℝ)),
      (q.1 ≤ ((2 : ℝ), (3 : ℝ)).1 ∧ ((2 : ℝ), (3 : ℝ)).2 ≤ q.2) ∧
        q.1 ≤ ((0 : ℝ), (1 : ℝ)).1 ∧ ((0 : ℝ), (1 : ℝ)).2 ≤ q.2 :=
    ⟨(0, 3), rfl, ⟨by norm_num, le_rfl⟩, le_rfl, by norm_num⟩
  refine ⟨(Embedding.sumMap_le_inl_inl _ _).2 ?_, (Embedding.sumMap_le_inr_inr _ _).2 ?_,
    fun h => ?_⟩
  · exact (annulusHom_le_iff _ _ _ _ _ (p₁ := (0, 1)) (p₂ := (2, 3)) (Or.inl rfl)
      (Or.inr rfl)).2 ⟨hq, by norm_num⟩
  · exact (annulusHom_le_iff _ _ _ _ _ (p₁ := (2, 3)) (p₂ := (0, 1)) (Or.inr rfl)
      (Or.inl rfl)).2 ⟨hq', by norm_num⟩
  · have h' := ((annulusHom_le_iff _ _ _ _ _ (p₁ := (0, 1)) (p₂ := (2, 3)) (Or.inl rfl)
      (Or.inr rfl)).1 ((Embedding.sumMap_le_inr_inr _ _).1 h)).2
    norm_num at h'

/-! ### Composites of products -/

/-- The map of a composite of products of morphisms is the disjoint union of the composites of
the maps, the first morphisms being applied first. -/
theorem tensorHom_comp_toFun {M N P M' N' P' : BoundaryArcSurface.{u}} (f : M ⟶ N) (g : N ⟶ P)
    (f' : M' ⟶ N') (g' : N' ⟶ P') :
    ((f ⊗ₘ f') ≫ (g ⊗ₘ g')).toFun = Sum.map (g.toFun ∘ f.toFun) (g'.toFun ∘ f'.toFun) :=
  funext fun x => by cases x <;> rfl

/-- The composite of two products of morphisms: the product of `threeHom` and `inclusion`,
followed by the product of `longHom` and the identity of the punctured monogon.  On the first
factor it is the composite of `threeHom`, which sends the arcs `[0, 1]`, `[2, 3]` into the arc
`[0, 3]`, in this order, and the arc `[4, 5]` into itself, and of `longHom`, which sends the
arcs `[0, 3]` and `[4, 5]` into the arc `[0, 5]`, with `[4, 5]` below `[0, 3]`. -/
noncomputable def threeLongTensor :
    annulus _ isMarking_three ⊗ puncturedBigon ⟶ annulus _ isMarking_whole ⊗ puncturedMonogon :=
  ((threeHom : annulus _ isMarking_three ⟶ annulus _ isMarking_long) ⊗ₘ
      (inclusion : puncturedBigon ⟶ puncturedMonogon)) ≫
    ((longHom : annulus _ isMarking_long ⟶ annulus _ isMarking_whole) ⊗ₘ 𝟙 puncturedMonogon)

/-- The order of a composite of products is lexicographic in each factor.  On the first factor
of `threeLongTensor` the arc `[4, 5]` is below the arc `[0, 1]`, as their targets are in this
order for `longHom`, the arc `[0, 1]` is below the arc `[2, 3]`, as they have the same target
and are in this order for `threeHom`, and the arc `[2, 3]` is not below the arc `[4, 5]`.  On
the second factor the order is that of `inclusion`: the arc `[0, 1]` is below the arc `[2, 3]`
and not above it.  An arc of the first factor is not below an arc of the second. -/
theorem threeLongTensor_le :
    Embedding.le threeLongTensor (Sum.inl ∘ annulusEdgeParam 4 5)
        (Sum.inl ∘ annulusEdgeParam 0 1) ∧
      Embedding.le threeLongTensor (Sum.inl ∘ annulusEdgeParam 0 1)
        (Sum.inl ∘ annulusEdgeParam 2 3) ∧
      ¬ Embedding.le threeLongTensor (Sum.inl ∘ annulusEdgeParam 2 3)
        (Sum.inl ∘ annulusEdgeParam 4 5) ∧
      Embedding.le threeLongTensor (Sum.inr ∘ annulusEdgeParam 0 1)
        (Sum.inr ∘ annulusEdgeParam 2 3) ∧
      ¬ Embedding.le threeLongTensor (Sum.inr ∘ annulusEdgeParam 2 3)
        (Sum.inr ∘ annulusEdgeParam 0 1) ∧
      ¬ Embedding.le threeLongTensor (Sum.inl ∘ annulusEdgeParam 0 1)
        (Sum.inr ∘ annulusEdgeParam 0 1) := by
  have e : threeLongTensor = threeLongHom ⊗ₘ (inclusion : puncturedBigon ⟶ puncturedMonogon) := by
    rw [threeLongTensor, threeLongHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id]
  have hq : ∃ q ∈ ({((0 : ℝ), (3 : ℝ))} : Set (ℝ × ℝ)),
      (q.1 ≤ ((0 : ℝ), (1 : ℝ)).1 ∧ ((0 : ℝ), (1 : ℝ)).2 ≤ q.2) ∧
        q.1 ≤ ((2 : ℝ), (3 : ℝ)).1 ∧ ((2 : ℝ), (3 : ℝ)).2 ≤ q.2 :=
    ⟨(0, 3), rfl, ⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := comp_le_lexicographic
  rw [e]
  refine ⟨(Embedding.sumMap_le_inl_inl _ _).2 h₁, (Embedding.sumMap_le_inl_inl _ _).2 h₂,
    fun h => h₃ ((Embedding.sumMap_le_inl_inl _ _).1 h), (Embedding.sumMap_le_inr_inr _ _).2 ?_,
    fun h => ?_, Embedding.not_sumMap_le_inl_inr _ _⟩
  · exact (annulusHom_le_iff _ _ _ _ _ (p₁ := (0, 1)) (p₂ := (2, 3)) (Or.inl rfl)
      (Or.inr rfl)).2 ⟨hq, by norm_num⟩
  · have h' := ((annulusHom_le_iff _ _ _ _ _ (p₁ := (2, 3)) (p₂ := (0, 1)) (Or.inr rfl)
      (Or.inl rfl)).1 ((Embedding.sumMap_le_inr_inr _ _).1 h)).2
    norm_num at h'

/-- The map of the associator is the associativity map of disjoint unions, and the maps of the
inverses of the left and right unitors are the inclusions of the second and of the first
summand. -/
theorem associator_hom_toFun (M N P : BoundaryArcSurface.{u}) :
    (α_ M N P).hom.toFun = Equiv.sumAssoc M N P ∧ (λ_ M).inv.toFun = Sum.inr ∧
      (ρ_ M).inv.toFun = Sum.inl :=
  ⟨rfl, rfl, rfl⟩

/-- Each factor embeds into a product: there are morphisms from `M` and from `N` to the product
of `M` and `N` whose maps are the inclusions of the summands. -/
theorem exists_hom_toFun_eq_inl (M N : BoundaryArcSurface.{u}) :
    (∃ f : M ⟶ M ⊗ N, f.toFun = Sum.inl) ∧ ∃ g : N ⟶ M ⊗ N, g.toFun = Sum.inr := by
  obtain ⟨⟨⟨i⟩, -⟩⟩ := nonempty_unique_hom_tensorUnit N
  obtain ⟨⟨⟨j⟩, -⟩⟩ := nonempty_unique_hom_tensorUnit M
  exact ⟨⟨(ρ_ M).inv ≫ (M ◁ i), funext fun x => rfl⟩,
    ⟨(λ_ N).inv ≫ (j ▷ N), funext fun x => rfl⟩⟩

end Skein.BoundaryArcCategorySanity
