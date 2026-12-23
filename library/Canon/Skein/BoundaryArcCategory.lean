/-
The monoidal category of marked surfaces with boundary arcs.
-/
import Canon.Skein.BoundaryArcSum
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The monoidal category of marked surfaces with boundary arcs

Marked surfaces with boundary arcs (`Skein.BoundaryArcSurface`) and their embeddings
(`Skein.BoundaryArcSurface.Embedding`) form a category.  The identity morphism is the identity
map, and the composite is that of `Skein.BoundaryArcSurface.Embedding.comp`, with the
lexicographic order.  The disjoint union of marked surfaces and of embeddings
(`Skein.BoundaryArcSurface.sum`, `Skein.BoundaryArcSurface.Embedding.sumMap`) makes it a
monoidal category, whose unit is the empty marked surface.

## Main definitions

* `Skein.BoundaryArcSurface.Embedding.ofInjective`: the embedding given by a smooth injective
  map that preserves orientation and carries every boundary arc onto a boundary arc.
* `Skein.BoundaryArcSurface.Embedding.id`: the identity embedding of a marked surface.
* `Skein.BoundaryArcSurface.category`: the category of marked surfaces.  Its laws are those of
  `Canon.Lemmas.Skein.BoundaryArcComp`: the composite of embeddings is associative, and
  composing with an embedding whose map is the identity does nothing.
* `Skein.BoundaryArcSurface.empty`: the empty marked surface.
* `Skein.BoundaryArcSurface.Embedding.sumAssoc`, `Skein.BoundaryArcSurface.Embedding.emptySum`,
  `Skein.BoundaryArcSurface.Embedding.sumEmpty`: the associativity and unit embeddings; their
  inverses are `sumAssocSymm`, `emptySumSymm` and `sumEmptySymm`.
* `Skein.BoundaryArcSurface.monoidalCategory`: the monoidal category of marked surfaces.

## Main statements

* `Skein.BoundaryArcSurface.Embedding.sumMap_id_id`: the disjoint union of two identity
  embeddings is the identity embedding.
* `Skein.BoundaryArcSurface.Embedding.sumMap_comp_sumAssoc`,
  `Skein.BoundaryArcSurface.Embedding.sumMap_comp_emptySum`,
  `Skein.BoundaryArcSurface.Embedding.sumMap_comp_sumEmpty`: the associativity and unit
  embeddings are natural.
* `Skein.BoundaryArcSurface.Embedding.sumAssoc_pentagon`,
  `Skein.BoundaryArcSurface.Embedding.sumAssoc_triangle`: the pentagon and triangle identities.
-/

universe u

open scoped Manifold ContDiff

namespace Skein

namespace BoundaryArcSurface

namespace Embedding

variable {M N : BoundaryArcSurface.{u}}

/-- The embedding of marked surfaces given by a smooth injective map `φ` that preserves
orientation and carries every boundary arc `a` of `M` onto a boundary arc of `N`, in the sense
that `φ ∘ a` is a boundary arc of `N`.  Different boundary arcs are sent into different boundary
arcs, so there is no order to choose: the relation `le` is equality of boundary arcs.  The map
is a proper embedding because `M` is compact and `N` is Hausdorff. -/
noncomputable def ofInjective (φ : M → N) (h₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ)
    (h₂ : Function.Injective φ) (h₃ : M.orientation.Preserves N.orientation φ)
    (h₄ : ∀ a ∈ M.arcs, φ ∘ a ∈ N.arcs) : Embedding M N where
  toFun := φ
  contMDiff := h₁
  isEmbedding := (h₁.continuous.isClosedEmbedding h₂).isEmbedding
  isProperMap := h₁.continuous.isProperMap
  preserves := h₃
  exists_sendsInto a ha := ⟨φ ∘ a, h₄ a ha, sendsInto_comp_self φ a⟩
  le a₁ a₂ := a₁ ∈ M.arcs ∧ a₁ = a₂
  exists_of_le := by
    rintro a _ ⟨ha, rfl⟩
    exact ⟨ha, ha, φ ∘ a, h₄ a ha, sendsInto_comp_self φ a, sendsInto_comp_self φ a⟩
  le_refl a ha := ⟨ha, rfl⟩
  le_trans := by
    rintro a _ _ ⟨ha, rfl⟩ ⟨-, rfl⟩
    exact ⟨ha, rfl⟩
  le_antisymm a₁ a₂ h _ := h.2
  le_total a₁ ha₁ a₂ ha₂ b hb h₁' h₂' :=
    Or.inl ⟨ha₁, h₂.comp_left
      ((N.eq_of_sendsInto (h₄ a₁ ha₁) hb (sendsInto_comp_self φ a₁) h₁').trans
        (N.eq_of_sendsInto (h₄ a₂ ha₂) hb (sendsInto_comp_self φ a₂) h₂').symm)⟩

/-- The **identity embedding** of a marked surface: the identity map.  Every boundary arc is
sent into itself and into no other boundary arc, so there is no order to choose: the relation
`le` is equality of boundary arcs. -/
protected noncomputable def id (M : BoundaryArcSurface.{u}) : Embedding M M :=
  ofInjective id contMDiff_id Function.injective_id (Manifold.Orientation.Preserves.id _)
    fun _ ha => ha

end Embedding

/-- The **category of marked surfaces**: the objects are the marked surfaces
(`Skein.BoundaryArcSurface`) and the morphisms are the embeddings of marked surfaces
(`Skein.BoundaryArcSurface.Embedding`).  The identity morphism is the identity map, which needs
no order data.  The composite of `f : (Σ, A) → (Σ', A')` and `g : (Σ', A') → (Σ'', A'')` is
`Skein.BoundaryArcSurface.Embedding.comp`: it has the underlying map `g ∘ f` and the
lexicographic order, which, for arcs `a₁`, `a₂` of `A` sent by `f` into `b₁`, `b₂`, sets
`a₁ < a₂` if `b₁ < b₂` in the order of `g`, or if `b₁ = b₂` and `a₁ < a₂` in the order of
`f`. -/
noncomputable instance category : CategoryTheory.Category.{u} BoundaryArcSurface.{u} where
  Hom := Embedding
  id := Embedding.id
  comp f g := f.comp g
  id_comp f := Embedding.comp_eq_right_of_toFun_eq_id _ rfl f
  comp_id f := Embedding.comp_eq_left_of_toFun_eq_id f _ rfl
  assoc := Embedding.comp_assoc

/-! ### The unit, and the associativity and unit embeddings -/

/-- The **empty marked surface**: the empty surface, which has no boundary arc. -/
noncomputable def empty : BoundaryArcSurface.{u} :=
  letI : ChartedSpace (EuclideanHalfSpace 2) PEmpty.{u + 1} := ChartedSpace.empty _ _
  { carrier := PEmpty.{u + 1}
    orientation := Manifold.Orientation.ofIsEmpty
    arcs := ∅
    finite_arcs := Set.finite_empty
    isBoundaryArc := by simp
    disjoint := by simp }

instance : IsEmpty empty.{u} := inferInstanceAs (IsEmpty PEmpty.{u + 1})

namespace Embedding

variable {M N P M' N' P' : BoundaryArcSurface.{u}}

/-- The associativity map carries the boundary arcs of `(M ⊔ N) ⊔ P` onto those of
`M ⊔ (N ⊔ P)`. -/
theorem sumAssoc_comp_mem_arcs (M N P : BoundaryArcSurface.{u}) :
    ∀ c ∈ ((M.sum N).sum P).arcs, Equiv.sumAssoc M N P ∘ c ∈ (M.sum (N.sum P)).arcs := by
  rintro _ (⟨_, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩), rfl⟩ | ⟨a, ha, rfl⟩)
  · exact Or.inl ⟨a, ha, rfl⟩
  · exact Or.inr ⟨_, Or.inl ⟨a, ha, rfl⟩, rfl⟩
  · exact Or.inr ⟨_, Or.inr ⟨a, ha, rfl⟩, rfl⟩

/-- The inverse of the associativity map carries the boundary arcs of `M ⊔ (N ⊔ P)` onto those
of `(M ⊔ N) ⊔ P`. -/
theorem sumAssoc_symm_comp_mem_arcs (M N P : BoundaryArcSurface.{u}) :
    ∀ c ∈ (M.sum (N.sum P)).arcs,
      (Equiv.sumAssoc M N P).symm ∘ c ∈ ((M.sum N).sum P).arcs := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨_, (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩), rfl⟩)
  · exact Or.inl ⟨_, Or.inl ⟨a, ha, rfl⟩, rfl⟩
  · exact Or.inl ⟨_, Or.inr ⟨a, ha, rfl⟩, rfl⟩
  · exact Or.inr ⟨a, ha, rfl⟩

/-- The map `∅ ⊔ M → M` carries the boundary arcs of `∅ ⊔ M` onto those of `M`. -/
theorem emptySum_comp_mem_arcs (M : BoundaryArcSurface.{u}) :
    ∀ c ∈ (empty.sum M).arcs, Equiv.emptySum empty.{u} M ∘ c ∈ M.arcs := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact ha.elim
  · exact ha

/-- The map `M ⊔ ∅ → M` carries the boundary arcs of `M ⊔ ∅` onto those of `M`. -/
theorem sumEmpty_comp_mem_arcs (M : BoundaryArcSurface.{u}) :
    ∀ c ∈ (M.sum empty).arcs, Equiv.sumEmpty M empty.{u} ∘ c ∈ M.arcs := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact ha
  · exact ha.elim

/-- The associativity embedding `(M ⊔ N) ⊔ P → M ⊔ (N ⊔ P)` of disjoint unions of marked
surfaces. -/
noncomputable def sumAssoc (M N P : BoundaryArcSurface.{u}) :
    Embedding ((M.sum N).sum P) (M.sum (N.sum P)) :=
  ofInjective (Equiv.sumAssoc M N P) (Diffeomorph.sumAssoc (𝓡∂ 2) M ∞ N P).contMDiff
    (Equiv.injective _) (Manifold.Orientation.preserves_sumAssoc _ _ _)
    (sumAssoc_comp_mem_arcs M N P)

/-- The inverse `M ⊔ (N ⊔ P) → (M ⊔ N) ⊔ P` of the associativity embedding. -/
noncomputable def sumAssocSymm (M N P : BoundaryArcSurface.{u}) :
    Embedding (M.sum (N.sum P)) ((M.sum N).sum P) :=
  ofInjective (Equiv.sumAssoc M N P).symm
    (Diffeomorph.sumAssoc (𝓡∂ 2) M ∞ N P).symm.contMDiff (Equiv.injective _)
    (Manifold.Orientation.preserves_sumAssoc_symm _ _ _) (sumAssoc_symm_comp_mem_arcs M N P)

/-- The left unit embedding `∅ ⊔ M → M`. -/
noncomputable def emptySum (M : BoundaryArcSurface.{u}) : Embedding (empty.sum M) M :=
  ofInjective (Equiv.emptySum empty.{u} M)
    ((Diffeomorph.sumComm (𝓡∂ 2) empty.{u} ∞ M).trans
      (Diffeomorph.sumEmpty (𝓡∂ 2) M ∞)).contMDiff
    (Equiv.injective _) (Manifold.Orientation.preserves_emptySum _ _) (emptySum_comp_mem_arcs M)

/-- The inverse `M → ∅ ⊔ M` of the left unit embedding: the inclusion of the right summand. -/
noncomputable def emptySumSymm (M : BoundaryArcSurface.{u}) : Embedding M (empty.sum M) :=
  ofInjective Sum.inr ContMDiff.inr Sum.inr_injective (Manifold.Orientation.preserves_inr _ _)
    fun a ha => Or.inr ⟨a, ha, rfl⟩

/-- The right unit embedding `M ⊔ ∅ → M`. -/
noncomputable def sumEmpty (M : BoundaryArcSurface.{u}) : Embedding (M.sum empty) M :=
  ofInjective (Equiv.sumEmpty M empty.{u}) (Diffeomorph.sumEmpty (𝓡∂ 2) M ∞).contMDiff
    (Equiv.injective _) (Manifold.Orientation.preserves_sumEmpty _ _) (sumEmpty_comp_mem_arcs M)

/-- The inverse `M → M ⊔ ∅` of the right unit embedding: the inclusion of the left summand. -/
noncomputable def sumEmptySymm (M : BoundaryArcSurface.{u}) : Embedding M (M.sum empty) :=
  ofInjective Sum.inl ContMDiff.inl Sum.inl_injective (Manifold.Orientation.preserves_inl _ _)
    fun a ha => Or.inl ⟨a, ha, rfl⟩

/-! ### The laws of the disjoint union -/

/-- The disjoint union of two identity embeddings is the identity embedding. -/
theorem sumMap_id_id (M N : BoundaryArcSurface.{u}) :
    (Embedding.id M).sumMap (Embedding.id N) = Embedding.id (M.sum N) :=
  ext_of_comp_mem Sum.map_id_id (sumMap_comp_mem (fun _ ha => ha) fun _ ha => ha)

/-- A disjoint union of embeddings is the composite of the disjoint unions of each of them with
an identity embedding. -/
theorem sumMap_eq_comp (f : Embedding M N) (g : Embedding M' N') :
    f.sumMap g = (f.sumMap (Embedding.id M')).comp ((Embedding.id N).sumMap g) := by
  rw [sumMap_comp_sumMap, comp_eq_left_of_toFun_eq_id f _ rfl,
    comp_eq_right_of_toFun_eq_id _ rfl g]

/-- The associativity embedding is natural. -/
theorem sumMap_comp_sumAssoc (f : Embedding M M') (g : Embedding N N') (h : Embedding P P') :
    ((f.sumMap g).sumMap h).comp (sumAssoc M' N' P') =
      (sumAssoc M N P).comp (f.sumMap (g.sumMap h)) := by
  refine ext_of_le_iff (funext ?_) fun c₁ hc₁ c₂ hc₂ => ?_
  · rintro ((x | x) | x) <;> rfl
  rw [comp_le_iff_of_comp_mem_right _ _ (sumAssoc_comp_mem_arcs M' N' P'),
    comp_le_iff_of_comp_mem_left _ _ (sumAssoc_comp_mem_arcs M N P) hc₁ hc₂]
  rcases hc₁ with ⟨_, ⟨a₁, ha₁, rfl⟩ | ⟨a₁, ha₁, rfl⟩, rfl⟩ | ⟨a₁, ha₁, rfl⟩ <;>
    rcases hc₂ with ⟨_, ⟨a₂, ha₂, rfl⟩ | ⟨a₂, ha₂, rfl⟩, rfl⟩ | ⟨a₂, ha₂, rfl⟩
  · exact (sumMap_le_inl_inl _ _).trans ((sumMap_le_inl_inl _ _).trans
      (sumMap_le_inl_inl f (g.sumMap h)).symm)
  · exact iff_of_false
      (fun h' => not_sumMap_le_inl_inr f g ((sumMap_le_inl_inl (f.sumMap g) h).1 h'))
      (not_sumMap_le_inl_inr f (g.sumMap h))
  · exact iff_of_false (not_sumMap_le_inl_inr (f.sumMap g) h)
      (not_sumMap_le_inl_inr f (g.sumMap h))
  · exact iff_of_false
      (fun h' => not_sumMap_le_inr_inl f g ((sumMap_le_inl_inl (f.sumMap g) h).1 h'))
      (not_sumMap_le_inr_inl f (g.sumMap h))
  · exact (sumMap_le_inl_inl (f.sumMap g) h).trans ((sumMap_le_inr_inr f g).trans
      ((sumMap_le_inr_inr f (g.sumMap h)).trans (sumMap_le_inl_inl g h)).symm)
  · exact iff_of_false (not_sumMap_le_inl_inr (f.sumMap g) h)
      fun h' => not_sumMap_le_inl_inr g h ((sumMap_le_inr_inr f (g.sumMap h)).1 h')
  · exact iff_of_false (not_sumMap_le_inr_inl (f.sumMap g) h)
      (not_sumMap_le_inr_inl f (g.sumMap h))
  · exact iff_of_false (not_sumMap_le_inr_inl (f.sumMap g) h)
      fun h' => not_sumMap_le_inr_inl g h ((sumMap_le_inr_inr f (g.sumMap h)).1 h')
  · exact (sumMap_le_inr_inr (f.sumMap g) h).trans
      ((sumMap_le_inr_inr f (g.sumMap h)).trans (sumMap_le_inr_inr g h)).symm

/-- The left unit embedding is natural. -/
theorem sumMap_comp_emptySum (f : Embedding M N) :
    ((Embedding.id empty).sumMap f).comp (emptySum N) = (emptySum M).comp f := by
  refine ext_of_le_iff (funext ?_) fun c₁ hc₁ c₂ hc₂ => ?_
  · rintro (x | x)
    · exact isEmptyElim x
    · rfl
  rw [comp_le_iff_of_comp_mem_right _ _ (emptySum_comp_mem_arcs N),
    comp_le_iff_of_comp_mem_left _ _ (emptySum_comp_mem_arcs M) hc₁ hc₂]
  rcases hc₁ with ⟨a₁, ha₁, rfl⟩ | ⟨a₁, ha₁, rfl⟩
  · exact ha₁.elim
  rcases hc₂ with ⟨a₂, ha₂, rfl⟩ | ⟨a₂, ha₂, rfl⟩
  · exact ha₂.elim
  exact sumMap_le_inr_inr _ _

/-- The right unit embedding is natural. -/
theorem sumMap_comp_sumEmpty (f : Embedding M N) :
    (f.sumMap (Embedding.id empty)).comp (sumEmpty N) = (sumEmpty M).comp f := by
  refine ext_of_le_iff (funext ?_) fun c₁ hc₁ c₂ hc₂ => ?_
  · rintro (x | x)
    · rfl
    · exact isEmptyElim x
  rw [comp_le_iff_of_comp_mem_right _ _ (sumEmpty_comp_mem_arcs N),
    comp_le_iff_of_comp_mem_left _ _ (sumEmpty_comp_mem_arcs M) hc₁ hc₂]
  rcases hc₁ with ⟨a₁, ha₁, rfl⟩ | ⟨a₁, ha₁, rfl⟩
  swap
  · exact ha₁.elim
  rcases hc₂ with ⟨a₂, ha₂, rfl⟩ | ⟨a₂, ha₂, rfl⟩
  swap
  · exact ha₂.elim
  exact sumMap_le_inl_inl _ _

/-- The pentagon identity for the associativity embeddings. -/
theorem sumAssoc_pentagon (W X Y Z : BoundaryArcSurface.{u}) :
    ((sumAssoc W X Y).sumMap (Embedding.id Z)).comp
        ((sumAssoc W (X.sum Y) Z).comp ((Embedding.id W).sumMap (sumAssoc X Y Z))) =
      (sumAssoc (W.sum X) Y Z).comp (sumAssoc W X (Y.sum Z)) := by
  refine (ext_of_comp_mem (funext ?_) (comp_comp_mem (sumAssoc_comp_mem_arcs _ _ _)
    (sumAssoc_comp_mem_arcs _ _ _))).symm
  rintro (((x | x) | x) | x) <;> rfl

/-- The triangle identity for the associativity and unit embeddings. -/
theorem sumAssoc_triangle (X Y : BoundaryArcSurface.{u}) :
    (sumAssoc X empty Y).comp ((Embedding.id X).sumMap (emptySum Y)) =
      (sumEmpty X).sumMap (Embedding.id Y) := by
  refine (ext_of_comp_mem (funext ?_) (sumMap_comp_mem (sumEmpty_comp_mem_arcs X)
    fun _ ha => ha)).symm
  rintro ((x | x) | x)
  · rfl
  · exact isEmptyElim x
  · rfl

/-- The associativity embedding followed by its inverse is the identity. -/
theorem sumAssoc_comp_sumAssocSymm (M N P : BoundaryArcSurface.{u}) :
    (sumAssoc M N P).comp (sumAssocSymm M N P) = Embedding.id _ :=
  (ext_of_comp_mem (funext fun x => ((Equiv.sumAssoc M N P).symm_apply_apply x).symm)
    fun _ ha => ha).symm

/-- The inverse of the associativity embedding followed by this embedding is the identity. -/
theorem sumAssocSymm_comp_sumAssoc (M N P : BoundaryArcSurface.{u}) :
    (sumAssocSymm M N P).comp (sumAssoc M N P) = Embedding.id _ :=
  (ext_of_comp_mem (funext fun x => ((Equiv.sumAssoc M N P).apply_symm_apply x).symm)
    fun _ ha => ha).symm

/-- The left unit embedding followed by its inverse is the identity. -/
theorem emptySum_comp_emptySumSymm (M : BoundaryArcSurface.{u}) :
    (emptySum M).comp (emptySumSymm M) = Embedding.id _ :=
  (ext_of_comp_mem (funext fun x => ((Equiv.emptySum empty.{u} M).symm_apply_apply x).symm)
    fun _ ha => ha).symm

/-- The inverse of the left unit embedding followed by this embedding is the identity. -/
theorem emptySumSymm_comp_emptySum (M : BoundaryArcSurface.{u}) :
    (emptySumSymm M).comp (emptySum M) = Embedding.id _ := by
  refine (ext_of_comp_mem (funext fun x => ?_) fun _ ha => ha).symm
  rfl

/-- The right unit embedding followed by its inverse is the identity. -/
theorem sumEmpty_comp_sumEmptySymm (M : BoundaryArcSurface.{u}) :
    (sumEmpty M).comp (sumEmptySymm M) = Embedding.id _ :=
  (ext_of_comp_mem (funext fun x => ((Equiv.sumEmpty M empty.{u}).symm_apply_apply x).symm)
    fun _ ha => ha).symm

/-- The inverse of the right unit embedding followed by this embedding is the identity. -/
theorem sumEmptySymm_comp_sumEmpty (M : BoundaryArcSurface.{u}) :
    (sumEmptySymm M).comp (sumEmpty M) = Embedding.id _ := by
  refine (ext_of_comp_mem (funext fun x => ?_) fun _ ha => ha).symm
  rfl

end Embedding

open CategoryTheory

/-- The **monoidal category `MS` of marked surfaces**.  The objects are the marked surfaces
(`Skein.BoundaryArcSurface`) and the morphisms are the embeddings of marked surfaces
(`Skein.BoundaryArcSurface.Embedding`); the identity morphism is the identity map, which needs
no order data, and the composite of `f : (Σ, A) → (Σ', A')` and `g : (Σ', A') → (Σ'', A'')`
is `Skein.BoundaryArcSurface.Embedding.comp`, with the underlying map `g ∘ f` and the
lexicographic order (`Skein.BoundaryArcSurface.category`).  The monoidal product is the
disjoint union of marked surfaces (`Skein.BoundaryArcSurface.sum`) and of embeddings
(`Skein.BoundaryArcSurface.Embedding.sumMap`), and the unit is the empty marked surface
(`Skein.BoundaryArcSurface.empty`).

See more: korinman-stated-skein-survey p.3
Convention: `f ≫ g` is `g ∘ f`; marked surfaces whose carriers lie in one universe form the category; `f` sends `a` into `a'` when `f ∘ a = a' ∘ φ` for an increasing diffeomorphism `φ` onto a closed subinterval; the unit is the empty surface; arcs of different summands are not comparable. -/
noncomputable instance monoidalCategory : MonoidalCategory BoundaryArcSurface.{u} where
  tensorObj := sum
  whiskerLeft M _ _ f := (Embedding.id M).sumMap f
  whiskerRight f M := f.sumMap (Embedding.id M)
  tensorHom f g := f.sumMap g
  tensorUnit := empty
  associator M N P := ⟨Embedding.sumAssoc M N P, Embedding.sumAssocSymm M N P,
    Embedding.sumAssoc_comp_sumAssocSymm M N P, Embedding.sumAssocSymm_comp_sumAssoc M N P⟩
  leftUnitor M := ⟨Embedding.emptySum M, Embedding.emptySumSymm M,
    Embedding.emptySum_comp_emptySumSymm M, Embedding.emptySumSymm_comp_emptySum M⟩
  rightUnitor M := ⟨Embedding.sumEmpty M, Embedding.sumEmptySymm M,
    Embedding.sumEmpty_comp_sumEmptySymm M, Embedding.sumEmptySymm_comp_sumEmpty M⟩
  tensorHom_def := Embedding.sumMap_eq_comp
  id_tensorHom_id := Embedding.sumMap_id_id
  tensorHom_comp_tensorHom := Embedding.sumMap_comp_sumMap
  whiskerLeft_id := Embedding.sumMap_id_id
  id_whiskerRight := Embedding.sumMap_id_id
  associator_naturality := Embedding.sumMap_comp_sumAssoc
  leftUnitor_naturality := Embedding.sumMap_comp_emptySum
  rightUnitor_naturality := Embedding.sumMap_comp_sumEmpty
  pentagon := Embedding.sumAssoc_pentagon
  triangle := Embedding.sumAssoc_triangle

end BoundaryArcSurface

end Skein
