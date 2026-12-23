/-
Disjoint unions of marked surfaces with boundary arcs and of their embeddings.
-/
import Canon.Lemmas.Skein.BoundaryArcComp
import Canon.Lemmas.Skein.BoundaryArcSum

/-!
# Disjoint unions of marked surfaces with boundary arcs

The disjoint union of two marked surfaces with boundary arcs (`Skein.BoundaryArcSurface`) is a
marked surface, whose boundary arcs are those of the two surfaces.  The disjoint union of two
embeddings of marked surfaces (`Skein.BoundaryArcSurface.Embedding`) is an embedding of the
disjoint unions, with the orders of the two embeddings.

## Main definitions

* `Skein.BoundaryArcSurface.sum`: the disjoint union of two marked surfaces.
* `Skein.BoundaryArcSurface.Embedding.sumMap`: the disjoint union of two embeddings.

## Main statements

* `Skein.BoundaryArcSurface.Embedding.sumMap_le_inl_inl`,
  `Skein.BoundaryArcSurface.Embedding.sumMap_le_inr_inr`: the order of a disjoint union of
  embeddings on the arcs of each summand is the order of the embedding of this summand.
* `Skein.BoundaryArcSurface.Embedding.not_sumMap_le_inl_inr`,
  `Skein.BoundaryArcSurface.Embedding.not_sumMap_le_inr_inl`: a disjoint union of embeddings
  does not relate arcs of different summands.
* `Skein.BoundaryArcSurface.Embedding.sumMap_comp_sumMap`: the disjoint union of embeddings is
  compatible with composites.
-/

universe u

open scoped Manifold ContDiff

namespace Skein

namespace BoundaryArcSurface

/-- The **disjoint union** of two marked surfaces: the disjoint union of the two surfaces, with
the orientation that restricts to the given orientation of each of them; its boundary arcs are
the boundary arcs of the two surfaces, each followed by the inclusion of its surface.

See more: standard textbooks
Convention: the two surfaces have their carriers in one universe; a boundary arc of the disjoint union is a boundary arc of one of the two surfaces followed by the inclusion of this surface, so the disjoint union of surfaces with `m` and `n` boundary arcs has `m + n` boundary arcs. -/
noncomputable def sum (M N : BoundaryArcSurface.{u}) : BoundaryArcSurface.{u} where
  carrier := M ⊕ N
  orientation := M.orientation.sum N.orientation
  arcs := (fun a => Sum.inl ∘ a) '' M.arcs ∪ (fun a => Sum.inr ∘ a) '' N.arcs
  finite_arcs := (M.finite_arcs.image _).union (N.finite_arcs.image _)
  isBoundaryArc := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact (M.isBoundaryArc a ha).inl _
    · exact (N.isBoundaryArc a ha).inr _
  disjoint := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) hne
    · simp only [Set.image_comp]
      exact (Set.disjoint_image_iff Sum.inl_injective).2
        (M.disjoint a ha b hb fun e => hne (by rw [e]))
    · simp only [Set.image_comp]
      exact Set.disjoint_left.2 (by rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩; exact Sum.inr_ne_inl h)
    · simp only [Set.image_comp]
      exact Set.disjoint_left.2 (by rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩; exact Sum.inl_ne_inr h)
    · simp only [Set.image_comp]
      exact (Set.disjoint_image_iff Sum.inr_injective).2
        (N.disjoint a ha b hb fun e => hne (by rw [e]))

namespace Embedding

variable {M N P M' N' P' : BoundaryArcSurface.{u}}

/-- The **disjoint union** of two embeddings of marked surfaces `f : M → N` and `g : M' → N'`,
an embedding of the disjoint union of `M` and `M'` into the disjoint union of `N` and `N'`
(`Skein.BoundaryArcSurface.sum`): the disjoint union of the two maps, with the orders of the
two embeddings.  Two arcs of `M` are related as they are for `f`, two arcs of `M'` as they are
for `g`, and an arc of `M` and an arc of `M'`, which are sent into different boundary arcs, are
not related.

See more: standard textbooks
Convention: the order data of the disjoint union are those of the two embeddings: the arcs sent into a boundary arc of `N` are ordered as by `f`, those sent into a boundary arc of `N'` as by `g`, and no arc of `M` is compared with an arc of `M'`. -/
noncomputable def sumMap (f : Embedding M N) (g : Embedding M' N') :
    Embedding (M.sum M') (N.sum N') where
  toFun := Sum.map f.toFun g.toFun
  contMDiff := ContMDiff.sumMap f.contMDiff g.contMDiff
  isEmbedding := ((f.contMDiff.continuous.sumMap g.contMDiff.continuous).isClosedEmbedding
    (Sum.map_injective.2 ⟨f.isEmbedding.injective, g.isEmbedding.injective⟩)).isEmbedding
  isProperMap := (f.contMDiff.continuous.sumMap g.contMDiff.continuous).isProperMap
  preserves := Manifold.Orientation.Preserves.sumMap f.preserves g.preserves
  exists_sendsInto := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · obtain ⟨b, hb, h⟩ := f.exists_sendsInto a ha
      exact ⟨Sum.inl ∘ b, Or.inl ⟨b, hb, rfl⟩, sendsInto_sumMap_inl_iff.2 h⟩
    · obtain ⟨b, hb, h⟩ := g.exists_sendsInto a ha
      exact ⟨Sum.inr ∘ b, Or.inr ⟨b, hb, rfl⟩, sendsInto_sumMap_inr_iff.2 h⟩
  le c₁ c₂ := (∃ a₁ a₂, f.le a₁ a₂ ∧ c₁ = Sum.inl ∘ a₁ ∧ c₂ = Sum.inl ∘ a₂) ∨
    ∃ a₁ a₂, g.le a₁ a₂ ∧ c₁ = Sum.inr ∘ a₁ ∧ c₂ = Sum.inr ∘ a₂
  exists_of_le := by
    rintro _ _ (⟨a₁, a₂, h, rfl, rfl⟩ | ⟨a₁, a₂, h, rfl, rfl⟩)
    · obtain ⟨h₁, h₂, b, hb, hb₁, hb₂⟩ := f.exists_of_le a₁ a₂ h
      exact ⟨Or.inl ⟨a₁, h₁, rfl⟩, Or.inl ⟨a₂, h₂, rfl⟩, Sum.inl ∘ b, Or.inl ⟨b, hb, rfl⟩,
        sendsInto_sumMap_inl_iff.2 hb₁, sendsInto_sumMap_inl_iff.2 hb₂⟩
    · obtain ⟨h₁, h₂, b, hb, hb₁, hb₂⟩ := g.exists_of_le a₁ a₂ h
      exact ⟨Or.inr ⟨a₁, h₁, rfl⟩, Or.inr ⟨a₂, h₂, rfl⟩, Sum.inr ∘ b, Or.inr ⟨b, hb, rfl⟩,
        sendsInto_sumMap_inr_iff.2 hb₁, sendsInto_sumMap_inr_iff.2 hb₂⟩
  le_refl := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨a, a, f.le_refl a ha, rfl, rfl⟩
    · exact Or.inr ⟨a, a, g.le_refl a ha, rfl, rfl⟩
  le_trans := by
    rintro _ _ _ (⟨a₁, a₂, h, rfl, rfl⟩ | ⟨a₁, a₂, h, rfl, rfl⟩)
      (⟨a₂', a₃, h', e, rfl⟩ | ⟨a₂', a₃, h', e, rfl⟩)
    · obtain rfl := inl_comp_inj.1 e
      exact Or.inl ⟨a₁, a₃, f.le_trans _ _ _ h h', rfl, rfl⟩
    · exact absurd e inl_comp_ne_inr_comp
    · exact absurd e.symm inl_comp_ne_inr_comp
    · obtain rfl := inr_comp_inj.1 e
      exact Or.inr ⟨a₁, a₃, g.le_trans _ _ _ h h', rfl, rfl⟩
  le_antisymm := by
    rintro _ _ (⟨a₁, a₂, h, rfl, rfl⟩ | ⟨a₁, a₂, h, rfl, rfl⟩)
      (⟨a₂', a₁', h', e, e'⟩ | ⟨a₂', a₁', h', e, e'⟩)
    · obtain rfl := inl_comp_inj.1 e
      obtain rfl := inl_comp_inj.1 e'
      rw [f.le_antisymm _ _ h h']
    · exact absurd e inl_comp_ne_inr_comp
    · exact absurd e.symm inl_comp_ne_inr_comp
    · obtain rfl := inr_comp_inj.1 e
      obtain rfl := inr_comp_inj.1 e'
      rw [g.le_antisymm _ _ h h']
  le_total := by
    rintro _ (⟨a₁, ha₁, rfl⟩ | ⟨a₁, ha₁, rfl⟩) _ (⟨a₂, ha₂, rfl⟩ | ⟨a₂, ha₂, rfl⟩) _
      (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) h₁ h₂
    · rcases f.le_total a₁ ha₁ a₂ ha₂ b hb (sendsInto_sumMap_inl_iff.1 h₁)
        (sendsInto_sumMap_inl_iff.1 h₂) with h | h
      · exact Or.inl (Or.inl ⟨a₁, a₂, h, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨a₂, a₁, h, rfl, rfl⟩)
    · exact absurd h₁ not_sendsInto_sumMap_inl_inr
    · exact absurd h₂ not_sendsInto_sumMap_inr_inl
    · exact absurd h₁ not_sendsInto_sumMap_inl_inr
    · exact absurd h₁ not_sendsInto_sumMap_inr_inl
    · exact absurd h₂ not_sendsInto_sumMap_inl_inr
    · exact absurd h₁ not_sendsInto_sumMap_inr_inl
    · rcases g.le_total a₁ ha₁ a₂ ha₂ b hb (sendsInto_sumMap_inr_iff.1 h₁)
        (sendsInto_sumMap_inr_iff.1 h₂) with h | h
      · exact Or.inl (Or.inr ⟨a₁, a₂, h, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨a₂, a₁, h, rfl, rfl⟩)

/-- The order of a disjoint union of embeddings on two arcs of the left summand is the order of
the left embedding. -/
theorem sumMap_le_inl_inl (f : Embedding M N) (g : Embedding M' N')
    {a₁ a₂ : unitInterval → M} :
    (f.sumMap g).le (Sum.inl ∘ a₁ : unitInterval → M ⊕ M')
      (Sum.inl ∘ a₂ : unitInterval → M ⊕ M') ↔ f.le a₁ a₂ := by
  constructor
  · rintro (⟨b₁, b₂, h, e₁, e₂⟩ | ⟨b₁, b₂, h, e₁, e₂⟩)
    · rw [inl_comp_inj.1 e₁, inl_comp_inj.1 e₂]
      exact h
    · exact absurd e₁ inl_comp_ne_inr_comp
  · exact fun h => Or.inl ⟨a₁, a₂, h, rfl, rfl⟩

/-- The order of a disjoint union of embeddings on two arcs of the right summand is the order
of the right embedding. -/
theorem sumMap_le_inr_inr (f : Embedding M N) (g : Embedding M' N')
    {a₁ a₂ : unitInterval → M'} :
    (f.sumMap g).le (Sum.inr ∘ a₁ : unitInterval → M ⊕ M')
      (Sum.inr ∘ a₂ : unitInterval → M ⊕ M') ↔ g.le a₁ a₂ := by
  constructor
  · rintro (⟨b₁, b₂, h, e₁, e₂⟩ | ⟨b₁, b₂, h, e₁, e₂⟩)
    · exact absurd e₁.symm inl_comp_ne_inr_comp
    · rw [inr_comp_inj.1 e₁, inr_comp_inj.1 e₂]
      exact h
  · exact fun h => Or.inr ⟨a₁, a₂, h, rfl, rfl⟩

/-- A disjoint union of embeddings does not relate an arc of the left summand to an arc of the
right summand. -/
theorem not_sumMap_le_inl_inr (f : Embedding M N) (g : Embedding M' N')
    {a₁ : unitInterval → M} {a₂ : unitInterval → M'} :
    ¬ (f.sumMap g).le (Sum.inl ∘ a₁ : unitInterval → M ⊕ M')
      (Sum.inr ∘ a₂ : unitInterval → M ⊕ M') := by
  rintro (⟨b₁, b₂, h, e₁, e₂⟩ | ⟨b₁, b₂, h, e₁, e₂⟩)
  · exact absurd e₂.symm inl_comp_ne_inr_comp
  · exact absurd e₁ inl_comp_ne_inr_comp

/-- A disjoint union of embeddings does not relate an arc of the right summand to an arc of the
left summand. -/
theorem not_sumMap_le_inr_inl (f : Embedding M N) (g : Embedding M' N')
    {a₁ : unitInterval → M'} {a₂ : unitInterval → M} :
    ¬ (f.sumMap g).le (Sum.inr ∘ a₁ : unitInterval → M ⊕ M')
      (Sum.inl ∘ a₂ : unitInterval → M ⊕ M') := by
  rintro (⟨b₁, b₂, h, e₁, e₂⟩ | ⟨b₁, b₂, h, e₁, e₂⟩)
  · exact absurd e₁.symm inl_comp_ne_inr_comp
  · exact absurd e₂ inl_comp_ne_inr_comp

/-- If two embeddings carry every boundary arc onto a boundary arc, so does their disjoint
union. -/
theorem sumMap_comp_mem {f : Embedding M N} {g : Embedding M' N'}
    (hf : ∀ a ∈ M.arcs, f.toFun ∘ a ∈ N.arcs) (hg : ∀ a ∈ M'.arcs, g.toFun ∘ a ∈ N'.arcs) :
    ∀ c ∈ (M.sum M').arcs, (f.sumMap g).toFun ∘ c ∈ (N.sum N').arcs := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact Or.inl ⟨_, hf a ha, rfl⟩
  · exact Or.inr ⟨_, hg a ha, rfl⟩

/-- The disjoint union of embeddings is compatible with composites. -/
theorem sumMap_comp_sumMap (f₁ : Embedding M N) (f₂ : Embedding M' N') (g₁ : Embedding N P)
    (g₂ : Embedding N' P') :
    (f₁.sumMap f₂).comp (g₁.sumMap g₂) = (f₁.comp g₁).sumMap (f₂.comp g₂) := by
  refine ext_of_le_iff (Sum.map_comp_map _ _ _ _) ?_
  rintro _ (⟨a₁, ha₁, rfl⟩ | ⟨a₁, ha₁, rfl⟩) _ (⟨a₂, ha₂, rfl⟩ | ⟨a₂, ha₂, rfl⟩)
  · obtain ⟨b₁, hb₁, h₁⟩ := f₁.exists_sendsInto a₁ ha₁
    obtain ⟨b₂, hb₂, h₂⟩ := f₁.exists_sendsInto a₂ ha₂
    rw [(f₁.sumMap f₂).comp_le_iff (g₁.sumMap g₂) (Or.inl ⟨a₁, ha₁, rfl⟩)
      (Or.inl ⟨a₂, ha₂, rfl⟩) (Or.inl ⟨b₁, hb₁, rfl⟩) (Or.inl ⟨b₂, hb₂, rfl⟩)
      (sendsInto_sumMap_inl_iff.2 h₁) (sendsInto_sumMap_inl_iff.2 h₂)]
    have e : (Sum.inl ∘ b₁ : unitInterval → N ⊕ N') = Sum.inl ∘ b₂ ↔ b₁ = b₂ := inl_comp_inj
    simp only [sumMap_le_inl_inl, f₁.comp_le_iff g₁ ha₁ ha₂ hb₁ hb₂ h₁ h₂]
    exact or_congr (and_congr_right fun _ => not_congr e) (and_congr_left fun _ => e)
  · obtain ⟨b₁, hb₁, h₁⟩ := f₁.exists_sendsInto a₁ ha₁
    obtain ⟨b₂, hb₂, h₂⟩ := f₂.exists_sendsInto a₂ ha₂
    rw [(f₁.sumMap f₂).comp_le_iff (g₁.sumMap g₂) (Or.inl ⟨a₁, ha₁, rfl⟩)
      (Or.inr ⟨a₂, ha₂, rfl⟩) (Or.inl ⟨b₁, hb₁, rfl⟩) (Or.inr ⟨b₂, hb₂, rfl⟩)
      (sendsInto_sumMap_inl_iff.2 h₁) (sendsInto_sumMap_inr_iff.2 h₂)]
    simp only [not_sumMap_le_inl_inr, false_and, and_false, or_self]
  · obtain ⟨b₁, hb₁, h₁⟩ := f₂.exists_sendsInto a₁ ha₁
    obtain ⟨b₂, hb₂, h₂⟩ := f₁.exists_sendsInto a₂ ha₂
    rw [(f₁.sumMap f₂).comp_le_iff (g₁.sumMap g₂) (Or.inr ⟨a₁, ha₁, rfl⟩)
      (Or.inl ⟨a₂, ha₂, rfl⟩) (Or.inr ⟨b₁, hb₁, rfl⟩) (Or.inl ⟨b₂, hb₂, rfl⟩)
      (sendsInto_sumMap_inr_iff.2 h₁) (sendsInto_sumMap_inl_iff.2 h₂)]
    simp only [not_sumMap_le_inr_inl, false_and, and_false, or_self]
  · obtain ⟨b₁, hb₁, h₁⟩ := f₂.exists_sendsInto a₁ ha₁
    obtain ⟨b₂, hb₂, h₂⟩ := f₂.exists_sendsInto a₂ ha₂
    rw [(f₁.sumMap f₂).comp_le_iff (g₁.sumMap g₂) (Or.inr ⟨a₁, ha₁, rfl⟩)
      (Or.inr ⟨a₂, ha₂, rfl⟩) (Or.inr ⟨b₁, hb₁, rfl⟩) (Or.inr ⟨b₂, hb₂, rfl⟩)
      (sendsInto_sumMap_inr_iff.2 h₁) (sendsInto_sumMap_inr_iff.2 h₂)]
    have e : (Sum.inr ∘ b₁ : unitInterval → N ⊕ N') = Sum.inr ∘ b₂ ↔ b₁ = b₂ := inr_comp_inj
    simp only [sumMap_le_inr_inr, f₂.comp_le_iff g₂ ha₁ ha₂ hb₁ hb₂ h₁ h₂]
    exact or_congr (and_congr_right fun _ => not_congr e) (and_congr_left fun _ => e)

end Embedding

end BoundaryArcSurface

end Skein
