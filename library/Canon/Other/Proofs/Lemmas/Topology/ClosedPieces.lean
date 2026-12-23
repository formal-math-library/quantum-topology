import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Open embeddings given on two closed pieces

An injective map of a space covered by two closed sets into another one, taking each set exactly
to one of two closed sets, is an open embedding when it is one on each of the sets.
-/

open Set Topology Filter

namespace Canon

/-- An injective map that is an open embedding on each of two closed pieces, to the corresponding
piece, is an open embedding. -/
theorem isOpenEmbedding_of_closed_pieces {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {g : Z → Y} {Y₁ Y₂ : Set Y} (hg : Function.Injective g) (h₁ : IsClosed Y₁) (h₂ : IsClosed Y₂)
    (hY : Y₁ ∪ Y₂ = univ) (hc₁ : IsClosed (g ⁻¹' Y₁)) (hc₂ : IsClosed (g ⁻¹' Y₂))
    (he₁ : IsOpenEmbedding (Y₁.restrictPreimage g))
    (he₂ : IsOpenEmbedding (Y₂.restrictPreimage g)) : IsOpenEmbedding g := by
  have hcont : ∀ {W : Set Y}, IsOpenEmbedding (W.restrictPreimage g) → ContinuousOn g (g ⁻¹' W) :=
    fun h => continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h.continuous)
  have hcover : g ⁻¹' Y₁ ∪ g ⁻¹' Y₂ = univ := by rw [← preimage_union, hY, preimage_univ]
  have hopen : IsOpenMap g := by
    intro U hU
    have key : ∀ {W : Set Y}, IsOpenEmbedding (W.restrictPreimage g) →
        ∀ z ∈ U, ∃ O : Set Y, IsOpen O ∧ g z ∈ O ∪ Wᶜ ∧ O ∩ W ⊆ g '' U ∧ (g z ∈ W → g z ∈ O) := by
      intro W hW z hz
      obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1
        (hW.isOpenMap _ (hU.preimage continuous_subtype_val))
      have hz' : g z ∈ W → g z ∈ O := fun h => by
        have : (⟨g z, h⟩ : W) ∈ Subtype.val ⁻¹' O :=
          hOW ▸ ⟨⟨z, h⟩, hz, rfl⟩
        exact this
      refine ⟨O, hO, (em (g z ∈ W)).imp hz' id, fun y ⟨hy, hyW⟩ => ?_, hz'⟩
      have : (⟨y, hyW⟩ : W) ∈ W.restrictPreimage g '' (Subtype.val ⁻¹' U) := hOW ▸ hy
      obtain ⟨x, hx, e⟩ := this
      exact ⟨x, hx, congrArg Subtype.val e⟩
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨O₁, hO₁, hm₁, hs₁, -⟩ := key he₁ z hz
    obtain ⟨O₂, hO₂, hm₂, hs₂, -⟩ := key he₂ z hz
    refine ⟨(O₁ ∪ Y₁ᶜ) ∩ (O₂ ∪ Y₂ᶜ), fun y ⟨ha, hb⟩ => ?_,
      (hO₁.union h₁.isOpen_compl).inter (hO₂.union h₂.isOpen_compl), hm₁, hm₂⟩
    rcases (hY ▸ mem_univ y : y ∈ Y₁ ∪ Y₂) with h | h
    · exact hs₁ ⟨ha.resolve_right (not_not.2 h), h⟩
    · exact hs₂ ⟨hb.resolve_right (not_not.2 h), h⟩
  refine .of_continuous_injective_isOpenMap ?_ hg hopen
  rw [← continuousOn_univ, ← hcover]
  exact (hcont he₁).union_of_isClosed (hcont he₂) hc₁ hc₂

/-- A map is an open embedding to the range of `ι` when it is one in the coordinates of `ι`. -/
theorem isOpenEmbedding_restrictPreimage_range {Z Y A B : Type*} [TopologicalSpace Z]
    [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace B] {g : Z → Y} {e : A → Z}
    {ι : B → Y} {m : A → B} (he : IsEmbedding e) (hι : IsEmbedding ι) (hm : IsOpenEmbedding m)
    (hr : range e = g ⁻¹' range ι) (comm : ∀ a, g (e a) = ι (m a)) :
    IsOpenEmbedding ((range ι).restrictPreimage g) := by
  let φ : A ≃ₜ g ⁻¹' range ι := he.toHomeomorph.trans (Homeomorph.setCongr hr)
  have h : (range ι).restrictPreimage g = (hι.toHomeomorph ∘ m) ∘ φ.symm := funext fun z => by
    obtain ⟨a, rfl⟩ := φ.surjective z
    rw [Function.comp_apply, φ.symm_apply_apply]
    exact Subtype.ext (comm a)
  rw [h]
  exact (hι.toHomeomorph.isOpenEmbedding.comp hm).comp φ.symm.isOpenEmbedding

end Canon
