/-
Tests for the gluing of two simplicial complexes.
-/
import Canon.Published2.SimplicialGluing
import Mathlib.Data.Set.Card

/-!
# Tests for the gluing of two simplicial complexes

* Two subcomplexes of a complex whose union is the whole complex.
* Simplicial maps out of the glued complex are pairs of simplicial maps that agree on the common
  subcomplex.
* The number of simplices.
* Two edges glued at a vertex.
-/

namespace Published2.SimplicialGluing.Sanity

open PreAbstractSimplicialComplex

variable {V₁ V₂ V W : Type*} [DecidableEq V] [DecidableEq W] {j₁ : V₁ ↪ V} {j₂ : V₂ ↪ V}
  {K₁ : PreAbstractSimplicialComplex V₁} {K₂ : PreAbstractSimplicialComplex V₂}
  {A K : PreAbstractSimplicialComplex V}

/-- The faces of the glued complex are the images of the faces of the two parts. -/
theorem mem_iff (h : IsGluing j₁ j₂ K₁ K₂ A K) {s : Finset V} :
    s ∈ K.faces ↔ (∃ s₁ ∈ K₁.faces, s₁.image j₁ = s) ∨ ∃ s₂ ∈ K₂.faces, s₂.image j₂ = s := by
  rw [← h.1]
  rfl

/-- The faces of the common subcomplex come from a face of each part. -/
theorem mem_common_iff (h : IsGluing j₁ j₂ K₁ K₂ A K) {s : Finset V} :
    s ∈ A.faces ↔ (∃ s₁ ∈ K₁.faces, s₁.image j₁ = s) ∧ ∃ s₂ ∈ K₂.faces, s₂.image j₂ = s := by
  rw [← h.2]
  rfl

/-- Two subcomplexes of the same complex. -/
theorem isGluing_refl_iff {K₁ K₂ : PreAbstractSimplicialComplex V} :
    IsGluing (.refl V) (.refl V) K₁ K₂ A K ↔
      (∀ s, s ∈ K ↔ s ∈ K₁ ∨ s ∈ K₂) ∧ ∀ s, s ∈ A ↔ s ∈ K₁ ∧ s ∈ K₂ := by
  have h : ∀ L : PreAbstractSimplicialComplex V, L.map (Function.Embedding.refl V) = L := fun L =>
    PreAbstractSimplicialComplex.ext
      ((Set.image_congr fun _ _ => Finset.image_id).trans (Set.image_id _))
  rw [IsGluing, h, h, SetLike.ext_iff, SetLike.ext_iff]
  exact and_congr (forall_congr' fun s => ⟨Iff.symm, Iff.symm⟩)
    (forall_congr' fun s => ⟨Iff.symm, Iff.symm⟩)

/-- Simplicial maps of the two parts that agree on the common subcomplex make up a simplicial map of
the glued complex. -/
theorem exists_map [Nonempty W] (h : IsGluing j₁ j₂ K₁ K₂ A K) {L : PreAbstractSimplicialComplex W}
    {g₁ : V₁ → W} {g₂ : V₂ → W} (h₁ : K₁.map g₁ ≤ L) (h₂ : K₂.map g₂ ≤ L)
    (hg : ∀ v₁ v₂, j₁ v₁ = j₂ v₂ → {j₁ v₁} ∈ A.faces → g₁ v₁ = g₂ v₂) :
    ∃ g : V → W, K.map g ≤ L ∧ (∀ v, {v} ∈ K₁.faces → g (j₁ v) = g₁ v) ∧
      ∀ v, {v} ∈ K₂.faces → g (j₂ v) = g₂ v := by
  classical
  let g : V → W := fun v =>
    if h : ∃ v₁, {v₁} ∈ K₁.faces ∧ j₁ v₁ = v then g₁ h.choose
    else if h : ∃ v₂, j₂ v₂ = v then g₂ h.choose else Classical.arbitrary W
  have hg₁ : ∀ v, {v} ∈ K₁.faces → g (j₁ v) = g₁ v := fun v hv => by
    have hex : ∃ v₁, {v₁} ∈ K₁.faces ∧ j₁ v₁ = j₁ v := ⟨v, hv, rfl⟩
    exact (dif_pos hex).trans (congrArg g₁ (j₁.injective hex.choose_spec.2))
  have hg₂ : ∀ v, {v} ∈ K₂.faces → g (j₂ v) = g₂ v := fun v hv => by
    by_cases hex : ∃ v₁, {v₁} ∈ K₁.faces ∧ j₁ v₁ = j₂ v
    · refine (dif_pos hex).trans (hg _ _ hex.choose_spec.2 ((mem_common_iff h).2
        ⟨⟨_, hex.choose_spec.1, Finset.image_singleton _ _⟩, _, hv, ?_⟩))
      rw [Finset.image_singleton, hex.choose_spec.2]
    · have hex' : ∃ v₂, j₂ v₂ = j₂ v := ⟨v, rfl⟩
      exact (dif_neg hex).trans ((dif_pos hex').trans
        (congrArg g₂ (j₂.injective hex'.choose_spec)))
  refine ⟨g, ?_, hg₁, hg₂⟩
  rintro _ ⟨s, hs, rfl⟩
  rcases (mem_iff h).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · refine h₁ ⟨t, ht, ?_⟩
    refine (Finset.image_congr fun v hv => ?_).trans Finset.image_image.symm
    exact (hg₁ v ((K₁.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v))).symm
  · refine h₂ ⟨t, ht, ?_⟩
    refine (Finset.image_congr fun v hv => ?_).trans Finset.image_image.symm
    exact (hg₂ v ((K₂.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v))).symm

/-- An embedding keeps the dimensions of the simplices. -/
theorem image_setOf_card_eq (j : V₁ ↪ V) (L : PreAbstractSimplicialComplex V₁) (n : ℕ) :
    Finset.image j '' {s ∈ L.faces | s.card = n} = {s ∈ (L.map j).faces | s.card = n} := by
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht.1, rfl⟩, (Finset.card_image_of_injective t j.injective).trans ht.2⟩
  · rintro ⟨⟨t, ht, rfl⟩, hn⟩
    exact ⟨t, ⟨ht, (Finset.card_image_of_injective t j.injective).symm.trans hn⟩, rfl⟩

/-- The numbers of simplices of each dimension. -/
theorem ncard_add_ncard (h : IsGluing j₁ j₂ K₁ K₂ A K) (h₁ : K₁.faces.Finite)
    (h₂ : K₂.faces.Finite) (n : ℕ) :
    {s ∈ K.faces | s.card = n}.ncard + {s ∈ A.faces | s.card = n}.ncard =
      {s ∈ K₁.faces | s.card = n}.ncard + {s ∈ K₂.faces | s.card = n}.ncard := by
  rw [← Set.ncard_image_of_injective _ (Finset.image_injective j₁.injective),
    ← Set.ncard_image_of_injective _ (Finset.image_injective j₂.injective), ← h.1, ← h.2,
    ← Set.ncard_union_add_ncard_inter _ _ ((h₁.subset (Set.sep_subset _ _)).image _)
      ((h₂.subset (Set.sep_subset _ _)).image _), image_setOf_card_eq, image_setOf_card_eq]
  congr 2
  · ext s
    exact or_and_right
  · ext s
    exact and_and_right

/-- Two edges, glued at an end of each: a path with the vertices `0`, `1`, `2`. -/
theorem isGluing_path {A K : PreAbstractSimplicialComplex (Fin 3)} :
    IsGluing Fin.castSuccEmb (Fin.succEmb 2) ⊤ ⊤ A K ↔
      A.faces = {{1}} ∧ K.faces = {{0}, {1}, {2}, {0, 1}, {1, 2}} := by
  have h₁ : ∀ s : Finset (Fin 3), (∃ t : Finset (Fin 2), t.Nonempty ∧ t.image Fin.castSuccEmb = s) ↔
      s = {0} ∨ s = {1} ∨ s = {0, 1} := by decide
  have h₂ : ∀ s : Finset (Fin 3), (∃ t : Finset (Fin 2), t.Nonempty ∧ t.image (Fin.succEmb 2) = s) ↔
      s = {1} ∨ s = {2} ∨ s = {1, 2} := by decide
  rw [IsGluing, and_comm, PreAbstractSimplicialComplex.ext_iff,
    PreAbstractSimplicialComplex.ext_iff, eq_comm, @eq_comm _ _ K.faces]
  refine and_congr (Eq.congr_right (Set.ext fun s => ?_)) (Eq.congr_right (Set.ext fun s => ?_))
  · exact (and_congr (h₁ s) (h₂ s)).trans (by revert s; decide)
  · exact (or_congr (h₁ s) (h₂ s)).trans (by revert s; decide)

end Published2.SimplicialGluing.Sanity
