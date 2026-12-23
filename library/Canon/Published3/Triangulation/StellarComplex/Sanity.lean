import Canon.Published3.Triangulation.StellarComplex

/-!
# Tests of the stellar subdivision of a complex

The simplices that do not contain `s` stay, those that contain it go, and the link of the new vertex
is the boundary of the star of `s`. The dimension does not grow. A triangle is cut into three at its
interior and into two at an edge.
-/

namespace Published3.StellarComplexSanity

open Finset

section General

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {s : Finset (Fin n)} (hs : s ∈ K.faces)
  (h : 1 < s.card)

/-- The old simplices of the subdivision are the simplices of `K` that do not contain `s`. -/
theorem image_mem_iff (u : Finset (Fin n)) :
    u.image Fin.castSucc ∈ (stellarComplex K s hs h).faces ↔ u ∈ K.faces ∧ ¬ s ⊆ u := by
  refine (AbstractSimplicialComplex.mem_stellarSubdivision_iff _).trans ⟨?_, fun hu =>
    .inl ⟨u, hu.1, hu.2, rfl⟩⟩
  rintro (⟨v, hv, hsv, huv⟩ | ⟨v, -, -, huv⟩)
  · rw [image_injective (Fin.castSucc_injective n) huv]
    exact ⟨hv, hsv⟩
  · have hl : Fin.last n ∈ u.image Fin.castSucc := huv ▸ mem_insert_self _ _
    simp [Fin.castSucc_ne_last] at hl

/-- The link of the new vertex is the boundary of the star of `s`: it consists of the sets that do
not contain `s` and span a simplex of `K` together with `s`. -/
theorem insert_mem_iff (u : Finset (Fin n)) :
    insert (Fin.last n) (u.image Fin.castSucc) ∈ (stellarComplex K s hs h).faces ↔
      u ∪ s ∈ K.faces ∧ ¬ s ⊆ u := by
  have hl (v : Finset (Fin n)) : Fin.last n ∉ v.image Fin.castSucc := by
    simp [Fin.castSucc_ne_last]
  refine (AbstractSimplicialComplex.mem_stellarSubdivision_iff _).trans ⟨?_, fun hu =>
    .inr ⟨u, hu.1, hu.2, rfl⟩⟩
  rintro (⟨v, -, -, huv⟩ | ⟨v, hv, hsv, huv⟩)
  · exact absurd (huv ▸ mem_insert_self _ _) (hl v)
  · have huv' := congrArg (fun t => t.erase (Fin.last n)) huv
    simp only [erase_insert (hl _)] at huv'
    rw [image_injective (Fin.castSucc_injective n) huv']
    exact ⟨hv, hsv⟩

/-- Every simplex of the subdivision has at most as many vertices as some simplex of `K`, so the
dimension does not grow. -/
theorem exists_card_le {t : Finset (Fin (n + 1))} (ht : t ∈ (stellarComplex K s hs h).faces) :
    ∃ u ∈ K.faces, t.card ≤ u.card := by
  rcases (AbstractSimplicialComplex.mem_stellarSubdivision_iff _).1 ht with
    ⟨u, hu, -, rfl⟩ | ⟨u, hu, hsu, rfl⟩
  · exact ⟨u, hu, card_image_le⟩
  · refine ⟨u ∪ s, hu, (card_insert_le _ _).trans ?_⟩
    refine (Nat.succ_le_succ card_image_le).trans (card_lt_card ?_)
    exact subset_union_left.ssubset_of_ne fun h => hsu (left_eq_union.1 h)

end General

/-- The subdivision of a triangle at its interior contains the triangle on two old vertices and the
new one, and no longer the old triangle. -/
theorem triangle (h0 : univ ∈ (⊤ : AbstractSimplicialComplex (Fin 3)).faces)
    (h1 : 1 < (univ : Finset (Fin 3)).card) :
    {0, 1, 3} ∈ (stellarComplex ⊤ univ h0 h1).faces ∧
      {0, 1, 2} ∉ (stellarComplex ⊤ univ h0 h1).faces := by
  constructor
  · refine (AbstractSimplicialComplex.mem_stellarSubdivision_iff _).2
      (.inr ⟨{0, 1}, ?_, by decide, by decide⟩)
    rwa [union_eq_right.2 (subset_univ _)]
  · intro h
    rcases (AbstractSimplicialComplex.mem_stellarSubdivision_iff _).1 h with
      ⟨u, -, hu, h⟩ | ⟨u, -, hu, h⟩ <;> revert u <;> decide

/-- The subdivision of a triangle at the edge `{0, 1}` consists of two triangles, which share the
edge from the new vertex to the vertex `2`. -/
theorem edge (h0 : {0, 1} ∈ (⊤ : AbstractSimplicialComplex (Fin 3)).faces)
    (h1 : 1 < ({0, 1} : Finset (Fin 3)).card) :
    {0, 2, 3} ∈ (stellarComplex ⊤ {0, 1} h0 h1).faces ∧
      {1, 2, 3} ∈ (stellarComplex ⊤ {0, 1} h0 h1).faces ∧
        {0, 1} ∉ (stellarComplex ⊤ {0, 1} h0 h1).faces := by
  refine ⟨(AbstractSimplicialComplex.mem_stellarSubdivision_iff _).2
    (.inr ⟨{0, 2}, ⟨0, by decide⟩, by decide, by decide⟩),
    (AbstractSimplicialComplex.mem_stellarSubdivision_iff _).2
      (.inr ⟨{1, 2}, ⟨0, by decide⟩, by decide, by decide⟩), fun h => ?_⟩
  rcases (AbstractSimplicialComplex.mem_stellarSubdivision_iff _).1 h with
    ⟨u, -, hu, h⟩ | ⟨u, -, hu, h⟩ <;> revert u <;> decide

end Published3.StellarComplexSanity
