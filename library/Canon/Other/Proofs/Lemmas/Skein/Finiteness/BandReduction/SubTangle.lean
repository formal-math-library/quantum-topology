import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.WindowTangle

/-!
# Splitting tangles

A tangle without circles whose matching pairs the points of two complementary sets of ends among
themselves is the disjoint union of a tangle on each of the two sets.

## Main results

* `Canon.Skein.IsPlanarTangle.split`
-/

noncomputable section

open Set Function Sum

namespace Canon.Skein

variable {m n m₁ n₁ m₂ n₂ : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {a b : ℝ} {T : Set (ℝ × ℝ)}
  {D : PlanarMatching m n}

/-- A tangle without circles splits along a splitting of its ends that its matching respects. -/
theorem IsPlanarTangle.split (h : IsPlanarTangle x y a b T D 0)
    (em : Fin m₁ ⊕ Fin m₂ ≃ Fin m) (en : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {D₁ : PlanarMatching m₁ n₁} {D₂ : PlanarMatching m₂ n₂}
    (h₁ : ∀ z, D.partner (z.map (em ∘ inl) (en ∘ inl)) =
      (D₁.partner z).map (em ∘ inl) (en ∘ inl))
    (h₂ : ∀ z, D.partner (z.map (em ∘ inr) (en ∘ inr)) =
      (D₂.partner z).map (em ∘ inr) (en ∘ inr)) :
    ∃ T₁ T₂, T = T₁ ∪ T₂ ∧ Disjoint T₁ T₂ ∧
      IsPlanarTangle (x ∘ em ∘ inl) (y ∘ en ∘ inl) a b T₁ D₁ 0 ∧
      IsPlanarTangle (x ∘ em ∘ inr) (y ∘ en ∘ inr) a b T₂ D₂ 0 := by
  obtain ⟨K, O, hT, hK, -, hKK, -, -⟩ := h.exists_pieces
  have sub : ∀ {p q : ℕ} (fm : Fin p → Fin m) (fn : Fin q → Fin n) (E : PlanarMatching p q),
      Injective fm → Injective fn →
      (∀ z, D.partner (z.map fm fn) = (E.partner z).map fm fn) →
      IsPlanarTangle (x ∘ fm) (y ∘ fn) a b (⋃ z : Fin p ⊕ Fin q, K (z.map fm fn)) E 0 := by
    intro p q fm fn E hfm hfn hE
    have hend : ∀ z : Fin p ⊕ Fin q, stripEnd (x ∘ fm) (y ∘ fn) a b z =
        stripEnd x y a b (z.map fm fn) := by
      rintro (i | i) <;> rfl
    refine ⟨⟨fun z => K (z.map fm fn), fun i => i.elim0, by simp, fun z => ?_, fun i => i.elim0,
      fun z w h h' => hKK _ _ (fun e => h ?_) (fun e => h' ?_), fun _ i => i.elim0,
      fun i => i.elim0⟩⟩
    · obtain ⟨hc, hcon, he, hp, hside⟩ := hK (z.map fm fn)
      rw [hE] at hp
      refine ⟨hc, hcon, hend z ▸ he, hp, fun q hq => ?_⟩
      rw [hend, hend, ← hE]
      exact hside q hq
    · exact Sum.map_injective.2 ⟨hfm, hfn⟩ e
    · exact Sum.map_injective.2 ⟨hfm, hfn⟩ (e.trans (hE z))
  refine ⟨_, _, ?_, ?_, sub _ _ D₁ (em.injective.comp inl_injective)
    (en.injective.comp inl_injective) h₁, sub _ _ D₂ (em.injective.comp inr_injective)
    (en.injective.comp inr_injective) h₂⟩
  · refine subset_antisymm (fun p hp => ?_) ?_
    · rw [hT] at hp
      obtain ⟨z, hz⟩ := mem_iUnion.1 (hp.resolve_right (by simp))
      rcases z with i | i
      · obtain ⟨w, rfl⟩ := em.surjective i
        rcases w with w | w
        exacts [.inl (mem_iUnion.2 ⟨inl w, hz⟩), .inr (mem_iUnion.2 ⟨inl w, hz⟩)]
      · obtain ⟨w, rfl⟩ := en.surjective i
        rcases w with w | w
        exacts [.inl (mem_iUnion.2 ⟨inr w, hz⟩), .inr (mem_iUnion.2 ⟨inr w, hz⟩)]
    · rw [hT]
      exact union_subset (iUnion_subset fun z => (subset_iUnion K _).trans subset_union_left)
        (iUnion_subset fun z => (subset_iUnion K _).trans subset_union_left)
  · simp only [disjoint_iUnion_left, disjoint_iUnion_right]
    intro z w
    have hne : ∀ (u : Fin m₁ ⊕ Fin n₁) (v : Fin m₂ ⊕ Fin n₂),
        v.map (em ∘ inr) (en ∘ inr) ≠ u.map (em ∘ inl) (en ∘ inl) := by
      rintro (u | u) (v | v) e <;> simp at e
    exact hKK _ _ (hne _ _) (fun e => hne _ _ (e.trans (h₁ _)))

end Canon.Skein

end
