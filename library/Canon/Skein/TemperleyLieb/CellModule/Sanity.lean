import Canon.Skein.TemperleyLieb.CellModule

noncomputable section

open Finset

namespace TemperleyLieb.Sanity

/-- The `(2, 1)`-link state `0 – 1`. -/
def z2 : LinkState 2 1 := fullyPaired 2 1 (by norm_num)

/-- A `(4, 1)`-link state from its pairing. -/
def ls4 (f : Fin 4 → Fin 4) (h₁ : ∀ i, f (f i) = i)
    (h₂ : ∀ i j, i < j → j < f i → i < f j ∧ f j < f i) (h₃ : ∀ i j, i < j → j < f i → f j ≠ j)
    (h₄ : #(univ.filter fun i => i < f i) = 1) : LinkState 4 1 := ⟨⟨f, h₁, h₂, h₃⟩, h₄⟩

/-- The `(4, 1)`-link state `0 – 1` (defects `2`, `3`). -/
def s01 : LinkState 4 1 := ls4 ![1, 0, 2, 3] (by decide) (by decide) (by decide) (by decide)

/-- `z ⟐ z` for `z = 0 – 1` is the diagram of `u_1`. -/
theorem cupCap_z2 (c : CupCap z2 z2) : c.diagram = NDiagram.ofGenerator 2 (some 0) := by
  refine NDiagram.ext (funext fun w => ?_)
  rcases w with a | a
  · rw [c.pair_inl a (by revert a; decide)]; revert a; decide
  · rw [c.pair_inr a (by revert a; decide)]; revert a; decide

/-- `z ⟐ z` exists. -/
theorem cupCap_z2_nonempty : Nonempty (CupCap z2 z2) :=
  ⟨⟨NDiagram.ofGenerator 2 (some 0), by decide, by decide,
    fun i h => absurd h ((by decide : ∀ i : Fin 2, z2.1.pair i ≠ i) i)⟩⟩

/-- `x ⟐ x` for `x = 0 – 1` on four points (defects `2`, `3`) is the diagram of `u_1`: the
through-line law forces the defects straight across (the two-cap diagram obeys the other laws). -/
theorem cupCap_s01 (c : CupCap s01 s01) : c.diagram = NDiagram.ofGenerator 4 (some 0) := by
  have key : ∀ a b : Fin 4 ⊕ Fin 4, a.isLeft = false → b.isLeft = false →
      a ≠ .inr 0 → a ≠ .inr 1 → b ≠ .inr 0 → b ≠ .inr 1 → a ≠ b →
      (3 < NDiagram.position 4 a → NDiagram.position 4 b < NDiagram.position 4 a) →
      a = .inr 2 ∧ b = .inr 3 := by decide
  have hl := c.pair_inl
  have hr := c.pair_inr
  have pp := c.diagram.pair_pair
  have h0 : c.diagram.pair (.inr 0) = .inr 1 := hr 0 (by decide)
  have h1 : c.diagram.pair (.inr 1) = .inr 0 := hr 1 (by decide)
  have ne : ∀ w, c.diagram.pair w = .inl 2 ∨ c.diagram.pair w = .inl 3 →
      w ≠ .inr 0 ∧ w ≠ .inr 1 :=
    fun w hw => ⟨fun e => by subst e; rw [h0] at hw; exact hw.elim Sum.inr_ne_inl Sum.inr_ne_inl,
      fun e => by subst e; rw [h1] at hw; exact hw.elim Sum.inr_ne_inl Sum.inr_ne_inl⟩
  obtain ⟨ha, hb⟩ := key (c.diagram.pair (.inl 2)) (c.diagram.pair (.inl 3))
    (Bool.eq_false_iff.2 (c.isThroughLine 2 (by decide)).symm)
    (Bool.eq_false_iff.2 (c.isThroughLine 3 (by decide)).symm)
    (ne _ (.inl (pp _))).1 (ne _ (.inl (pp _))).2 (ne _ (.inr (pp _))).1 (ne _ (.inr (pp _))).2
    (fun e => by have := congrArg c.diagram.pair e; rw [pp, pp] at this; cases this)
    (fun h => (c.diagram.noncrossing (.inl 2) (.inl 3) (by decide) h).2)
  set g := NDiagram.ofGenerator 4 (some 0)
  refine NDiagram.ext (funext fun w => ?_)
  rcases w with a | a <;> fin_cases a
  · show c.diagram.pair (.inl 0) = g.pair (.inl 0); rw [hl 0 (by decide)]; decide
  · show c.diagram.pair (.inl 1) = g.pair (.inl 1); rw [hl 1 (by decide)]; decide
  · show c.diagram.pair (.inl 2) = g.pair (.inl 2); rw [ha]; decide
  · show c.diagram.pair (.inl 3) = g.pair (.inl 3); rw [hb]; decide
  · show c.diagram.pair (.inr 0) = g.pair (.inr 0); rw [h0]; decide
  · show c.diagram.pair (.inr 1) = g.pair (.inr 1); rw [h1]; decide
  · show c.diagram.pair (.inr 2) = g.pair (.inr 2); conv_lhs => rw [← ha, pp]
    decide
  · show c.diagram.pair (.inr 3) = g.pair (.inr 3); conv_lhs => rw [← hb, pp]
    decide

/-- `x ⟐ x` exists for `x = 0 – 1` on four points. -/
theorem cupCap_s01_nonempty : Nonempty (CupCap s01 s01) :=
  ⟨⟨NDiagram.ofGenerator 4 (some 0), by decide, by decide,
    fun i h => by revert i; unfold NDiagram.IsThroughLine; decide⟩⟩

end TemperleyLieb.Sanity

