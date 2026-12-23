import Canon.Other.Proofs.Lemmas.Combinatorics.MatchingColouring
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryHug

/-!
# A two-colouring of the sides

On a gluing with at most one boundary side in each face the sides can be coloured by two colours
so that the two sides of an interior edge, and the two sides at each middle corner, differ. So
strands parallel through middle corners can be ordered on every edge in agreement with their
order at the corners.

## Main results

* `Canon.TriangleGluing.exists_sideColouring`
-/

noncomputable section

namespace Canon.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F}

/-- An interior side has exactly one other side on its edge. -/
theorem exists_partner [Finite F] {h : F × Fin 3} (hh : ¬G.IsBoundarySide h) :
    ∃ h', (G.side h'.1 h'.2 = G.side h.1 h.2 ∧ h' ≠ h) ∧
      ∀ x : F × Fin 3, G.side x.1 x.2 = G.side h.1 h.2 → x ≠ h → x = h' := by
  obtain ⟨d, hd⟩ := exists_nextCorner hh
  refine ⟨nextSide d, ⟨hd.1, hd.2⟩, fun x hx hxh => ?_⟩
  rcases incidences_eq_or_eq_or_eq hx (b := h) rfl (c := nextSide d) hd.1 with e | e | e
  exacts [absurd e hxh, e, absurd e.symm hd.2]

/-- **The two-colouring of the sides.** The sides of an interior edge differ, and so do the two
sides at a middle corner. -/
theorem exists_sideColouring [Finite F] (hG : G.HasNoEar) :
    ∃ B : F × Fin 3 → Bool,
      (∀ h h' : F × Fin 3, G.side h'.1 h'.2 = G.side h.1 h.2 → h' ≠ h → B h' = !B h) ∧
      ∀ k, G.IsBoundarySide (prevSide k) → B (nextSide k) = !B k := by
  classical
  let τ : (F × Fin 3) × Bool → (F × Fin 3) × Bool := fun x =>
    if h : G.IsBoundarySide x.1 then (x.1, !x.2) else ((exists_partner h).choose, x.2)
  let μ : (F × Fin 3) × Bool → (F × Fin 3) × Bool := fun x =>
    if G.IsBoundarySide (prevSide x.1) then (nextSide x.1, x.2)
    else if G.IsBoundarySide (nextSide x.1) then (prevSide x.1, x.2) else (x.1, !x.2)
  have hτ : Function.Involutive τ := fun ⟨h, b⟩ => by
    by_cases hh : G.IsBoundarySide h
    · simp [τ, hh]
    · obtain ⟨⟨he, hne⟩, -⟩ := (exists_partner hh).choose_spec
      have hp : ¬G.IsBoundarySide (exists_partner hh).choose :=
        not_isBoundarySide_of_side_eq he hne
      simp only [τ, dif_neg hh, dif_neg hp, Prod.mk.injEq, and_true]
      exact ((exists_partner hp).choose_spec.2 h he.symm hne.symm).symm
  have hτ' : ∀ x, τ x ≠ x := fun ⟨h, b⟩ => by
    by_cases hh : G.IsBoundarySide h
    · simp [τ, hh]
    · simp only [τ, dif_neg hh, ne_eq, Prod.mk.injEq, and_true]
      exact (exists_partner hh).choose_spec.1.2
  have hne : ∀ h : F × Fin 3, nextSide h ≠ h ∧ prevSide h ≠ h := fun ⟨f, n⟩ => by
    simp only [nextSide, prevSide, ne_eq, Prod.mk.injEq, true_and, add_eq_left]
    decide
  have hμ : Function.Involutive μ := fun ⟨h, b⟩ => by
    by_cases h₁ : G.IsBoundarySide (prevSide h)
    · have h₂ : ¬G.IsBoundarySide h := by
        have := hG _ h₁
        rwa [nextSide_prevSide] at this
      simp [μ, h₁, h₂, nextSide_nextSide]
    by_cases h₂ : G.IsBoundarySide (nextSide h)
    · have h₃ : G.IsBoundarySide (prevSide (prevSide h)) := by rwa [prevSide_prevSide]
      simp [μ, h₁, h₂, h₃]
    · simp [μ, h₁, h₂]
  have hμ' : ∀ x, μ x ≠ x := fun ⟨h, b⟩ => by
    simp only [μ]
    split_ifs <;> simp [(hne h).1, (hne h).2]
  obtain ⟨χ, hχ⟩ := hτ.exists_twoColouring hτ' hμ hμ'
  refine ⟨fun h => χ (h, false), fun h h' he hne => ?_, fun k hk => ?_⟩
  · have hh : ¬G.IsBoundarySide h := not_isBoundarySide_of_side_eq he.symm hne.symm
    have := (hχ (h, false)).1
    simp only [τ, dif_neg hh] at this
    rwa [← (exists_partner hh).choose_spec.2 h' he hne] at this
  · have := (hχ (k, false)).2
    simpa [μ, hk] using this

end Canon.TriangleGluing

end
