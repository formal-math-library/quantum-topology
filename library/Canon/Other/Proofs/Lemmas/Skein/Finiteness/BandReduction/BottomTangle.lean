import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.WindowTangle

/-!
# Tangles from no points

Where a tangle from no points to a row consists of straight legs below the row it has all of each
leg.

## Main results

* `Canon.Skein.IsPlanarTangle.mem_of_leg`
* `Canon.Skein.IsPlanarTangle.change_low`
-/

noncomputable section

open Set Function

namespace Canon.Skein

/-- A tangle from no points stays one with any lower side below all of its points. -/
theorem IsPlanarTangle.change_low {n : ℕ} {e : Fin 0 → ℝ} {y : Fin n → ℝ} {lo lo' b : ℝ}
    {T : Set (ℝ × ℝ)} {D : PlanarMatching 0 n} {c : ℕ} (hT : IsPlanarTangle e y lo b T D c)
    (h : ∀ p ∈ T, lo' < p.2) : IsPlanarTangle e y lo' b T D c := by
  obtain ⟨K, O, rfl, hK, hO, hdis⟩ := hT.exists_pieces
  have hend : ∀ z, stripEnd e y lo' b z = stripEnd e y lo b z := by
    rintro (i | j)
    exacts [i.elim0, rfl]
  refine ⟨⟨K, O, rfl, fun z => ?_, fun i => ?_, hdis⟩⟩
  · obtain ⟨hc, hcon, he, hp, hside⟩ := hK z
    refine ⟨hc, hcon, hend z ▸ he, hp, fun p hpK => ?_⟩
    have hlt := h p (.inl (mem_iUnion.2 ⟨z, hpK⟩))
    refine ⟨⟨hlt.le, (hside p hpK).1.2⟩, fun hs => ?_⟩
    rw [hend, hend]
    exact (hside p hpK).2 (.inr (hs.resolve_left hlt.ne'))
  · obtain ⟨hc, hcon, hside⟩ := hO i
    exact ⟨hc, hcon, fun p hp =>
      ⟨h p (.inr (mem_iUnion.2 ⟨i, hp⟩)), (hside p hp).2⟩⟩

/-- If a tangle from no points has only straight lines above a level, it holds all of them. -/
theorem IsPlanarTangle.mem_of_leg {n : ℕ} {e : Fin 0 → ℝ} {y : Fin n → ℝ} {lo b₀ b : ℝ}
    {T : Set (ℝ × ℝ)} {D : PlanarMatching 0 n} {c : ℕ} (hT : IsPlanarTangle e y lo b T D c)
    (hy : Injective y)
    (h : ∀ q ∈ T, b₀ ≤ q.2 → ∃ r, q.1 = y r) (r : Fin n) {t : ℝ} (ht : t ∈ Icc b₀ b) :
    (y r, t) ∈ T := by
  obtain ⟨K, O, hTKO, hK, -⟩ := hT.exists_pieces
  have hKT : ∀ z, K z ⊆ T := fun z w hw => hTKO ▸ .inl (mem_iUnion.2 ⟨z, hw⟩)
  obtain ⟨r', hr'⟩ : ∃ r', D.partner (.inr r) = .inr r' := by
    rcases hD : D.partner (.inr r) with i | r'
    exacts [i.elim0, ⟨r', rfl⟩]
  have hne : r' ≠ r := fun e => D.partner_ne (.inr r) (e ▸ hr')
  obtain ⟨-, hcon, hend, hpart, hside⟩ := hK (.inr r)
  have hend' : (y r', b) ∈ K (.inr r) := by
    have := (hK (.inr r')).2.2.1
    rwa [← hr', hpart, hr'] at this
  by_contra hn
  have hA : IsClosed {q : ℝ × ℝ | q.1 = y r ∧ t ≤ q.2} :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_le continuous_const continuous_snd)
  have hB : IsClosed ({q : ℝ × ℝ | q.2 ≤ t} ∪ Prod.fst ⁻¹' (y '' {r}ᶜ)) :=
    (isClosed_le continuous_snd continuous_const).union
      (((toFinite _).image _).isClosed.preimage continuous_fst)
  obtain ⟨q, hq, ⟨hqA, hqt⟩, hqB⟩ := isPreconnected_closed_iff.1 hcon.isPreconnected _ _ hA hB
    (fun q hq => by
      rcases le_total q.2 t with h' | h'
      · exact .inr (.inl h')
      obtain ⟨s, hs⟩ := h q (hKT _ hq) (ht.1.trans h')
      rcases eq_or_ne s r with rfl | hsr
      exacts [.inl ⟨hs, h'⟩, .inr (.inr ⟨s, hsr, hs.symm⟩)])
    ⟨_, hend, rfl, ht.2⟩ ⟨_, hend', .inr ⟨r', hne, rfl⟩⟩
  rcases hqB with h' | ⟨s, hs, e⟩
  · obtain rfl : q = (y r, t) := Prod.ext hqA (le_antisymm h' hqt)
    exact hn (hKT _ hq)
  · exact hs (hy (e.trans hqA))

end Canon.Skein

end
