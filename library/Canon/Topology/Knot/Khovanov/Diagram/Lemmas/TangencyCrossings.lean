import Canon.Topology.Knot.Polynomial.Existence.TangencyNoClasp

open Set

namespace Khovanov.PlaneDiagram

variable {D D₁ : PlaneDiagram} {K : Set (ℝ × ℝ)}

/-- The crossings of a tangency move: the first diagram has no crossing in `K`; the second has
exactly two, `x ≠ y`; its picture in `K` is two arcs, and at both crossings the arc `1` passes
over the arc `0` (the two crossings are crossings of the two arcs, with the same arc over). -/
theorem isTangencyMove_crossings (h : D.IsTangencyMove K D₁) :
    D.crossings ∩ K = ∅ ∧ (D₁.crossings ∩ K).ncard = 2 ∧
      ∃ (c : Fin 2 → Fin D₁.n) (a b : Fin 2 → ℝ), (∀ k, D₁.IsArcIn K (c k) (a k) (b k)) ∧
        D₁.image ∩ K = ⋃ k, (fun t => (D₁.toFun (c k) t).1) '' Icc (a k) (b k) ∧
        (∃ x y, x ≠ y ∧ D₁.crossings ∩ K = {x, y}) ∧
        ∀ z ∈ D₁.crossings ∩ K, ∃ p ∈ Icc (a 1) (b 1), ∃ q ∈ Icc (a 0) (b 0),
          D₁.IsCrossing z (c 1) p (c 0) q := by
  obtain ⟨c, a, b, harc, himg, hcr⟩ := h.exists_hasLayersIn
  refine ⟨h.2.2.1, h.2.2.2.2.2.1, c, a, b, harc, himg,
    Set.ncard_eq_two.1 h.2.2.2.2.2.1, fun z hz => ?_⟩
  obtain ⟨k, l, hlk, hk⟩ := hcr z hz
  have hk1 : k = 1 := by
    fin_cases k <;> fin_cases l <;> simp_all
  have hl0 : l = 0 := by
    fin_cases k <;> fin_cases l <;> simp_all
  subst hk1 hl0
  exact hk

/-- The count in `K`: a tangency move adds two crossings in `K` to the crossings of the first
diagram there (which are none). -/
theorem isTangencyMove_ncard_crossings_inter (h : D.IsTangencyMove K D₁) :
    (D₁.crossings ∩ K).ncard = (D.crossings ∩ K).ncard + 2 := by
  rw [h.2.2.1, ncard_empty, zero_add]
  exact h.2.2.2.2.2.1

/-- Off the interior of `K`, a diagram moved by an isotopy fixed there has the same crossings. -/
theorem mem_crossings_iff_of_isotopicIn (h : D.IsotopicIn K D₁) {x : ℝ × ℝ}
    (hx : x ∉ interior K) : x ∈ D.crossings ↔ x ∈ D₁.crossings := by
  obtain ⟨H, -, -, hfix, σ, hσ⟩ := h
  have hpre : ∀ i' s', ∃ i s, H 1 (D.toFun i s) = D₁.toFun i' s' := fun i' s' => by
    obtain ⟨φ, -, -, hφ⟩ := hσ (σ.symm i')
    refine ⟨σ.symm i', φ.symm s', ?_⟩
    rw [hφ, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
  have hback : ∀ i' s', (D₁.toFun i' s').1 = x → ∃ i s, D.toFun i s = D₁.toFun i' s' :=
    fun i' s' he => by
      obtain ⟨i, s, hs⟩ := hpre i' s'
      refine ⟨i, s, (H 1).injective ?_⟩
      rw [hs, hfix 1 _ (he ▸ hx)]
  constructor
  · rintro ⟨i, j, s, t, hs, ht, hne⟩
    obtain ⟨φ, -, -, hφ⟩ := hσ i
    obtain ⟨ψ, -, -, hψ⟩ := hσ j
    have e₁ : D₁.toFun (σ i) (φ s) = D.toFun i s := by
      rw [← hφ, hfix 1 _ (hs ▸ hx)]
    have e₂ : D₁.toFun (σ j) (ψ t) = D.toFun j t := by
      rw [← hψ, hfix 1 _ (ht ▸ hx)]
    exact ⟨σ i, σ j, φ s, ψ t, by rw [e₁, hs], by rw [e₂, ht], by rw [e₁, e₂]; exact hne⟩
  · rintro ⟨i', j', s', t', hs, ht, hne⟩
    obtain ⟨i, s, e₁⟩ := hback i' s' hs
    obtain ⟨j, t, e₂⟩ := hback j' t' ht
    exact ⟨i, j, s, t, by rw [e₁, hs], by rw [e₂, ht], by rw [e₁, e₂]; exact hne⟩

/-- A tangency move raises the number of crossings of the diagram by two: off the interior of
`K` the crossings are the same, on the rim of `K` there are none, and inside there are two new
ones. -/
theorem isTangencyMove_ncard_crossings (h : D.IsTangencyMove K D₁) :
    D₁.crossings.ncard = D.crossings.ncard + 2 := by
  have hiff := fun x => mem_crossings_iff_of_isotopicIn (D := D) (D₁ := D₁) h.2.1 (x := x)
  have h0 : D.crossings ∩ K = ∅ := h.2.2.1
  have hsplit : D₁.crossings = D.crossings ∪ (D₁.crossings ∩ K) := by
    ext x
    constructor
    · intro hx
      by_cases hK : x ∈ K
      · exact Or.inr ⟨hx, hK⟩
      · exact Or.inl ((hiff x fun hi => hK (interior_subset hi)).2 hx)
    · rintro (hx | hx)
      · have hK : x ∉ K := fun hK => eq_empty_iff_forall_notMem.1 h0 x ⟨hx, hK⟩
        exact (hiff x fun hi => hK (interior_subset hi)).1 hx
      · exact hx.1
  have hdisj : Disjoint D.crossings (D₁.crossings ∩ K) := by
    exact Set.disjoint_left.2 fun x hx hx₁ => eq_empty_iff_forall_notMem.1 h0 x ⟨hx, hx₁.2⟩
  rw [hsplit, ncard_union_eq hdisj D.finite (D₁.finite.subset inter_subset_left),
    h.2.2.2.2.2.1]

/-- The number of crossings of a diagram, as the size of its finite set of crossings. -/
theorem crossingFinset_card_eq_ncard (E : PlaneDiagram) :
    E.crossingFinset.card = E.crossings.ncard :=
  (ncard_eq_toFinset_card E.crossings E.finite).symm

/-- The same count for the finite sets of crossings. -/
theorem isTangencyMove_card_crossingFinset (h : D.IsTangencyMove K D₁) :
    D₁.crossingFinset.card = D.crossingFinset.card + 2 := by
  rw [crossingFinset_card_eq_ncard, crossingFinset_card_eq_ncard]
  exact isTangencyMove_ncard_crossings h

end Khovanov.PlaneDiagram
