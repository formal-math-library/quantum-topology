import Canon.Topology.Knot.FiniteType.ChordDiagram.Dashed

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiSpace

variable {n l : ℕ}

/-- The feet of `D` on its solid circles are at most its univalent vertices.
Catalogue: qt-con-the-map-n-replacing-solid-circles-by-dashed-lines. -/
theorem sum_card_circleFeet_le (D : JacobiDiagram (.ofLink l) Empty) :
    ∑ i : Fin (TangleSkeleton.ofLink l).circles, ((D.ends.preimage (JacobiDiagram.HalfEdge.foot (.inl i))
        fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2)).card ≤
      (D.ends.filter (!·.isInner)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => HalfEdge.foot (.inl p.1) p.2) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_sigma] at hp
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, rfl⟩
    exact Finset.mem_preimage.mp hp.2
  · intro p _ q _ h
    obtain ⟨h1, h2⟩ := HalfEdge.foot.inj h
    obtain ⟨i, t⟩ := p
    obtain ⟨i', t'⟩ := q
    cases Sum.inl.inj h1
    cases h2
    rfl

/-- A diagram on `⊔^l S¹` of degree below `n l` has a solid circle with fewer than `2n` feet.
Catalogue: qt-con-the-map-n-replacing-solid-circles-by-dashed-lines. -/
theorem exists_card_circleFeet_lt (D : JacobiDiagram (.ofLink l) Empty) (hk : D.degree < n * l) :
    ∃ i : Fin l, ((D.ends.preimage (JacobiDiagram.HalfEdge.foot (.inl i))
        fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2)).card < 2 * n := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have h1 := Finset.card_nsmul_le_sum Finset.univ
    (fun i : Fin (TangleSkeleton.ofLink l).circles => ((D.ends.preimage (JacobiDiagram.HalfEdge.foot (.inl i))
        fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2)).card) (2 * n) fun i _ => h i
  have h2 := sum_card_circleFeet_le D
  have hc : (TangleSkeleton.ofLink l).circles = l := rfl
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [JacobiDiagram.degree] at hk
  have h3 : (TangleSkeleton.ofLink l).circles * (2 * n) = 2 * (n * l) := by rw [hc]; ring
  omega

end JacobiSpace
