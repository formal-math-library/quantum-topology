import Canon.Topology.ManifoldGraph.Overlap

open Set

namespace LabeledManifoldGraph

open ManifoldGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H H₀ : Type*}
  [TopologicalSpace H] [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H}
  {I₀ : ModelWithCorners ℝ E H₀} {M M₀ : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M₀] [ChartedSpace H₀ M₀] {Λ : Type*} {τ : Λ → Λ}

namespace WithBoundary

/-- A labeled graph `T ⊂ M₀` with external vertices `B` meets `∂M₀` in `B` alone: edge interiors
and circles avoid `∂M₀`, and the vertices on `∂M₀` are `B`.
See more: Sikora–Westbury, Confluence theory for graphs, §3.2 (unnumbered, prose) and §3.3
(unnumbered, prose).
Catalogue: qt-def-graph-reduction-rule-and-induced-reduction-manifold-graphs. -/
theorem support_inter_boundary_subset {B : Set M₀} {β : M₀ → Λ}
    (T : WithBoundary I₀ M₀ τ B β) : T.support ∩ I₀.boundary M₀ ⊆ B := by
  rintro x ⟨hx, hb⟩
  rw [← T.ext_eq]
  refine ⟨?_, hb⟩
  rcases hx with hx | hx
  · exact hx
  obtain ⟨c, hc⟩ := mem_iUnion.mp hx
  obtain ⟨s, hs, rfl⟩ := hc
  rcases c with i | k
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change T.edge i s ∈ I₀.boundary M₀ at hb
    change T.edge i s ∈ T.V
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0]
      exact T.edge_end_mem i false
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1]
      exact T.edge_end_mem i true
    · exact (T.cell_notMem (.inl i) s (show s ∈ Ioo (0 : ℝ) 1 from ⟨h0, h1⟩)
        (Or.inr hb)).elim
  · exfalso
    change T.loop k s ∈ I₀.boundary M₀ at hb
    have hper : T.loop k (s - ⌊s⌋ * 1) = T.loop k s := (T.periodic_loop k).sub_int_mul_eq ⌊s⌋
    rw [mul_one] at hper
    refine T.cell_notMem (.inr k) (s - ⌊s⌋) (show s - ⌊s⌋ ∈ Ico (0 : ℝ) 1 from
      ⟨?_, ?_⟩) (Or.inr (show T.loop k (s - ⌊s⌋) ∈ I₀.boundary M₀ by rw [hper]; exact hb))
    · rw [Int.self_sub_floor]
      exact Int.fract_nonneg s
    · rw [Int.self_sub_floor]
      exact Int.fract_lt_one s

/-- If `Γ ∩ j(M₀) = j(T)` (`IsRestriction`) for a labeled graph `T ⊂ M₀` with external vertices
`B`, the vertices of `Γ` on `j(∂M₀)` lie in `j(B)`.
See more: Sikora–Westbury, Confluence theory for graphs, §3.4 (unnumbered, prose).
Catalogue: qt-def-graph-reduction-rule-and-induced-reduction-manifold-graphs. -/
theorem vertices_inter_image_boundary_subset {B : Set M₀} {β : M₀ → Λ}
    (T : WithBoundary I₀ M₀ τ B β) {j : M₀ → M} {Γ : LabeledManifoldGraph I M Λ τ}
    (h : IsRestriction j T.1 Γ) : Γ.V ∩ j '' I₀.boundary M₀ ⊆ j '' B := by
  rintro x ⟨hxV, p, hp, rfl⟩
  have hs : j p ∈ Γ.support ∩ range j := ⟨Or.inl hxV, p, rfl⟩
  rw [h.1] at hs
  obtain ⟨q, hq, hqp⟩ := hs
  obtain ⟨e, he, -⟩ := h.2.2
  have hinj : Function.Injective j := he ▸ e.isSmoothEmbedding.isEmbedding.injective
  rw [hinj hqp] at hq
  exact ⟨p, T.support_inter_boundary_subset ⟨hq, hp⟩, rfl⟩

end WithBoundary

namespace ReductionRule

/-- For a rule `S = (T₀ →ˢ T)`, a summand `Tᵢ`, and graphs `Γ`, `Γ'` with `Γ ∩ j(M₀) = j(T₀)` and
`Γ' ∩ j(M₀) = j(Tᵢ)`: `Γ` and `Γ'` have the same vertices on `j(∂M₀)` if and only if, at each
common external vertex `x ∈ B`, `j(x)` is a vertex of `Γ'` exactly when it is one of `Γ`.
See more: Sikora–Westbury, Confluence theory for graphs, §3.4 (unnumbered, prose).
Catalogue: qt-def-graph-reduction-rule-and-induced-reduction-manifold-graphs. -/
theorem vertices_inter_image_boundary_eq_iff {R : Type*} [Zero R] (S : ReductionRule I₀ M₀ τ R)
    (T : WithBoundary I₀ M₀ τ S.B S.β) {j : M₀ → M} {Γ Γ' : LabeledManifoldGraph I M Λ τ}
    (hΓ : IsRestriction j S.lhs.1 Γ) (hΓ' : IsRestriction j T.1 Γ') :
    Γ'.V ∩ j '' I₀.boundary M₀ = Γ.V ∩ j '' I₀.boundary M₀ ↔
      ∀ x ∈ S.B, (j x ∈ Γ'.V ↔ j x ∈ Γ.V) := by
  have hB : S.B ⊆ I₀.boundary M₀ := by
    intro x hx
    rw [← S.lhs.ext_eq] at hx
    exact hx.2
  constructor
  · intro heq x hx
    have hxb : j x ∈ j '' I₀.boundary M₀ := mem_image_of_mem j (hB hx)
    constructor
    · intro h'
      have h2 : j x ∈ Γ'.V ∩ j '' I₀.boundary M₀ := ⟨h', hxb⟩
      rw [heq] at h2
      exact h2.1
    · intro h'
      have h2 : j x ∈ Γ.V ∩ j '' I₀.boundary M₀ := ⟨h', hxb⟩
      rw [← heq] at h2
      exact h2.1
  · intro hiff
    ext y
    constructor
    · rintro ⟨hyV, hyb⟩
      obtain ⟨x, hx, rfl⟩ := T.vertices_inter_image_boundary_subset hΓ' ⟨hyV, hyb⟩
      exact ⟨(hiff x hx).1 hyV, hyb⟩
    · rintro ⟨hyV, hyb⟩
      obtain ⟨x, hx, rfl⟩ := S.lhs.vertices_inter_image_boundary_subset hΓ ⟨hyV, hyb⟩
      exact ⟨(hiff x hx).2 hyV, hyb⟩

end ReductionRule

end LabeledManifoldGraph
