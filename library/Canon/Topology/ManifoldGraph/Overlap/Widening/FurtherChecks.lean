import Canon.Topology.ManifoldGraph.Overlap

open Set

namespace LabeledManifoldGraph

open ManifoldGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H H₀ : Type*}
  [TopologicalSpace H] [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H}
  {I₀ : ModelWithCorners ℝ E H₀} {M M₀ : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M₀] [ChartedSpace H₀ M₀] {Λ : Type*} {τ : Λ → Λ}

/-- A helper lemma: a point of a labeled graph `T ⊂ M₀` that lies on `∂M₀` is a vertex of `T`
(the open cells avoid `∂M₀`, and a circle is `1`-periodic).
Not quoted from the source: follows from the library's clauses.
Serves the graph of Sikora–Westbury §3.2.
Catalogue: qt-def-graph-reduction-rule-and-induced-reduction-manifold-graphs. -/
theorem support_inter_boundary_subset_V (T : LabeledManifoldGraph I₀ M₀ Λ τ) :
    T.support ∩ I₀.boundary M₀ ⊆ T.V := by
  rintro x ⟨hx | hx, hb⟩
  · exact hx
  obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.mp hx
  rcases c with i | k
  · have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    rcases eq_or_lt_of_le ht'.1 with h0 | h0
    · subst h0
      exact T.edge_end_mem i false
    rcases eq_or_lt_of_le ht'.2 with h1 | h1
    · subst h1
      exact T.edge_end_mem i true
    exact absurd (Or.inr hb) (T.cell_notMem (.inl i) t ⟨h0, h1⟩)
  · have hp : T.path (.inr k) t = T.loop k (Int.fract t) := by
      show T.loop k t = T.loop k (Int.fract t)
      rw [← Int.self_sub_floor, ← mul_one (⌊t⌋ : ℝ), (T.periodic_loop k).sub_int_mul_eq]
    rw [hp] at hb
    exact absurd (Or.inr hb)
      (T.cell_notMem (.inr k) (Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩)

/-- If `Γ ∩ j(M₀) = j(T)` (`IsRestriction j T Γ`), every vertex of `Γ` on `j(∂M₀)` is the image
of an external vertex of `T`: `V(Γ) ∩ j(∂M₀) ⊆ j(V(T) ∩ ∂M₀)`.
Not quoted from the source: follows from `IsRestriction` and `support_inter_boundary_subset_V`.
Serves Sikora–Westbury §3.4.
Catalogue: qt-def-graph-reduction-rule-and-induced-reduction-manifold-graphs. -/
theorem IsRestriction.V_inter_image_boundary_subset {j : M₀ → M}
    {T : LabeledManifoldGraph I₀ M₀ Λ τ} {Γ : LabeledManifoldGraph I M Λ τ}
    (h : IsRestriction j T Γ) :
    Γ.V ∩ j '' I₀.boundary M₀ ⊆ j '' (T.V ∩ I₀.boundary M₀) := by
  obtain ⟨hsupp, -, e, he, -⟩ := h
  have hinj : Function.Injective j := by
    rw [← he]
    exact e.isSmoothEmbedding.isEmbedding.injective
  rintro y ⟨hyV, x, hx, rfl⟩
  have hy : j x ∈ Γ.support ∩ range j := ⟨Or.inl hyV, x, rfl⟩
  rw [hsupp] at hy
  obtain ⟨z, hz, hzx⟩ := hy
  rw [hinj hzx] at hz
  exact ⟨x, ⟨T.support_inter_boundary_subset_V ⟨hz, hx⟩, hx⟩, rfl⟩

/-- Under the clauses `IsRestriction j T₀ Γ` and `IsRestriction j Tᵢ Γ'` of an induced reduction
(`ReductionRule.InducesAlong`), the vertices of `Γ` and of `Γ'` on the seam `j(∂M₀)` lie in
`j(B)`, the image of the rule's common external vertices.
Not quoted from the source: follows from `IsRestriction` and `WithBoundary.ext_eq`.
Serves Sikora–Westbury §3.4.
Catalogue: qt-def-graph-reduction-rule-and-induced-reduction-manifold-graphs. -/
theorem ReductionRule.V_inter_image_boundary_subset_image_B {R : Type*} [Zero R]
    (S : ReductionRule I₀ M₀ τ R) (T : WithBoundary I₀ M₀ τ S.B S.β) {j : M₀ → M}
    {Γ Γ' : LabeledManifoldGraph I M Λ τ} (h : IsRestriction j S.lhs.1 Γ)
    (h' : IsRestriction j T.1 Γ') :
    Γ.V ∩ j '' I₀.boundary M₀ ⊆ j '' S.B ∧ Γ'.V ∩ j '' I₀.boundary M₀ ⊆ j '' S.B :=
  ⟨h.V_inter_image_boundary_subset.trans (image_mono S.lhs.ext_eq.le),
    h'.V_inter_image_boundary_subset.trans (image_mono T.ext_eq.le)⟩

end LabeledManifoldGraph
