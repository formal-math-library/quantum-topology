import Canon.LatticeConjectures.ProductCylinder
import Canon.Published2.Prism.Basic
import Canon.Published2.ProductTriangulation
import Canon.Published3.Topology.PrismTriangulation
import Mathlib.Tactic.FinCases

/-!
# Tests for the staircase triangulation of a prism

* In the square the diagonal from the bottom to the top goes up in the order of the vertices.
* The triangulation of the prism over a simplex has the simplices `[v₀, …, vᵢ, wᵢ, …, wₙ]` and their
  faces.  The bottom and the top of the prism over a complex are copies of the complex.
* It is the staircase triangulation of the product with an edge.
* The product cylinders over a triangulation are those with this triangulation.
-/

namespace Published3.PrismTriangulation.Sanity

open Published3

variable {n : ℕ}

/-- In the prism over a segment the diagonal goes up: from `v₀` to `w₁`. -/
theorem diagonal_mem_prismComplex :
    {(0, 0), (1, 1)} ∈ (prismComplex (⊤ : AbstractSimplicialComplex (Fin 2))).faces :=
  ⟨Finset.image_nonempty.2 (Finset.insert_nonempty _ _), by decide⟩

/-- The other diagonal, from `v₁` to `w₀`, is no edge. -/
theorem other_diagonal_notMem_prismComplex :
    {(1, 0), (0, 1)} ∉ (prismComplex (⊤ : AbstractSimplicialComplex (Fin 2))).faces := fun h ↦
  absurd (h.2 1 0 (by decide) (by decide)) (by decide)

/-- The triangulation is the staircase triangulation of the product of the complex with an edge. -/
theorem prismComplex_eq_productTriangulation {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) : (prismComplex K).toPreAbstractSimplicialComplex =
      Published2.productTriangulation K.toPreAbstractSimplicialComplex ⊤ := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s ↦
    ⟨fun ⟨h, h'⟩ ↦ ⟨?_, h, ?_⟩, fun ⟨h', h, _⟩ ↦ ⟨h, fun v w hv hw ↦ ?_⟩⟩)
  · rintro ⟨v, i⟩ hv ⟨w, j⟩ hw -
    fin_cases i <;> fin_cases j
    · exact (le_total v w).imp (fun h ↦ ⟨h, le_rfl⟩) fun h ↦ ⟨h, le_rfl⟩
    · exact .inl ⟨h' v w hv hw, zero_le_one⟩
    · exact .inr ⟨h' w v hw hv, zero_le_one⟩
    · exact (le_total v w).imp (fun h ↦ ⟨h, le_rfl⟩) fun h ↦ ⟨h, le_rfl⟩
  · exact (Finset.image_nonempty.1 (K.isRelLowerSet_faces h).1).image _
  · rcases h' hv hw (by simp) with h | h
    · exact h.1
    · have h1 : (1 : Fin 2) ≤ 0 := h.2
      exact absurd h1 (by decide)

/-- The bottom and the top of the prism over a complex are copies of the complex. -/
theorem product_singleton_mem_prismComplex {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) (s : Finset V) (e : Fin 2) :
    s ×ˢ {e} ∈ (prismComplex K).faces ↔ s ∈ K.faces := by
  change (s ×ˢ {e}).image Prod.fst ∈ K.faces ∧ _ ↔ _
  rw [Finset.product_image_fst (Finset.singleton_nonempty e)]
  refine and_iff_left fun v w hv hw ↦ ?_
  rw [Finset.mem_product, Finset.mem_singleton] at hv hw
  exact absurd (hv.2.trans hw.2.symm) zero_ne_one

/-- The vertices of the simplex `[v₀, …, vᵢ, wᵢ, …, wₙ]` of the prism over a simplex. -/
def stair (i : Fin (n + 1)) : Finset (Fin (n + 1) × Fin 2) :=
  Finset.univ.image (Published2.Prism.vertices (fun j ↦ (j, 0)) (fun j ↦ (j, 1)) i)

/-- The bottom vertices of a stair are those up to its step, the top vertices those from it on. -/
theorem mem_stair (i v : Fin (n + 1)) :
    ((v, 0) ∈ stair i ↔ v ≤ i) ∧ ((v, 1) ∈ stair i ↔ i ≤ v) := by
  simp only [stair, Finset.mem_image, Finset.mem_univ, true_and, Published2.Prism.vertices]
  refine ⟨⟨?_, fun h ↦ ⟨v.castSucc, ?_⟩⟩, ⟨?_, fun h ↦ ⟨v.succ, ?_⟩⟩⟩
  · rintro ⟨k, hk⟩
    split_ifs at hk with h
    · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 hk
      rw [Fin.predAbove_of_le_castSucc _ _ h]
      exact h
    · exact absurd (congrArg Prod.snd hk) one_ne_zero
  · rw [if_pos (Fin.castSucc_le_castSucc_iff.2 h), Fin.predAbove_castSucc_of_le _ _ h]
  · rintro ⟨k, hk⟩
    split_ifs at hk with h
    · exact absurd (congrArg Prod.snd hk) zero_ne_one
    · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 hk
      rw [Fin.predAbove_of_castSucc_lt _ _ (not_le.1 h)]
      exact (Fin.le_pred_iff (Fin.ne_zero_of_lt (not_le.1 h))).2
        (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h))
  · rw [if_neg (not_le.2 (Fin.castSucc_lt_succ_iff.2 h)), Fin.predAbove_succ_of_le _ _ h]

/-- The staircase triangulation of the prism over a simplex consists of the simplices
`[v₀, …, vᵢ, wᵢ, …, wₙ]` and their faces. -/
theorem mem_prismComplex_top {s : Finset (Fin (n + 1) × Fin 2)} :
    s ∈ (prismComplex (⊤ : AbstractSimplicialComplex (Fin (n + 1)))).faces ↔
      s.Nonempty ∧ ∃ i, s ⊆ stair i := by
  change (s.image Prod.fst).Nonempty ∧ _ ↔ _
  rw [Finset.image_nonempty]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨i, h₀, h₁⟩ : ∃ i, (∀ v, (v, 0) ∈ s → v ≤ i) ∧ ∀ w, (w, 1) ∈ s → i ≤ w := by
      rcases ({v | (v, 0) ∈ s} : Finset (Fin (n + 1))).eq_empty_or_nonempty with hb | hb
      · refine ⟨0, fun v hv ↦ ?_, fun w _ ↦ Fin.zero_le w⟩
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩) (hb ▸ Finset.notMem_empty v)
      · refine ⟨Finset.max' _ hb, fun v hv ↦ Finset.le_max' _ v (by simpa using hv), fun w hw ↦ ?_⟩
        exact h _ w (Finset.mem_filter.1 (Finset.max'_mem _ hb)).2 hw
    refine ⟨i, fun ⟨v, e⟩ hx ↦ ?_⟩
    fin_cases e
    · exact (mem_stair i v).1.2 (h₀ v hx)
    · exact (mem_stair i v).2.2 (h₁ v hx)
  · rintro ⟨i, hi⟩ v w hv hw
    exact ((mem_stair i v).1.1 (hi hv)).trans ((mem_stair i w).2.1 (hi hw))

/-- The product cylinders over a triangulation are those that are cut by the staircase
triangulation. -/
theorem isProductCylinder_iff {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (Z : T.Cylinder) : LatticeConjectures.IsProductCylinder Z ↔
      (∀ x, (∃ a, Z.bottom a = x) ∨ ∃ a, Z.top a = x) ∧ (∀ a b, Z.bottom a < Z.top b) ∧
        ∀ s t : Finset (Fin T.numVertices),
          s.map Z.bottom.toEmbedding ∪ t.map Z.top.toEmbedding ∈ Z.toTriangulationB.faces ↔
            s ×ˢ {0} ∪ t ×ˢ {1} ∈ (prismComplex T.complex).faces := by
  have h : ∀ s t : Finset (Fin T.numVertices),
      s ×ˢ {0} ∪ t ×ˢ {1} ∈ (prismComplex T.complex).faces ↔
        s ∪ t ∈ T.faces ∧ ∀ a ∈ s, ∀ b ∈ t, a ≤ b := by
    intro s t
    have himage : (s ×ˢ {(0 : Fin 2)} ∪ t ×ˢ {1}).image Prod.fst = s ∪ t := by
      ext v; simp
    change (s ×ˢ {(0 : Fin 2)} ∪ t ×ˢ {1}).image Prod.fst ∈ T.faces ∧ _ ↔ _
    rw [himage]
    refine and_congr_right fun _ ↦ ?_
    simp
    exact ⟨fun h a ha b hb ↦ h a b ha hb, fun h a b ha hb ↦ h a ha b hb⟩
  simp only [LatticeConjectures.IsProductCylinder, h]

end Published3.PrismTriangulation.Sanity
