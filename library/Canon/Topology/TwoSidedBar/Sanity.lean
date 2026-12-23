import Canon.Lemmas.Topology.TwoSidedBarContinuousSMul
import Canon.Lemmas.Topology.TwoSidedBarUniversal
import Canon.Lemmas.Topology.TwoSidedBarWeight
import Canon.Topology.TwoSidedBar
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for the space `EG = B(G, G, ∗)`

The faces of a simplex `(h, g_1, …, g_n)` of `EG` multiply neighbouring entries, the first one
into `h`, and drop the last entry; the degeneracies insert the identity, so that a simplex with
an entry `1` is collapsed onto a face. The vertices of `EG` are the elements of `G`, embedded as
a subspace, and the edge `(h, g)` runs from the vertex `h` to the vertex `h g`. The group acts
freely, by left multiplication on the vertices, continuously in both variables when it is
locally compact and Hausdorff, and `EG` is contractible: it is a point exactly for the trivial
group. The vertices of the simplices identify `EG`, with its action, with the universal space
of `G` whose orbit space is the classifying space. Over a locally compact Hausdorff group the
topology of `EG` is the quotient topology of the disjoint union of the products `G × G^n × Δ^n`.
-/

namespace MulAction

open CategoryTheory TwoSidedBar Topology

universe u

section Simplices

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The action on the simplices: `g • [h, g_1, …, g_n; s] = [g h, g_1, …, g_n; s]`. -/
theorem EG_ρ_mk (g : G) {n : ℕ} (h : G) (gs : Fin n → G) (s : stdSimplex ℝ (Fin (n + 1))) :
    TopCat.Hom.hom ((EG G).ρ g) (TwoSidedBar.mk (h, gs, PUnit.unit) s) =
      TwoSidedBar.mk (g * h, gs, PUnit.unit) s :=
  rfl

/-- The face `d_0`: a point of the face opposite to the first vertex of `(h, g_1, …, g_{n + 1})`
is a point of `(h g_1, g_2, …, g_{n + 1})`. -/
theorem EG_mk_face_zero {n : ℕ} (h : G) (gs : Fin (n + 1) → G)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    @Eq (EG G).V (TwoSidedBar.mk (h, gs, PUnit.unit) (stdSimplex.map Fin.succ s))
      (TwoSidedBar.mk (h * gs 0, Fin.tail gs, PUnit.unit) s) :=
  mk_map_succ h gs PUnit.unit s

/-- The inner faces: a point of the face opposite to the vertex `a + 1` of
`(h, g_1, …, g_{n + 1})`, for `a < n`, is a point of
`(h, g_1, …, g_{a + 1} g_{a + 2}, …, g_{n + 1})`. -/
theorem EG_mk_face_castSucc_succ {n : ℕ} (a : Fin n) (h : G) (gs : Fin (n + 1) → G)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    @Eq (EG G).V (TwoSidedBar.mk (h, gs, PUnit.unit) (stdSimplex.map a.castSucc.succ.succAbove s))
      (TwoSidedBar.mk (h, Fin.contractNth a.castSucc (· * ·) gs, PUnit.unit) s) :=
  mk_map_succAbove_castSucc_succ a h gs PUnit.unit s

/-- The last face: a point of the face opposite to the last vertex of `(h, g_1, …, g_{n + 1})`
is a point of `(h, g_1, …, g_n)`. -/
theorem EG_mk_face_last {n : ℕ} (h : G) (gs : Fin (n + 1) → G)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    @Eq (EG G).V (TwoSidedBar.mk (h, gs, PUnit.unit) (stdSimplex.map Fin.castSucc s))
      (TwoSidedBar.mk (h, Fin.init gs, PUnit.unit) s) :=
  mk_map_castSucc h gs PUnit.unit s

/-- The degeneracies: the simplex `(h, g_1, …, g_j, 1, g_{j + 1}, …, g_n)` is collapsed onto
the simplex `(h, g_1, …, g_n)` along the map of simplices which repeats the vertex `j`. -/
theorem EG_mk_insertNth_one {n : ℕ} (j : Fin (n + 1)) (h : G) (gs : Fin n → G)
    (s : stdSimplex ℝ (Fin (n + 2))) :
    @Eq (EG G).V (TwoSidedBar.mk (h, Fin.insertNth j 1 gs, PUnit.unit) s)
      (TwoSidedBar.mk (h, gs, PUnit.unit) (stdSimplex.map j.predAbove s)) :=
  mk_insertNth_one j h gs PUnit.unit s

/-- A simplex all of whose entries after the first are the identity is collapsed to a vertex. -/
theorem EG_mk_one {n : ℕ} (h : G) (s : stdSimplex ℝ (Fin (n + 1))) :
    @Eq (EG G).V (TwoSidedBar.mk (h, fun _ => 1, PUnit.unit) s)
      (TwoSidedBar.mk (h, Fin.elim0, PUnit.unit) (stdSimplex.vertex 0)) :=
  mk_one h PUnit.unit s

/-- The edge `(h, g)` starts at the vertex `h`. -/
theorem EG_edge_source (h g : G) :
    @Eq (EG G).V (TwoSidedBar.mk (h, fun _ : Fin 1 => g, PUnit.unit) (stdSimplex.vertex 0))
      (TwoSidedBar.mk (h, Fin.elim0, PUnit.unit) (stdSimplex.vertex 0)) :=
  mk_edge_vertex_zero h g PUnit.unit

/-- The edge `(h, g)` ends at the vertex `h g`. -/
theorem EG_edge_target (h g : G) :
    @Eq (EG G).V (TwoSidedBar.mk (h, fun _ : Fin 1 => g, PUnit.unit) (stdSimplex.vertex 1))
      (TwoSidedBar.mk (h * g, Fin.elim0, PUnit.unit) (stdSimplex.vertex 0)) :=
  mk_edge_vertex_one h g PUnit.unit

/-- The vertices of `EG` are the elements of `G`: distinct elements give distinct vertices. -/
theorem EG_vertex_injective :
    @Function.Injective G (EG G).V
      fun h => TwoSidedBar.mk (h, Fin.elim0, PUnit.unit) (stdSimplex.vertex 0) := by
  intro h h' hh
  have := congrArg (firstVertex (H := G) (G := G) (F := PUnit.{u + 1})) hh
  rwa [firstVertex_mk_zero, firstVertex_mk_zero] at this

end Simplices

section Action

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The action is free: only the identity fixes a point of `EG`. -/
theorem EG_ρ_ne_self {g : G} (hg : g ≠ 1) (p : (EG G).V) :
    TopCat.Hom.hom ((EG G).ρ g) p ≠ p :=
  fun h => hg (eq_one_of_smul_eq h)

/-- For a locally compact Hausdorff group the action map `G × EG → EG` is continuous. -/
theorem EG_continuous_ρ [LocallyCompactSpace G] [T2Space G] :
    Continuous fun q : G × (EG G).V => TopCat.Hom.hom ((EG G).ρ q.1) q.2 :=
  continuous_smul

end Action

section Topology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The space `EG` is contractible. -/
theorem EG_contractibleSpace : ContractibleSpace (EG G).V :=
  contractibleSpace

/-- The space `EG` is the universal space of `G`, the realization of the simplicial space
`n ↦ G^{n+1}` whose orbit space is the classifying space: a homeomorphism which commutes with
the actions of `G` carries the point `s` of the simplex `(h, g_1, …, g_n)` of `EG` to the point
`s` of the simplex `[h, h g_1, …, h g_1 ⋯ g_n]`. -/
theorem EG_exists_homeomorph_universalSpace :
    ∃ e : (EG G).V ≃ₜ UniversalSpace G,
      (∀ (g : G) (p : (EG G).V), e (TopCat.Hom.hom ((EG G).ρ g) p) = g • e p) ∧
        ∀ {n : ℕ} (h : G) (gs : Fin n → G) (s : stdSimplex ℝ (Fin (n + 1))),
          e (TwoSidedBar.mk (h, gs, PUnit.unit) s) =
            UniversalSpace.simplex (fun i => h * Fin.partialProd gs i) s :=
  ⟨homeomorphUniversalSpace, homeomorphUniversalSpace_smul,
    fun h gs s => homeomorphUniversalSpace_mk h gs s⟩

/-- The simplices of `EG` are continuous maps from the standard simplices. -/
theorem EG_continuous_mk {n : ℕ} (b : G × (Fin n → G) × PUnit.{u + 1}) :
    @Continuous _ (EG G).V _ _ fun s : stdSimplex ℝ (Fin (n + 1)) => TwoSidedBar.mk b s :=
  continuous_mk continuous_const continuous_id

/-- For a locally compact Hausdorff group `G`, in particular for a Lie group, `EG` carries the
quotient topology of the disjoint union of the spaces `G × G^n × Δ^n` with their product
topologies. -/
theorem EG_isQuotientMap_mk [LocallyCompactSpace G] [T2Space G] :
    @IsQuotientMap (Σ n : ℕ, (G × (Fin n → G) × PUnit.{u + 1}) × stdSimplex ℝ (Fin (n + 1)))
      (EG G).V _ _ (Quot.mk _) := by
  have : CompactlyGeneratedSpace
      (Σ n : ℕ, (G × (Fin n → G) × PUnit.{u + 1}) × stdSimplex ℝ (Fin (n + 1))) :=
    inferInstance
  refine ⟨⟨?_⟩, Quot.mk_surjective⟩
  change TopologicalSpace.coinduced (Quot.mk _) (TopologicalSpace.compactlyGenerated.{u} _) = _
  rw [← eq_compactlyGenerated]
  rfl

/-- For a compactly generated group `G`, the vertices embed `G` into `EG` as a subspace. -/
theorem EG_isEmbedding_vertex [UCompactlyGeneratedSpace.{u} G] :
    @IsEmbedding G (EG G).V _ _
      fun h => TwoSidedBar.mk (h, Fin.elim0, PUnit.unit) (stdSimplex.vertex 0) := by
  classical
  have hc : @Continuous G (EG G).V _ _
      fun h => TwoSidedBar.mk (h, Fin.elim0, PUnit.unit) (stdSimplex.vertex 0) :=
    continuous_mk (continuous_id.prodMk continuous_const) continuous_const
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 hc) fun U hU => ?_⟩, EG_vertex_injective⟩
  refine isOpen_induced_iff.2 ⟨{p | (1 / 2 : ℝ) < weightIn U p},
    isOpen_setOf_lt_weightIn hU _, ?_⟩
  ext h
  change (1 / 2 : ℝ) <
    weightIn U (TwoSidedBar.mk (h, Fin.elim0, PUnit.unit) (stdSimplex.vertex 0)) ↔ h ∈ U
  rw [weightIn_mk_zero]
  split_ifs with hh
  · simpa [hh] using (by norm_num : (1 / 2 : ℝ) < 1)
  · simp [hh]

end Topology

section Values

/-- For the trivial group, `EG` is a point. -/
theorem EG_nonempty_homeomorph_punit {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Subsingleton G] : Nonempty ((EG G).V ≃ₜ PUnit.{u + 1}) := by
  have hs : Subsingleton (EG G).V := subsingleton_of_subsingleton
  exact ⟨{ toFun := fun _ => PUnit.unit
           invFun := fun _ => TwoSidedBar.mk (1, Fin.elim0, PUnit.unit) (stdSimplex.vertex 0)
           left_inv := fun _ => Subsingleton.elim _ _
           right_inv := fun _ => rfl
           continuous_toFun := continuous_const
           continuous_invFun := continuous_const }⟩

/-- For a nontrivial group, `EG` is not a point. -/
theorem EG_nontrivial {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Nontrivial G] : Nontrivial (EG G).V :=
  EG_vertex_injective.nontrivial

/-- The space `EG` of the circle group: a contractible space on which the circle acts freely and
continuously. -/
theorem EG_circle :
    ContractibleSpace (EG Circle).V ∧
      (∀ g : Circle, g ≠ 1 → ∀ p : (EG Circle).V, TopCat.Hom.hom ((EG Circle).ρ g) p ≠ p) ∧
      Continuous fun q : Circle × (EG Circle).V => TopCat.Hom.hom ((EG Circle).ρ q.1) q.2 :=
  ⟨EG_contractibleSpace, fun _ hg p => EG_ρ_ne_self hg p, EG_continuous_ρ⟩

end Values

end MulAction
