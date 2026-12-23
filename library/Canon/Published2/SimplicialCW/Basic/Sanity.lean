import Canon.Lemmas.Links2.SimplicialCW.Examples
import Canon.Lemmas.Links2.SimplicialCW.OfDelta
import Canon.Published2.SimplicialCW.Basic

/-!
# Tests for CW complexes that are simplicial complexes

The cells correspond to the simplices, each closed cell is a closed simplex, and the faces of a
cell are cells. Every Hausdorff simplicial complex is an example, the standard simplices among
them. A circle made from one vertex and one edge is not a simplicial complex.
-/

namespace Published2.SimplicialCW

universe u

open Set Topology RelCWComplex

section

variable {X : Type u} [TopologicalSpace X] [CWSpace X] {K : DeltaComplexStructure X}

/-- Every cell is the interior of exactly one simplex. -/
theorem existsUnique_simplex (h : Triangulates K) {n : ℕ} (e : cell (univ : Set X) n) :
    ∃! α : K.simplex n, K.charMap n α '' {t | ∀ i, 0 < t i} = openCell n e := by
  obtain ⟨α, hα⟩ := h.exists_simplex n e
  refine ⟨α, hα, fun β hβ => ?_⟩
  obtain ⟨t, ht⟩ := (dense_openSimplex n).nonempty
  have h1 : K.charMap n β t ∈ K.charMap n α '' {t | ∀ i, 0 < t i} := by
    rw [hα, ← hβ]
    exact ⟨t, ht, rfl⟩
  exact eq_of_heq (Sigma.mk.inj_iff.1 ((K.existsUnique_mem _).unique (y₁ := ⟨n, β⟩)
    (y₂ := ⟨n, α⟩) ⟨t, ht, rfl⟩ h1)).2

/-- The interior of every simplex is exactly one cell. -/
theorem existsUnique_cell (h : Triangulates K) {n : ℕ} (α : K.simplex n) :
    ∃! e : cell (univ : Set X) n, openCell n e = K.charMap n α '' {t | ∀ i, 0 < t i} := by
  obtain ⟨t, ht⟩ := (dense_openSimplex n).nonempty
  have hx := (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))).ge
    (mem_univ (K.charMap n α t))
  simp only [mem_iUnion] at hx
  obtain ⟨m, e, he⟩ := hx
  obtain ⟨β, hβ⟩ := h.exists_simplex m e
  obtain ⟨rfl, hαβ⟩ := Sigma.mk.inj_iff.1 ((K.existsUnique_mem _).unique (y₁ := ⟨n, α⟩)
    (y₂ := ⟨m, β⟩) ⟨t, ht, rfl⟩ (hβ.ge he))
  obtain rfl := eq_of_heq hαβ
  refine ⟨e, hβ.symm, fun e' he' => ?_⟩
  by_contra hne
  refine Set.disjoint_left.1 (disjoint_openCell_of_ne (C := (univ : Set X)) (i := e') (j := e)
    fun h => hne (eq_of_heq (Sigma.mk.inj_iff.1 h).2)) ?_ he
  rw [he']
  exact ⟨t, ht, rfl⟩

/-- The simplex of a cell does not depend on a choice. -/
theorem singularSimplex_eq (h : Triangulates K) {n : ℕ} (e : cell (univ : Set X) n)
    {α : K.simplex n} (hα : K.charMap n α '' {t | ∀ i, 0 < t i} = openCell n e) :
    h.singularSimplex e = K.charMap n α := by
  rw [(existsUnique_simplex h e).unique hα (h.exists_simplex n e).choose_spec]
  rfl

/-- The coordinates are the inverse of the characteristic map. -/
theorem closedCellHomeomorph_symm (h : Triangulates K) {n : ℕ} (e : cell (univ : Set X) n)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    ((h.closedCellHomeomorph e).symm t : X) = h.singularSimplex e t :=
  rfl

/-- A point of a closed cell lies in the open cell when its coordinates are positive. -/
theorem mem_openCell_iff (h : Triangulates K) {n : ℕ} (e : cell (univ : Set X) n)
    (x : (closedCell n e : Set X)) :
    (x : X) ∈ openCell n e ↔ ∀ i, 0 < h.closedCellHomeomorph e x i := by
  obtain ⟨t, rfl⟩ := (h.closedCellHomeomorph e).symm.surjective x
  obtain ⟨α, hα, -⟩ := existsUnique_simplex h e
  rw [Homeomorph.apply_symm_apply, closedCellHomeomorph_symm, singularSimplex_eq h e hα, ← hα]
  exact (injective_charMap K h.isSimplicial.1 α).mem_set_image

/-- Every face of the simplex of a cell is the simplex of a cell. -/
theorem exists_singularSimplex_face (h : Triangulates K) {n : ℕ} (e : cell (univ : Set X) (n + 1))
    (i : Fin (n + 2)) :
    ∃ e' : cell (univ : Set X) n, ∀ t,
      h.singularSimplex e (stdSimplex.map i.succAbove t) = h.singularSimplex e' t := by
  obtain ⟨α, hα, -⟩ := existsUnique_simplex h e
  obtain ⟨β, hβ⟩ := K.face_eq n α i
  obtain ⟨e', he', -⟩ := existsUnique_cell h β
  exact ⟨e', fun t => by rw [singularSimplex_eq h e hα, singularSimplex_eq h e' he'.symm, hβ]⟩

/-- The vertices of a cell are distinct. -/
theorem injective_vertex (h : Triangulates K) {n : ℕ} (e : cell (univ : Set X) n) :
    Function.Injective fun i => h.singularSimplex e (stdSimplex.vertex i) :=
  h.isSimplicial.1 n _

/-- A cell is determined by its vertices. -/
theorem eq_of_range_vertex_eq (h : Triangulates K) {n : ℕ} {e e' : cell (univ : Set X) n}
    (he : (range fun i => h.singularSimplex e (stdSimplex.vertex i)) =
      range fun i => h.singularSimplex e' (stdSimplex.vertex i)) : e = e' := by
  have := h.isSimplicial.2 n _ _ he
  have h1 := (h.exists_simplex n e).choose_spec
  have h2 := (h.exists_simplex n e').choose_spec
  rw [this, h2] at h1
  by_contra hne
  obtain ⟨x, hx⟩ := openCell_nonempty (C := (univ : Set X)) n e
  exact Set.disjoint_left.1 (disjoint_openCell_of_ne (C := (univ : Set X)) (i := e) (j := e')
    fun h => hne (eq_of_heq (Sigma.mk.inj_iff.1 h).2)) hx (h1 ▸ hx)

/-- A CW complex with a single vertex and an edge, such as a circle, is not triangulated by any
simplicial complex. -/
theorem not_triangulates_of_one_vertex [Subsingleton (cell (univ : Set X) 0)]
    (e : cell (univ : Set X) 1) : ¬ Triangulates K := by
  intro h
  obtain ⟨a, ha⟩ := exists_singularSimplex_face h e 0
  obtain ⟨b, hb⟩ := exists_singularSimplex_face h e 1
  have h01 := (ha (stdSimplex.vertex 0)).trans
    ((congrArg (fun c => h.singularSimplex c (stdSimplex.vertex 0)) (Subsingleton.elim a b)).trans
      (hb (stdSimplex.vertex 0)).symm)
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex] at h01
  exact absurd (injective_vertex h e h01) (by decide)

end

/-- Every simplicial complex on a Hausdorff space triangulates a CW complex. -/
theorem exists_triangulates {X : Type u} [TopologicalSpace X] [T2Space X]
    (K : DeltaComplexStructure X) (hK : K.IsSimplicial) : ∃ _ : CWSpace X, Triangulates K := by
  obtain ⟨c, σ, hσ⟩ := exists_cwSpace K
  exact ⟨c, hK, fun n e => ⟨(σ n).symm e, by rw [← hσ, Equiv.apply_symm_apply]⟩⟩

/-- The standard simplex is a simplicial complex, and so a triangulated CW complex. -/
theorem exists_standard_triangulates (n : ℕ) :
    ∃ _ : CWSpace (stdSimplex ℝ (Fin (n + 1))), Triangulates (standard n) :=
  exists_triangulates _ (isSimplicial_standard n)

/-- The circle made of two vertices and two edges is a CW complex that this complex does not
triangulate: the edges have the same end points. -/
theorem exists_not_triangulates_digon :
    ∃ _ : CWSpace Digon, (∀ n (e : cell (univ : Set Digon) n), ∃ α : digon.simplex n,
      digon.charMap n α '' {t | ∀ i, 0 < t i} = openCell n e) ∧ ¬ Triangulates digon := by
  obtain ⟨c, σ, hσ⟩ := exists_cwSpace digon
  exact ⟨c, fun n e => ⟨(σ n).symm e, by rw [← hσ, Equiv.apply_symm_apply]⟩,
    fun h => not_isSimplicial_digon h.isSimplicial⟩

end Published2.SimplicialCW
