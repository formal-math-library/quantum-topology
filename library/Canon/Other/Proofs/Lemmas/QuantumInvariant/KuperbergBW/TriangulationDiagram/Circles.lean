import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Levels

/-!
# The two bodies, their circles and the regions between them

The middle level divides the realisation into the body near the triangles and tetrahedra, where
every sum of two weights is at most three quarters, and the body near the vertices and edges. Each
triangle gives a circle of the middle level which bounds a disc in the first, each edge one which
bounds a disc in the second. Off the circles of the triangles the middle level falls into one
region for each tetrahedron, off those of the edges into one for each vertex.

## Main definitions

* `lowerBody T`, `upperBody T`: the two sides;
* `lowerCircle s`, `upperCircle e`: the circles;
* `lowerRegion τ`, `upperRegion v`: the regions off the circles of each kind.
-/

noncomputable section

open Set Function

namespace Canon.Kuperberg.TriangulationDiagram

open OrderedSimplicialComplex

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The body near the triangles and tetrahedra: every sum of two weights is at most `3/4`. -/
def lowerBody (T : OrientedSingularManifold V) :
    Set (geometricRealization T.toAbstractSimplicialComplex) :=
  {x | pairMax x.1 ≤ 3 / 4}

/-- The body near the vertices and edges: some sum of two weights is at least `3/4`. -/
def upperBody (T : OrientedSingularManifold V) :
    Set (geometricRealization T.toAbstractSimplicialComplex) :=
  {x | 3 / 4 ≤ pairMax x.1}

/-- The circle of a triangle: the points of the middle level in the triangle. -/
def lowerCircle (s : T.Simplex 2) : Set (Surface T) :=
  {x | ∀ w ∉ s.vertices, x.1 w = 0}

/-- The circle of an edge: the points of the middle level where both its ends weigh `3/8`. -/
def upperCircle (e : T.Simplex 1) : Set (Surface T) :=
  {x | x.1 (e.1 0) = 3 / 8 ∧ x.1 (e.1 1) = 3 / 8}

/-- The points of the middle level inside a tetrahedron. -/
def lowerRegion (τ : T.Simplex 3) : Set (Surface T) :=
  {x | ∀ w ∈ τ.vertices, 0 < x.1 w}

/-- The points of the middle level weighing most at one vertex. -/
def upperRegion (v : V) : Set (Surface T) :=
  {x | ∀ w, w ≠ v → x.1 w < x.1 v}

theorem collar_mem_lowerBody_iff (p : Surface T × ℝ) : collar T p ∈ lowerBody T ↔ p.2 ≤ 0 := by
  show pairMax (collar T p).1 ≤ 3 / 4 ↔ _
  rw [pairMax_collar, ← collarLevel_zero, strictMono_collarLevel.le_iff_le]

theorem collar_mem_upperBody_iff (p : Surface T × ℝ) : collar T p ∈ upperBody T ↔ 0 ≤ p.2 := by
  show 3 / 4 ≤ pairMax (collar T p).1 ↔ _
  rw [pairMax_collar, ← collarLevel_zero, strictMono_collarLevel.le_iff_le]

theorem lowerBody_union_upperBody : lowerBody T ∪ upperBody T = univ :=
  eq_univ_of_forall fun x => le_total (pairMax x.1) (3 / 4)

theorem isClosed_lowerBody : IsClosed (lowerBody T) :=
  isClosed_le (continuous_pairMax.comp continuous_subtype_val) continuous_const

theorem isClosed_upperBody : IsClosed (upperBody T) :=
  isClosed_le continuous_const (continuous_pairMax.comp continuous_subtype_val)

theorem range_collar_zero :
    (range fun x : Surface T => collar T (x, 0)) = lowerBody T ∩ upperBody T := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(collar_mem_lowerBody_iff _).2 le_rfl, (collar_mem_upperBody_iff _).2 le_rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨y.1, y.2, le_antisymm h1 h2⟩, Subtype.ext (collar_zero _)⟩

/-- The circles of distinct edges are disjoint. -/
theorem pairwise_disjoint_upperCircle : Pairwise (Disjoint on upperCircle (T := T)) := by
  intro e e' hne
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨h0, h1⟩ ⟨h0', h1'⟩
  refine hne (Simplex.eq_of_vertices_eq (Finset.eq_of_subset_of_card_le ?_
    (by rw [Simplex.card_vertices, Simplex.card_vertices])))
  have key : ∀ w, x.1 w = 3 / 8 → w ∈ e'.vertices := fun w hw => by
    by_contra hmem
    obtain ⟨s, hs, ⟨hpos, hsum⟩, -⟩ := mem_iUnion₂.1 x.2.1
    have hw0 : w ≠ e'.1 0 := fun h => hmem (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hw1 : w ≠ e'.1 1 := fun h => hmem (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h01 : e'.1 0 ≠ e'.1 1 := fun h => absurd (e'.injective h) (by decide)
    have hle : ∑ u ∈ ({w, e'.1 0, e'.1 1} : Finset V), x.1 u ≤ ∑ u, x.1 u :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hpos u
    rw [Finset.sum_insert (by simp [hw0, hw1]), Finset.sum_insert (by simp [h01]),
      Finset.sum_singleton, hsum, hw, h0', h1'] at hle
    norm_num at hle
  intro w hw
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
  fin_cases k
  exacts [key _ h0, key _ h1]

/-- The circles of distinct triangles are disjoint. -/
theorem pairwise_disjoint_lowerCircle : Pairwise (Disjoint on lowerCircle (T := T)) := by
  intro s s' hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hs hs'
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  refine hne (Simplex.eq_of_vertices_eq ?_)
  have h3 := three_quarters_mem
  have hpos : ∀ k ≤ (2 : Fin 4), 0 < weights (3 / 4) q.1 k := fun k hk => by
    refine lt_of_lt_of_le ?_ (antitone_weights h3 q.2 hk)
    rw [weights_two]
    nlinarith [(mem_prod.1 q.2).2.2]
  have key : ∀ t : T.Simplex 2, surfacePoint F q ∈ lowerCircle t →
      ({0, 1, 2} : Finset (Fin 4)).image (vertexAt F) = t.vertices := fun t ht => by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (le_of_eq ?_)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hw
      by_contra hmem
      have := ht _ hmem
      rw [show (surfacePoint F q).1 = place F (weights (3 / 4) q.1) from rfl,
        place_vertexAt] at this
      exact (hpos k (by fin_cases hk <;> decide)).ne' this
    · rw [Simplex.card_vertices, Finset.card_image_of_injective _ (vertexAt_injective F)]
      rfl
  exact (key s hs).symm.trans (key s' hs')

end Canon.Kuperberg.TriangulationDiagram

end
