import Canon.Published3.Surface.TriangleAdjacency
import Canon.Surface.IdealTriangulation.SkewAdjacency.Sanity

/-!
# Tests for the signed adjacencies within one triangle

* The map `π_T`: the loop around a folded edge, every other edge itself; it is idempotent, and no
  folded edge is a value.
* **Definition 4.1 of Fomin, Shapiro and Thurston**: the sum of the matrices `B^Δ` of the triangles
  that are not self-folded is the signed adjacency matrix of the library.
* The matrices of the three puzzle pieces of their Figure 9.
-/

namespace Published3.TriangleAdjacencySanity

open Surface Surface.SkewAdjacencySanity

section

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] [DecidableEq E]
  (T : IdealTriangulation S F E)

/-- `π_T(i)` is the only edge that stands for `i`. -/
theorem enclosingEdges_eq (i : E) : enclosingEdges T.side i = {enclosingLoop T i} := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (T.card_enclosingEdges i)
  have h : enclosingLoop T i ∈ enclosingEdges T.side i := Finset.choose_mem _ _ _
  rw [he, Finset.mem_singleton] at h
  rw [he, h]

/-- The value of `π_T` is determined by the labelling of the sides. -/
theorem enclosingLoop_eq {i e : E} (h : e ∈ enclosingEdges T.side i) : enclosingLoop T i = e := by
  rw [enclosingEdges_eq, Finset.mem_singleton] at h
  exact h.symm

/-- If two sides of a triangle lie on one edge, this edge is sent to the third side. -/
theorem enclosingLoop_folded {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1)) :
    enclosingLoop T (T.side f k) = T.side f (k + 2) :=
  enclosingLoop_eq T (by simp [T.enclosingEdges_of_side_eq h])

/-- An edge along which no triangle is folded is sent to itself. -/
theorem enclosingLoop_of_forall_ne {i : E} (h : ∀ f k, T.side f k = i → T.side f (k + 1) ≠ i) :
    enclosingLoop T i = i :=
  enclosingLoop_eq T (by simp [enclosingEdges_eq_singleton h])

/-- A boundary edge is sent to itself. -/
theorem enclosingLoop_of_isBoundaryEdge {i : E} (h : T.IsBoundaryEdge i) :
    enclosingLoop T i = i := by
  refine enclosingLoop_of_forall_ne T fun f k h1 h2 => ?_
  have h3 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  exact h3 k (congrArg Prod.snd (h.unique (y₁ := (f, k)) (y₂ := (f, k + 1)) h1 h2))

/-- The loop around a folded edge is not folded: the map is idempotent. -/
theorem enclosingLoop_enclosingLoop (i : E) :
    enclosingLoop T (enclosingLoop T i) = enclosingLoop T i := by
  by_cases h : ∃ f k, T.side f k = i ∧ T.side f (k + 1) = i
  · obtain ⟨f, k, rfl, h2⟩ := h
    rw [enclosingLoop_folded T h2.symm]
    exact enclosingLoop_eq T (by simp [T.enclosingEdges_side_add_two h2.symm])
  · have h' := enclosingLoop_of_forall_ne T fun f k h1 h2 => h ⟨f, k, h1, h2⟩
    rw [h', h']

/-- A folded edge is not a value of `π_T`. -/
theorem enclosingLoop_ne_folded {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1)) (i : E) :
    enclosingLoop T i ≠ T.side f k := by
  intro h'
  have h1 := enclosingLoop_enclosingLoop T i
  rw [h', enclosingLoop_folded T h] at h1
  exact T.side_add_two_ne_of_side_eq h h1

/-- A statement on the sides of a triangle. -/
private theorem exists_fin_three {P : Fin 3 → Prop} : (∃ k, P k) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
  · rintro (h | h | h)
    exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]

/-- The matrix of a self-folded triangle is zero. -/
theorem triangleAdjacency_of_folded {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1)) :
    triangleAdjacency T f = 0 := by
  have h1 : ∀ i, enclosingLoop T i ≠ T.side f k := enclosingLoop_ne_folded T h
  have h2 : ∀ m i, T.side f m = enclosingLoop T i → m = k + 2 := by
    intro m i hm
    have h3 : ∀ m k : Fin 3, m = k ∨ m = k + 1 ∨ m = k + 2 := by decide
    rcases h3 m k with rfl | rfl | rfl
    · exact absurd hm.symm (h1 i)
    · exact absurd (h.trans hm).symm (h1 i)
    · rfl
  have h3 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  ext i j
  simp only [triangleAdjacency, Matrix.of_apply, Matrix.zero_apply]
  rw [if_neg, if_neg]
  · rintro ⟨m, hm, hm'⟩
    exact h3 m ((h2 _ _ hm).trans (h2 _ _ hm').symm)
  · rintro ⟨m, hm, hm'⟩
    exact h3 m ((h2 _ _ hm').trans (h2 _ _ hm).symm)

/-- The entry as a signed count of the corners of the triangle. -/
theorem triangleAdjacency_eq_sum (f : F) (hf : Function.Injective (T.side f)) (i j : E) :
    triangleAdjacency T f i j = ∑ k : Fin 3,
      ((if T.side f (k + 1) = enclosingLoop T i ∧ T.side f k = enclosingLoop T j then 1 else 0) -
        (if T.side f k = enclosingLoop T i ∧ T.side f (k + 1) = enclosingLoop T j then 1 else 0)) := by
  have h01 : T.side f 0 ≠ T.side f 1 := fun h => by simpa using hf h
  have h12 : T.side f 1 ≠ T.side f 2 := fun h => by simpa using hf h
  have h20 : T.side f 2 ≠ T.side f 0 := fun h => by simpa using hf h
  have e : (0 : Fin 3) + 1 = 1 ∧ (1 : Fin 3) + 1 = 2 ∧ (2 : Fin 3) + 1 = 0 := by decide
  simp only [triangleAdjacency, Matrix.of_apply, exists_fin_three, Fin.sum_univ_three, e.1, e.2.1,
    e.2.2]
  grind

/-- **Definition 4.1 of Fomin, Shapiro and Thurston**: the signed adjacency matrix of `T` is the
sum of the matrices of the triangles of `T` that are not self-folded. -/
theorem signedAdjacency_eq_sum_triangleAdjacency (i j : {e : E // ¬ T.IsBoundaryEdge e}) :
    T.signedAdjacency i j = ∑ f with Function.Injective (T.side f), triangleAdjacency T f i j := by
  rw [signedAdjacency_eq_sum T (enclosingEdges_eq T i) (enclosingEdges_eq T j)]
  exact Finset.sum_congr rfl fun f hf =>
    (triangleAdjacency_eq_sum T f (Finset.mem_filter.1 hf).2 i j).symm

/-- The matrix of a triangle is skew-symmetric. -/
theorem triangleAdjacency_transpose (f : F) :
    (triangleAdjacency T f).transpose = -triangleAdjacency T f := by
  by_cases hf : Function.Injective (T.side f)
  · ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply, triangleAdjacency_eq_sum T f hf,
      triangleAdjacency_eq_sum T f hf, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_sub]
    exact congrArg₂ _ (if_congr and_comm rfl rfl) (if_congr and_comm rfl rfl)
  · have h : ∃ k, T.side f k = T.side f (k + 1) := by
      by_contra h
      exact hf (injective_of_forall_ne_add_one fun k hk => h ⟨k, hk⟩)
    obtain ⟨k, hk⟩ := h
    rw [triangleAdjacency_of_folded T hk, Matrix.transpose_zero, neg_zero]

end

/-! ### The puzzle pieces -/

/-- In a triangle every side is sent to itself. -/
theorem enclosingLoop_tri : enclosingLoop tri = ![0, 1, 2] := by
  decide

/-- In the punctured digon the folded edge `3` is sent to the loop `2`. -/
theorem enclosingLoop_digon : enclosingLoop digon = ![0, 1, 2, 2] := by
  decide

/-- In the twice-punctured monogon the folded edges `2` and `4` are sent to the loops `1` and
`3`. -/
theorem enclosingLoop_piece : enclosingLoop piece = ![0, 1, 1, 3, 3] := by
  decide

/-- **The first puzzle piece of Figure 9**, the triangle: its sides `1, 2, 3` in the clockwise order
are here the sides `0, 2, 1`. -/
theorem triangleAdjacency_tri : (triangleAdjacency tri ()).submatrix ![0, 2, 1] ![0, 2, 1] =
    !![0, 1, -1; -1, 0, 1; 1, -1, 0] := by
  decide

/-- **The second puzzle piece of Figure 9**, the once-punctured digon with the outer sides `0`, `1`:
the folded edge has the row of the loop around it. -/
theorem triangleAdjacency_digon :
    triangleAdjacency digon 0 = !![0, 1, -1, -1; -1, 0, 1, 1; 1, -1, 0, 0; 1, -1, 0, 0] := by
  decide

/-- **The third puzzle piece of Figure 9**, the twice-punctured monogon with the outer side `0`. -/
theorem triangleAdjacency_piece :
    triangleAdjacency piece 0 = !![0, 1, 1, -1, -1; -1, 0, 0, 1, 1; -1, 0, 0, 1, 1;
      1, -1, -1, 0, 0; 1, -1, -1, 0, 0] := by
  decide

/-- The self-folded triangle inside the punctured digon adds nothing. -/
theorem triangleAdjacency_digon_folded : triangleAdjacency digon 1 = 0 := by
  decide

end Published3.TriangleAdjacencySanity
