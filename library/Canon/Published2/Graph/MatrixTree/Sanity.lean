import Canon.Combinatorics.Multigraph.TuttePolynomial
import Canon.Published2.Graph.MatrixTree
import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tests for the matrices and trees of the matrix-tree theorem

* The incidence numbers of an edge add up to zero and vanish for a loop.  For a simple graph their
  squares are the entries of Mathlib's incidence matrix.
* The entries of the two Laplacian matrices.  For a simple graph `laplacian` is Mathlib's Laplacian
  matrix, and `laplacian` is the sum of `directedLaplacian` for the graph and for its reversal.
* The matrix-tree theorem: the principal minors of `directedLaplacian` count the rooted trees.
* A rooted tree is a spanning tree of the multigraph without directions.
-/

namespace Published2.DirectedMultigraph.Tests

open Finset Matrix

variable {V E R : Type*} [DecidableEq V] [CommRing R] (s t : E → V)

section Incidence

variable {s t}

/-- An edge that is no loop has the incidence number `1` at its initial point. -/
theorem incidence_source {e : E} (he : s e ≠ t e) : incidence R s t (s e) e = 1 := by
  simp [incidence, he.symm]

/-- An edge that is no loop has the incidence number `-1` at its terminal point. -/
theorem incidence_target {e : E} (he : s e ≠ t e) : incidence R s t (t e) e = -1 := by
  simp [incidence, he]

/-- An edge has the incidence number `0` at the vertices that it does not meet. -/
theorem incidence_of_ne {v : V} {e : E} (hs : s e ≠ v) (ht : t e ≠ v) :
    incidence R s t v e = 0 := by
  simp [incidence, hs, ht]

/-- The incidence numbers of a loop vanish. -/
theorem incidence_loop (v : V) {e : E} (he : s e = t e) : incidence R s t v e = 0 := by
  simp [incidence, he]

variable (s t) in
/-- The incidence numbers of an edge add up to zero. -/
theorem sum_incidence [Fintype V] (e : E) : ∑ v, incidence R s t v e = 0 := by
  simp [incidence]

variable (s t) in
/-- Reversing all edges changes the sign of the incidence matrix. -/
theorem incidence_swap : incidence R t s = -incidence R s t := by
  ext v e
  simp [incidence]

/-- For a simple graph with an orientation of its edges, the squares of the entries of the incidence
matrix are the entries of Mathlib's incidence matrix, which has no signs. -/
theorem incidence_sq {G : SimpleGraph V} [DecidableRel G.Adj] {s t : G.edgeSet → V}
    (h : ∀ e, s(s e, t e) = e.1) (v : V) (e : G.edgeSet) :
    incidence R s t v e ^ 2 = G.incMatrix R v e := by
  have hv : v ∈ e.1 ↔ v = s e ∨ v = t e := by rw [← h e, Sym2.mem_iff]
  have hne : s e ≠ t e := fun he => G.not_isDiag_of_mem_edgeSet e.2 (h e ▸ he)
  rw [SimpleGraph.incMatrix_apply']
  by_cases hs : s e = v
  · have ht : t e ≠ v := fun ht => hne (hs.trans ht.symm)
    simp [incidence, hs, ht, SimpleGraph.incidenceSet, hv]
  · by_cases ht : t e = v
    · simp [incidence, hs, ht, SimpleGraph.incidenceSet, hv]
    · simp [incidence, hs, ht, SimpleGraph.incidenceSet, hv, Ne.symm hs, Ne.symm ht]

end Incidence

section Laplacian

variable [Fintype E] (w : E → R)

/-- For weights `1` the Laplacian matrix is `D Dᵗ`, where `D` is the incidence matrix. -/
theorem laplacian_one : laplacian s t (1 : E → R) = incidence R s t * (incidence R s t)ᵀ := by
  ext i j
  simp [laplacian, Matrix.mul_apply]

/-- The entry of the Laplacian matrix at two distinct vertices is minus the weight of the edges that
join them, in either direction. -/
theorem laplacian_of_ne {i j : V} (h : i ≠ j) :
    laplacian s t w i j = -∑ e with s(s e, t e) = s(i, j), w e := by
  rw [sum_filter, ← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hs : s e = i <;> by_cases ht : t e = j <;> by_cases hs' : s e = j <;>
    by_cases ht' : t e = i <;> simp_all [incidence]

/-- The diagonal entry of the Laplacian matrix at a vertex is the weight of the edges that join it
to other vertices. -/
theorem laplacian_self (i : V) :
    laplacian s t w i i = ∑ e with i ∈ s(s e, t e) ∧ s e ≠ t e, w e := by
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases hs : s e = i <;> by_cases ht : t e = i <;> simp_all [incidence, eq_comm]

/-- For a multigraph without loops, and weights `1`, the diagonal entries of the Laplacian matrix
are the degrees of the vertices, and its entry at two distinct vertices is minus the number of edges
between them. -/
theorem laplacian_one_apply (h : ∀ e, s e ≠ t e) (i j : V) :
    laplacian s t (1 : E → R) i j =
      if i = j then (#{e | i ∈ s(s e, t e)} : R) else -(#{e | s(s e, t e) = s(i, j)} : R) := by
  split_ifs with hij
  · subst hij
    simp [laplacian_self, h]
  · simp [laplacian_of_ne _ _ _ hij]

/-- For a simple graph with an orientation of its edges, and weights `1`, the Laplacian matrix is
the one of Mathlib. -/
theorem laplacian_simpleGraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s t : G.edgeSet → V} (h : ∀ e, s(s e, t e) = e.1) :
    laplacian s t (1 : G.edgeSet → R) = G.lapMatrix R := by
  have hne : ∀ e, s e ≠ t e := fun e he => G.not_isDiag_of_mem_edgeSet e.2 (h e ▸ he)
  ext i j
  rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hi : ({e | i ∈ e.1} : Finset G.edgeSet).map (.subtype _) = G.incidenceFinset i := by
      ext e
      simp [SimpleGraph.incidenceSet, and_comm]
    rw [laplacian_self, diagonal_apply_eq, ← SimpleGraph.card_incidenceFinset_eq_degree, ← hi]
    simp [h, hne]
  · rw [laplacian_of_ne _ _ _ hij, diagonal_apply_ne _ hij, zero_sub]
    by_cases ha : G.Adj i j
    · have hi : ({e | e.1 = s(i, j)} : Finset G.edgeSet) = {⟨s(i, j), ha⟩} := by
        ext e
        simp [Subtype.ext_iff]
      simp [h, hi, ha]
    · have hi : ({e | e.1 = s(i, j)} : Finset G.edgeSet) = ∅ :=
        filter_eq_empty_iff.2 fun e _ he => ha (he ▸ e.2 : s(i, j) ∈ G.edgeSet)
      simp [h, hi, ha]

/-- The Laplacian matrix is the sum of those of the directed multigraph and of its reversal. -/
theorem laplacian_eq_add :
    laplacian s t w = directedLaplacian s t w + directedLaplacian t s w := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [laplacian_self, Matrix.add_apply]
    simp only [directedLaplacian, of_apply, if_true, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases hs : s e = i <;> by_cases ht : t e = i <;> simp_all [eq_comm]
  · rw [laplacian_of_ne _ _ _ hij, Matrix.add_apply]
    simp only [directedLaplacian, of_apply, if_neg hij, sum_filter, ← neg_add, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun e _ => ?_)
    by_cases hs : s e = i <;> by_cases ht : t e = j <;> by_cases hs' : s e = j <;>
      by_cases ht' : t e = i <;> simp_all

/-- For weights `1` the entry of the Laplacian matrix of a directed multigraph at two distinct
vertices `i` and `j` is minus the number of edges from `i` to `j`. -/
theorem directedLaplacian_one_of_ne {i j : V} (h : i ≠ j) :
    directedLaplacian s t (1 : E → R) i j = -(#{e | s e = i ∧ t e = j} : R) := by
  simp [directedLaplacian, h]

/-- An entry of the Laplacian matrix of a directed multigraph, as a sum over the edges that end at
its second index. -/
theorem directedLaplacian_eq_sum (i j : V) :
    directedLaplacian s t w i j =
      ∑ e with t e = j, w e * ((if i = j then 1 else 0) - (if s e = i then 1 else 0)) := by
  by_cases hij : i = j
  · subst hij
    simp only [directedLaplacian, of_apply, if_true, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hs : s e = i <;> by_cases ht : t e = i <;> simp [hs, ht]
  · simp only [directedLaplacian, of_apply, if_neg hij, sum_filter, ← sum_neg_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases hs : s e = i <;> by_cases ht : t e = j <;> simp [hs, ht]

/-- The columns of the Laplacian matrix of a directed multigraph add up to zero. -/
theorem sum_directedLaplacian [Fintype V] (j : V) : ∑ i, directedLaplacian s t w i j = 0 := by
  simp only [directedLaplacian_eq_sum]
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  simp [← mul_sum]

end Laplacian

section ParentMap

variable {r : V} (p : {v // v ≠ r} → V)

/-- The parent map `p` of the vertices other than `r`, extended by `r ↦ r`. -/
def parent (v : V) : V :=
  if h : v ≠ r then p ⟨v, h⟩ else r

/-- A path from `r` to `v` along the edges from the parents to their children exists exactly when
the ancestors of `v` come to `r`. -/
theorem reflTransGen_iff (v : V) :
    Relation.ReflTransGen (fun a b => ∃ j, p j = a ∧ j.1 = b) r v ↔ ∃ n, (parent p)^[n] v = r := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail b c _ h ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨j, rfl, rfl⟩ := h
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, parent, dif_pos j.2, hn]⟩
  · rintro ⟨n, hn⟩
    induction n generalizing v with
    | zero =>
      obtain rfl : v = r := hn
      exact .refl
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hn
      by_cases hv : v = r
      · rw [hv]
      · refine (ih _ hn).tail ⟨⟨v, hv⟩, ?_, rfl⟩
        rw [parent, dif_pos hv]

variable (R) in
/-- The matrix whose row at `j` has the entry `1` at `j` and the entry `-1` at the parent of `j`. -/
def parentMatrix : Matrix {v // v ≠ r} {v // v ≠ r} R :=
  .of fun j i => (if i = j then 1 else 0) - (if p j = i then 1 else 0)

/-- If `r` is an ancestor of every vertex, then the matrix of the parent map has determinant one. -/
theorem det_parentMatrix_of_forall [Fintype V] (h : ∀ v, ∃ n, (parent p)^[n] v = r) :
    (parentMatrix R p).det = 1 := by
  classical
  let d : V → ℕ := fun v => Nat.find (h v)
  have hd : ∀ j : {v // v ≠ r}, d (p j) < d j := fun j => by
    have h1 : (parent p)^[d j] j = r := Nat.find_spec (h j)
    obtain ⟨n, hn⟩ : ∃ n, d j = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => j.2 (by
      rwa [h0] at h1)
    rw [hn, Function.iterate_succ_apply, parent, dif_pos j.2] at h1
    exact hn ▸ Nat.lt_succ_of_le (Nat.find_min' (h (p j)) h1)
  have hb : BlockTriangular (parentMatrix R p) fun j => OrderDual.toDual (d j) := fun j i hij => by
    have h1 : i ≠ j := fun h => by simp [h] at hij
    have h2 : p j ≠ i := fun h => by
      have := hd j
      rw [h] at this
      exact absurd hij (not_lt_of_gt this)
    simp [parentMatrix, h1, h2]
  rw [hb.det]
  refine prod_eq_one fun a _ => ?_
  convert det_one (n := {j : {v // v ≠ r} // OrderDual.toDual (d j) = a}) using 2
  ext j i
  have h2 : p j ≠ i := fun h => by
    have h3 := hd j
    rw [h, OrderDual.toDual.injective (i.2.trans j.2.symm)] at h3
    exact h3.false
  have h3 : (toSquareBlock (parentMatrix R p) (fun j => OrderDual.toDual (d j)) a) j i =
      if i.1 = j.1 then 1 else 0 := by simp [toSquareBlock_def, parentMatrix, h2]
  rw [h3, one_apply]
  exact if_congr (Subtype.ext_iff.symm.trans eq_comm) rfl rfl

/-- If `r` is not an ancestor of every vertex, then the matrix of the parent map has determinant
zero. -/
theorem det_parentMatrix_of_not [Fintype V] (h : ¬ ∀ v, ∃ n, (parent p)^[n] v = r) :
    (parentMatrix R p).det = 0 := by
  classical
  obtain ⟨v, hv⟩ := not_forall.1 h
  let x : V → R := fun v => if ∃ n, (parent p)^[n] v = r then 0 else 1
  have hr : x r = 0 := if_pos ⟨0, rfl⟩
  have hp : ∀ j : {v // v ≠ r}, x (p j) = x j := fun j => by
    have h1 : (∃ n, (parent p)^[n] (p j) = r) ↔ ∃ n, (parent p)^[n] j = r := by
      have h2 : ∀ n, (parent p)^[n] (p j) = (parent p)^[n + 1] j := fun n => by
        rw [Function.iterate_succ_apply, parent, dif_pos j.2]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n + 1, (h2 n).symm.trans hn⟩
      · rintro ⟨n, hn⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => j.2 (by
          rwa [h0] at hn)
        exact ⟨m, (h2 m).trans hn⟩
    simp only [x, h1]
  have h0 : parentMatrix R p *ᵥ (fun j => x j) = 0 := by
    ext j
    have h1 : ∑ i : {v // v ≠ r}, (if p j = i then x i else 0) = x (p j) := by
      by_cases hj : p j = r
      · rw [hj, hr]
        exact sum_eq_zero fun i _ => if_neg i.2.symm
      · rw [Fintype.sum_eq_single ⟨p j, hj⟩ fun i hi => if_neg fun h => hi (Subtype.ext h.symm)]
        exact if_pos rfl
    simp only [mulVec, dotProduct, parentMatrix, of_apply, sub_mul, ite_mul, one_mul, zero_mul,
      sum_sub_distrib, h1, hp]
    simp
  have h1 := congrArg (fun y => (parentMatrix R p).adjugate *ᵥ y) h0
  simp only [mulVec_mulVec, adjugate_mul, mulVec_zero, smul_mulVec, one_mulVec] at h1
  have h2 : v ≠ r := fun h => hv ⟨0, h⟩
  simpa [x, hv] using congrFun h1 ⟨v, h2⟩

end ParentMap

section MatrixTree

variable [Fintype V] {s t}

omit [DecidableEq V] in
/-- Every vertex of a rooted tree but the root is the terminal point of an edge of the tree. -/
theorem exists_edge {r : V} {T : Finset E} (h : IsRootedTree s t r T) {v : V}
    (hv : v ≠ r) : ∃ e ∈ T, t e = v := by
  obtain h0 | ⟨a, -, e, he, -, hb⟩ := (h.2 v).cases_tail
  · exact absurd h0 hv
  · exact ⟨e, he, hb⟩

/-- Edges `φ j` ending at the vertices `j ≠ r`, one for each, form a rooted tree with the root `r`
exactly when `r` is an ancestor of every vertex. -/
theorem isRootedTree_image_iff [DecidableEq E] {r : V} {φ : {v // v ≠ r} → E}
    (hφ : ∀ j, t (φ j) = j) :
    IsRootedTree s t r (univ.image φ) ↔ ∀ v, ∃ n, (parent fun j => s (φ j))^[n] v = r := by
  have hinj : Function.Injective φ := fun i j h => Subtype.ext (by rw [← hφ, ← hφ, h])
  have hcard : (univ.image φ).card + 1 = Fintype.card V := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨r⟩)
  have hrel : (fun a b => ∃ e ∈ univ.image φ, s e = a ∧ t e = b) =
      fun a b => ∃ j, s (φ j) = a ∧ j.1 = b := by
    ext a b
    simp [hφ]
  simp only [IsRootedTree, hcard, true_and, hrel, reflTransGen_iff]

variable (s t) in
/-- The **matrix-tree theorem**: the principal minor of the Laplacian matrix of a directed
multigraph at the vertex `r` is the sum of the weights of the rooted trees with the root `r`, where
the weight of a tree is the product of the weights of its edges. -/
theorem det_directedLaplacian [Fintype E] (w : E → R) (r : V)
    [DecidablePred (IsRootedTree s t r)] :
    ((directedLaplacian s t w).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
      ∑ T with IsRootedTree s t r T, ∏ e ∈ T, w e := by
  classical
  let u : {v // v ≠ r} → E → {v // v ≠ r} → R := fun j e i =>
    (if i = j then 1 else 0) - (if s e = i then 1 else 0)
  let F : {v // v ≠ r} → Finset E := fun j => {e | t e = j}
  have hM : ((directedLaplacian s t w).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val)ᵀ =
      fun j => ∑ e ∈ F j, w e • u j e := by
    ext j i
    rw [Finset.sum_apply]
    refine (directedLaplacian_eq_sum s t w i j).trans (sum_congr rfl fun e _ => ?_)
    simp [u, Subtype.ext_iff]
  rw [← det_transpose, hM]
  have h1 : (det fun j => ∑ e ∈ F j, w e • u j e) =
      ∑ φ ∈ Fintype.piFinset F, (∏ j, w (φ j)) * (parentMatrix R fun j => s (φ j)).det := by
    refine ((detRowAlternating (R := R) (n := {v // v ≠ r})).toMultilinearMap.map_sum_finset
      (fun j e => w e • u j e) F).trans (sum_congr rfl fun φ _ => ?_)
    exact (detRowAlternating (R := R) (n := {v // v ≠ r})).toMultilinearMap.map_smul_univ
      (fun j => w (φ j)) fun j => u j (φ j)
  rw [h1, ← sum_filter_add_sum_filter_not _ fun φ => IsRootedTree s t r (univ.image φ)]
  have hF : ∀ φ ∈ Fintype.piFinset F, ∀ j, t (φ j) = j := fun φ hφ j =>
    (mem_filter.1 (Fintype.mem_piFinset.1 hφ j)).2
  rw [sum_eq_zero (s := filter (fun φ => ¬ IsRootedTree s t r (univ.image φ)) _), add_zero]
  · refine sum_bij (fun φ _ => univ.image φ) (fun φ hφ => ?_) (fun φ hφ ψ hψ h => ?_)
      (fun T hT => ?_) fun φ hφ => ?_
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hφ).2⟩
    · ext j
      obtain ⟨k, -, hk⟩ := mem_image.1 (h ▸ mem_image_of_mem φ (mem_univ j))
      have : k = j := Subtype.ext (by
        rw [← hF ψ (mem_filter.1 hψ).1 k, hk, hF φ (mem_filter.1 hφ).1 j])
      rw [← hk, this]
    · have hT' := (mem_filter.1 hT).2
      choose φ hφ hφ' using fun j : {v // v ≠ r} => exists_edge hT' j.2
      have hinj : Function.Injective φ := fun i j h => Subtype.ext (by rw [← hφ', ← hφ', h])
      have himg : univ.image φ = T := by
        refine eq_of_subset_of_card_le (image_subset_iff.2 fun j _ => hφ j) ?_
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq, ← hT'.1]
        exact le_rfl
      exact ⟨φ, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨mem_univ _, hφ' j⟩,
        himg ▸ hT'⟩, himg⟩
    · have hφ' := mem_filter.1 hφ
      rw [det_parentMatrix_of_forall _ ((isRootedTree_image_iff (hF φ hφ'.1)).1 hφ'.2), mul_one]
      refine (prod_image fun i _ j _ h => Subtype.ext ?_).symm
      rw [← hF φ hφ'.1, ← hF φ hφ'.1, h]
  · intro φ hφ
    have hφ' := mem_filter.1 hφ
    rw [det_parentMatrix_of_not _ fun h => hφ'.2 ((isRootedTree_image_iff (hF φ hφ'.1)).2 h),
      mul_zero]

variable (s t) in
/-- For weights `1` the principal minor at the vertex `r` is the number of rooted trees with the
root `r`. -/
theorem det_directedLaplacian_one [Fintype E] (r : V) [DecidablePred (IsRootedTree s t r)] :
    ((directedLaplacian s t (1 : E → ℤ)).submatrix (Subtype.val : {v // v ≠ r} → V)
      Subtype.val).det = (univ.filter (IsRootedTree s t r)).card := by
  simp [det_directedLaplacian]

end MatrixTree

section SpanningTree

/-- The multigraph that forgets the directions of the edges. -/
def underlying (s t : E → V) : Graph V E where
  vertexSet := Set.univ
  IsLink e x y := s e = x ∧ t e = y ∨ s e = y ∧ t e = x
  isLink_symm _ _ := ⟨fun _ _ h => h.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2]
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

variable [Fintype V] {s t}

/-- No edge of a rooted tree ends at the root, and no two edges have the same terminal point. -/
theorem injOn_target {r : V} {T : Finset E} (h : IsRootedTree s t r T) :
    (∀ e ∈ T, t e ≠ r) ∧ Set.InjOn t T := by
  have hsub : univ.erase r ⊆ T.image t := fun v hv => by
    obtain ⟨e, he, hev⟩ := exists_edge h (ne_of_mem_erase hv)
    exact hev ▸ mem_image_of_mem t he
  have hcard : T.card = (univ.erase r).card := by
    rw [card_erase_of_mem (mem_univ r), card_univ, ← h.1, Nat.add_sub_cancel]
  have himg : univ.erase r = T.image t :=
    eq_of_subset_of_card_le hsub (hcard ▸ card_image_le)
  refine ⟨fun e he => ne_of_mem_erase (himg ▸ mem_image_of_mem t he), card_image_iff.1 ?_⟩
  rw [← himg, hcard]

/-- A rooted tree is a spanning tree of the multigraph without directions. -/
theorem isSpanningTree_of_isRootedTree {r : V} {T : Finset E} (h : IsRootedTree s t r T) :
    ((underlying s t).restrict T).IsSpanningTree (underlying s t) := by
  obtain ⟨hr, hinj⟩ := injOn_target h
  have hadj : ∀ a b, (∃ e ∈ T, s e = a ∧ t e = b) → ((underlying s t).restrict T).Adj a b :=
    fun a b ⟨e, he, ha, hb⟩ => ⟨e, he, Or.inl ⟨ha, hb⟩⟩
  have hreach : ∀ v, Relation.ReflTransGen ((underlying s t).restrict T).Adj r v := fun v =>
    Relation.ReflTransGen.mono hadj _ _ (h.2 v)
  refine ⟨⟨Graph.restrict_le, rfl⟩, ⟨⟨r, trivial⟩, fun x _ y _ => ⟨trivial, ?_⟩⟩, fun e he => ?_⟩
  · have : Std.Symm ((underlying s t).restrict T).Adj := ⟨fun _ _ h => h.symm⟩
    exact (Relation.ReflTransGen.stdSymm.symm _ _ (hreach x)).trans (hreach y)
  · have heT : e ∈ T := he.2
    let S : Set V := {v | Relation.ReflTransGen (fun a b => ∃ f ∈ T, f ≠ e ∧ s f = a ∧ t f = b) r v}
    have hS : ∀ f ∈ T, f ≠ e → (s f ∈ S ↔ t f ∈ S) := fun f hf hfe => by
      constructor
      · exact fun hs => hs.tail ⟨f, hf, hfe, rfl, rfl⟩
      · intro ht
        obtain h0 | ⟨a, ha, g, hg, -, hga, hgf⟩ := Relation.ReflTransGen.cases_tail ht
        · exact absurd h0 (hr f hf)
        · rwa [← hinj hg hf hgf, hga]
    have hte : t e ∉ S := fun ht => by
      obtain h0 | ⟨a, ha, g, hg, hge, hga, hgf⟩ := Relation.ReflTransGen.cases_tail ht
      · exact hr e heT h0
      · exact hge (hinj hg heT hgf)
    have hse : s e ∈ S := by
      by_contra hse
      have key : ∀ v, v ∈ S := fun v => by
        have hv := h.2 v
        induction hv with
        | refl => exact .refl
        | @tail b c _ hbc ih =>
          obtain ⟨f, hf, rfl, rfl⟩ := hbc
          by_cases hfe : f = e
          · exact absurd (hfe ▸ ih) hse
          · exact (hS f hf hfe).1 ih
      exact hse (key _)
    refine ⟨s e, t e, ⟨heT, Or.inl ⟨rfl, rfl⟩⟩, fun hreach => hte ?_⟩
    have hcl : ∀ v, Relation.ReflTransGen
        (((underlying s t).restrict T).deleteEdges {e}).Adj (s e) v → v ∈ S := fun v hv => by
      induction hv with
      | refl => exact hse
      | @tail b c _ hbc ih =>
        obtain ⟨f, hf⟩ := hbc
        rw [Graph.deleteEdges_isLink] at hf
        obtain ⟨⟨hfT, hf⟩, hfe⟩ := hf
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hf
        · exact (hS f hfT hfe).1 ih
        · exact (hS f hfT hfe).2 ih
    exact hcl _ hreach.2

/-- In the triangle with the edges `0 → 1`, `1 → 2` and `2 → 0` the first two edges form a rooted
tree with the root `0`. -/
theorem isRootedTree_triangle :
    IsRootedTree (fun e : Fin 3 => e) (fun e => e + 1) 0 ({0, 1} : Finset (Fin 3)) := by
  have h1 : Relation.ReflTransGen (fun a b : Fin 3 => ∃ e ∈ ({0, 1} : Finset (Fin 3)),
      e = a ∧ e + 1 = b) 0 1 := .single ⟨0, by decide⟩
  refine ⟨rfl, fun v => ?_⟩
  match v with
  | 0 => exact .refl
  | 1 => exact h1
  | 2 => exact h1.tail ⟨1, by decide⟩

/-- The same two edges do not form a rooted tree with the root `1`. -/
theorem not_isRootedTree_triangle :
    ¬ IsRootedTree (fun e : Fin 3 => e) (fun e => e + 1) 1 ({0, 1} : Finset (Fin 3)) := fun h =>
  (injOn_target h).1 0 (by decide) rfl

end SpanningTree

end Published2.DirectedMultigraph.Tests
