/-
Tests of the weighted Laplacian of a directed graph.
-/
import Canon.Lemmas.Combinatorics.MatrixTree
import Canon.Published3.Graph.WeightedLaplacian
import Canon.Published3.LinkDiagram.GoeritzMatrix
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Tests of the weighted Laplacian

* The matrix-tree theorem: a principal minor is the sum of the weights of the rooted trees.
* For three vertices a minor is written out, and for a single edge the whole matrix.
* The columns have sum zero.
* For a simple graph it is the Laplacian matrix of Mathlib, and for the white regions of a link
  diagram it is the matrix behind the Goeritz matrix.
-/

namespace Published3

namespace WeightedLaplacianSanity

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- A parent for every vertex other than `r` gives a tree with the root `r`: from parent to parent
one comes from every vertex to `r`. -/
def IsRootedTree (r : V) (φ : {v // v ≠ r} → V) : Prop :=
  ∀ v : V, ∃ k, (fun u => if h : u ≠ r then φ ⟨u, h⟩ else r)^[k] v = r

omit [Fintype V] in
theorem next_eq (r : V) (φ : {v // v ≠ r} → V) :
    MatrixTree.next (Prod.fst : V × V → V) Prod.snd r (fun u => ((u : V), φ u)) =
      fun u => if h : u ≠ r then φ ⟨u, h⟩ else r := by
  funext v
  unfold MatrixTree.next
  by_cases h : v ≠ r
  · rw [dif_pos h]
    simp only [dif_pos h]
    by_cases he : φ ⟨v, h⟩ = v
    · simp [MatrixTree.inc, he]
    · simp [MatrixTree.inc, MatrixTree.other, he]
  · simp only [dif_neg h]
    exact not_not.1 h

theorem entry_eq [CommRing R] (a : Matrix V V R) (u v : V) :
    weightedLaplacian a v u =
      ∑ k, a k u * ((if u = v then 1 else 0) - if k = v then 1 else 0) := by
  rcases eq_or_ne v u with rfl | h
  · simp [weightedLaplacian, mul_sub, Finset.sum_erase_eq_sub]
  · simp [weightedLaplacian, h, h.symm]

open scoped Classical in
/-- **The matrix-tree theorem**: the principal minor of a vertex `r` is the sum, over the trees
with the root `r`, of the products of the weights of their edges, which run from parent to
child. -/
theorem det_submatrix [CommRing R] (a : Matrix V V R) (r : V) :
    ((weightedLaplacian a).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
      ∑ φ : {v // v ≠ r} → V with IsRootedTree r φ, ∏ v, a (φ v) v := by
  have h1 : ((weightedLaplacian a).submatrix
      (Subtype.val : {v // v ≠ r} → V) Subtype.val).transpose =
      fun u : {v // v ≠ r} => ∑ k, a k u • fun v : {v // v ≠ r} =>
        ((if (u : V) = (v : V) then (1 : R) else 0) - if k = (v : V) then 1 else 0) := by
    ext u v
    simpa [Finset.sum_apply] using entry_eq a u v
  rw [← Matrix.det_transpose, h1]
  change Matrix.detRowAlternating.toMultilinearMap _ = _
  rw [MultilinearMap.map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  have h2 : (Int.castRingHom R).mapMatrix (MatrixTree.choiceMatrix (Prod.fst : V × V → V)
      Prod.snd r fun u => ((u : V), φ u)) =
      fun (u v : {v // v ≠ r}) => ((if (u : V) = (v : V) then (1 : R) else 0) -
        if φ u = (v : V) then 1 else 0) := by
    ext u v
    by_cases h : φ u = u
    · simp [MatrixTree.choiceMatrix, MatrixTree.inc, h]
    · simp [MatrixTree.choiceMatrix, MatrixTree.inc, h]
  have h3 := RingHom.map_det (Int.castRingHom R) (MatrixTree.choiceMatrix
    (Prod.fst : V × V → V) Prod.snd r fun u => ((u : V), φ u))
  rw [h2] at h3
  refine (congrArg ((∏ u : {v // v ≠ r}, a (φ u) u) * ·) h3.symm).trans ?_
  split_ifs with h
  · rw [MatrixTree.det_choiceMatrix_of_reaches fun u => by
      unfold MatrixTree.Reaches
      rw [next_eq]
      exact h u, map_one, mul_one]
  · obtain ⟨u₀, h₀⟩ := not_forall.1 h
    have hu : u₀ ≠ r := fun hr => h₀ ⟨0, hr⟩
    rw [MatrixTree.det_choiceMatrix_of_not_reaches (u₀ := ⟨u₀, hu⟩) fun h' => by
      unfold MatrixTree.Reaches at h'
      rw [next_eq] at h'
      exact h₀ h', map_zero, mul_zero]

/-- Three vertices: the trees with the root `0` are the two edges from `0`, and the two paths. -/
theorem three [CommRing R] (a : Matrix (Fin 3) (Fin 3) R) :
    ((weightedLaplacian a).submatrix ![1, 2] ![1, 2]).det =
      a 0 1 * a 0 2 + a 0 1 * a 1 2 + a 0 2 * a 2 1 := by
  rw [Matrix.det_fin_two]
  simp [weightedLaplacian, Fin.sum_univ_three]
  ring

/-- A single edge, from `0` to `1`. -/
theorem single_edge :
    weightedLaplacian !![0, 1; 0, 0] = (!![0, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide

/-- The columns have sum zero. -/
theorem sum_column [AddCommGroup R] (a : Matrix V V R) (j : V) :
    ∑ i, weightedLaplacian a i j = 0 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have : ∑ i ∈ Finset.univ.erase j, weightedLaplacian a i j =
      ∑ i ∈ Finset.univ.erase j, -a i j :=
    Finset.sum_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
  rw [this]
  simp [weightedLaplacian]

/-- For a simple graph it is the Laplacian matrix. -/
theorem eq_lapMatrix [Ring R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedLaplacian (G.adjMatrix R) = G.lapMatrix R := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · have h : {x ∈ Finset.univ.erase i | G.Adj x i} = G.neighborFinset i := by
      ext x
      simpa [G.adj_comm x i] using fun h : G.Adj i x => h.ne'
    simp [weightedLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]
  · simp [weightedLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h]

/-- The matrix of the white regions of a coloured link diagram. -/
theorem eq_unreducedGoeritzMatrix (D : Diagram.PD)
    (χ : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ}) :
    weightedLaplacian (fun r s => LinkDiagram.sharedIncidence D χ r.1 s.1) =
      LinkDiagram.unreducedGoeritzMatrix D χ := by
  ext r s
  simp only [weightedLaplacian, LinkDiagram.unreducedGoeritzMatrix, Matrix.of_apply,
    Finset.filter_ne', LinkDiagram.sharedIncidence, and_comm]

end WeightedLaplacianSanity

end Published3
