/-
Tests for the triangulation of a product of simplicial complexes.
-/
import Canon.Published2.OrderComplex.Sanity
import Canon.Published2.Prism.Basic
import Canon.Published2.ProductTriangulation
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith

/-!
# Tests for the triangulation of a product

* Every point of the product of two complexes lies inside exactly one simplex.
* For two simplices: the order complex of a grid, and the simplicial set `Δ[p] ⊗ Δ[q]`.
* The square, and the triangulated prism.
-/

namespace Published2.ProductTriangulationSanity

open Finset

section Triangulation

/-! ### The simplices fill the product without overlap

A point of a complex is given by its barycentric coordinates, which are weights on the vertices of
a simplex.  The point over two points `x` and `y` has for the weight of `(i, j)` the length of the
common part of two intervals: the `i`-th interval when the unit interval is cut into pieces of the
lengths `x`, and the `j`-th interval when it is cut into pieces of the lengths `y`. -/

/-- The sum of the first `n` entries of `x`. -/
def partialSum {p : ℕ} (x : Fin p → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin p with i.1 < n, x i

theorem partialSum_succ {p : ℕ} (x : Fin p → ℝ) (i : Fin p) :
    partialSum x (i + 1) = partialSum x i + x i := by
  have : (univ.filter fun k : Fin p => k.1 < i.1 + 1) =
      insert i (univ.filter fun k : Fin p => k.1 < i.1) := by
    ext k
    simp [Fin.ext_iff, le_iff_lt_or_eq, or_comm]
  unfold partialSum
  rw [this, sum_insert (by simp), add_comm]

theorem partialSum_zero {p : ℕ} (x : Fin p → ℝ) : partialSum x 0 = 0 := by
  simp [partialSum]

theorem partialSum_self {p : ℕ} (x : Fin p → ℝ) : partialSum x p = ∑ i, x i := by
  simp [partialSum]

theorem partialSum_mono {p : ℕ} {x : Fin p → ℝ} (hx : ∀ i, 0 ≤ x i) : Monotone (partialSum x) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg
    (fun _ hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.trans_le h⟩) fun i _ _ => hx i

/-- The length of the common part of the intervals `[a, b]` and `[c, d]`. -/
def overlap (a b c d : ℝ) : ℝ :=
  max a (min b d) - max a (min b c)

theorem overlap_comm {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) :
    overlap a b c d = overlap c d a b := by
  simp only [overlap, max_def, min_def]
  split_ifs <;> linarith

theorem overlap_nonneg {a b c d : ℝ} (h : c ≤ d) : 0 ≤ overlap a b c d :=
  sub_nonneg.2 (max_le_max le_rfl (min_le_min le_rfl h))

theorem lt_of_overlap {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (h : overlap a b c d ≠ 0) :
    c < b ∧ a < d := by
  by_contra h3
  apply h
  simp only [overlap, max_def, min_def]
  split_ifs <;> grind

theorem sum_overlap {q : ℕ} {y : Fin q → ℝ} (hy : y ∈ stdSimplex ℝ (Fin q)) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    ∑ j : Fin q, overlap a b (partialSum y j) (partialSum y (j + 1)) = b - a := by
  rw [Fin.sum_univ_eq_sum_range (fun n => overlap a b (partialSum y n) (partialSum y (n + 1)))]
  simp only [overlap]
  rw [sum_range_sub (fun n => max a (min b (partialSum y n))), partialSum_zero, partialSum_self,
    hy.2, min_eq_left hb, max_eq_right hab, min_eq_right (ha.trans hab), max_eq_left ha]

/-- Weights on a chain are determined by their sums over the rows and the columns. -/
theorem weights_unique {α β : Type*} [LinearOrder α] [LinearOrder β] [Fintype α] [Fintype β]
    {w w' : α × β → ℝ} (h0 : ∀ z, 0 ≤ w z) (h0' : ∀ z, 0 ≤ w' z)
    (hc : IsChain (· ≤ ·) {z | w z ≠ 0}) (hc' : IsChain (· ≤ ·) {z | w' z ≠ 0})
    (h1 : ∀ i, ∑ j, w (i, j) = ∑ j, w' (i, j)) (h2 : ∀ j, ∑ i, w (i, j) = ∑ i, w' (i, j)) :
    w = w' := by
  classical
  have key : ∀ v : α × β → ℝ, (∀ z, 0 ≤ v z) → IsChain (· ≤ ·) {z | v z ≠ 0} → ∀ i j,
      ∑ z with z ≤ (i, j), v z =
        min (∑ a with a ≤ i, ∑ b, v (a, b)) (∑ b with b ≤ j, ∑ a, v (a, b)) := by
    intro v hv hvc i j
    have e1 : ∑ a with a ≤ i, ∑ b, v (a, b) = ∑ z with z ≤ (i, j), v z +
        ∑ z : α × β with z.1 ≤ i ∧ ¬ z.2 ≤ j, v z := by
      simp only [sum_filter, Fintype.sum_prod_type, ← sum_add_distrib, Prod.mk_le_mk]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a ≤ i <;> simp only [ha, true_and, false_and, if_true, if_false, add_zero,
        sum_const_zero]
      exact sum_congr rfl fun b _ => by by_cases hb : b ≤ j <;> simp [hb]
    have e2 : ∑ b with b ≤ j, ∑ a, v (a, b) = ∑ z with z ≤ (i, j), v z +
        ∑ z : α × β with ¬ z.1 ≤ i ∧ z.2 ≤ j, v z := by
      simp only [sum_filter, Fintype.sum_prod_type_right, ← sum_add_distrib, Prod.mk_le_mk]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : b ≤ j <;> simp only [hb, and_true, and_false, if_true, if_false, add_zero,
        sum_const_zero]
      exact sum_congr rfl fun a _ => by by_cases ha : a ≤ i <;> simp [ha]
    have h3 : (∑ z : α × β with z.1 ≤ i ∧ ¬ z.2 ≤ j, v z) = 0 ∨
        (∑ z : α × β with ¬ z.1 ≤ i ∧ z.2 ≤ j, v z) = 0 := by
      by_contra h
      obtain ⟨h4, h5⟩ := not_or.1 h
      obtain ⟨z, hz, hz'⟩ := exists_ne_zero_of_sum_ne_zero h4
      obtain ⟨u, hu, hu'⟩ := exists_ne_zero_of_sum_ne_zero h5
      simp only [mem_filter, mem_univ, true_and] at hz hu
      rcases hvc.total hz' hu' with h6 | h6
      · exact hz.2 (h6.2.trans hu.2)
      · exact hu.1 (h6.1.trans hz.1)
    rw [e1, e2, min_add_add_left]
    rcases h3 with h3 | h3 <;> rw [h3]
    · rw [min_eq_left (sum_nonneg fun z _ => hv z), add_zero]
    · rw [min_eq_right (sum_nonneg fun z _ => hv z), add_zero]
  funext z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    have h3 : ∑ u with u ≤ z, w u = ∑ u with u ≤ z, w' u := by
      rw [key w h0 hc z.1 z.2, key w' h0' hc' z.1 z.2]
      simp only [h1, h2]
    have h4 : (univ.filter fun u : α × β => u ≤ z) = insert z (univ.filter fun u => u < z) := by
      ext u
      simp [le_iff_lt_or_eq, or_comm]
    rw [h4, sum_insert (by simp), sum_insert (by simp),
      sum_congr rfl fun u hu => ih u (mem_filter.1 hu).2] at h3
    exact add_right_cancel h3

/-- The support of nonnegative weights on pairs projects onto the supports of their sums over the
rows and the columns. -/
theorem image_support {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β] {w : α × β → ℝ}
    (h0 : ∀ z, 0 ≤ w z) {x : α → ℝ} (h : ∀ i, ∑ j, w (i, j) = x i) :
    (univ.filter fun z => w z ≠ 0).image Prod.fst = univ.filter fun i => x i ≠ 0 := by
  ext i
  simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists, exists_and_right,
    exists_eq_right, ← h, ne_eq, sum_eq_zero_iff_of_nonneg fun j _ => h0 (i, j), not_forall]
  simp

/-- Property. The complex triangulates the product: for a point `x` of `K` and a point `y` of `L`
there is exactly one point of the complex over `(x, y)`.  Points are given by barycentric
coordinates. -/
theorem existsUnique_point {p q : ℕ} (K : PreAbstractSimplicialComplex (Fin p))
    (L : PreAbstractSimplicialComplex (Fin q)) {x : Fin p → ℝ} {y : Fin q → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin p)) (hxK : univ.filter (fun i => x i ≠ 0) ∈ K)
    (hy : y ∈ stdSimplex ℝ (Fin q)) (hyL : univ.filter (fun j => y j ≠ 0) ∈ L) :
    ∃! w : Fin p × Fin q → ℝ, (∀ z, 0 ≤ w z) ∧
      univ.filter (fun z => w z ≠ 0) ∈ productTriangulation K L ∧
      (∀ i, ∑ j, w (i, j) = x i) ∧ ∀ j, ∑ i, w (i, j) = y j := by
  have hX := partialSum_mono hx.1
  have hY := partialSum_mono hy.1
  have bound : ∀ {r : ℕ} {v : Fin r → ℝ}, v ∈ stdSimplex ℝ (Fin r) → ∀ i : Fin r,
      0 ≤ partialSum v i ∧ partialSum v (i + 1) ≤ 1 := fun {r v} hv i =>
    ⟨(partialSum_zero v).symm.trans_le (partialSum_mono hv.1 (Nat.zero_le _)),
      (partialSum_mono hv.1 i.2).trans_eq ((partialSum_self v).trans hv.2)⟩
  let w : Fin p × Fin q → ℝ := fun z => overlap (partialSum x z.1) (partialSum x (z.1 + 1))
    (partialSum y z.2) (partialSum y (z.2 + 1))
  have h0 : ∀ z, 0 ≤ w z := fun z => overlap_nonneg (hY (Nat.le_succ _))
  have h1 : ∀ i, ∑ j, w (i, j) = x i := fun i => by
    rw [sum_overlap hy (bound hx i).1 (hX (Nat.le_succ _)) (bound hx i).2, partialSum_succ]
    ring
  have h2 : ∀ j, ∑ i, w (i, j) = y j := fun j => by
    rw [sum_congr rfl fun i _ => overlap_comm (hX (Nat.le_succ _)) (hY (Nat.le_succ _)),
      sum_overlap hx (bound hy j).1 (hY (Nat.le_succ _)) (bound hy j).2, partialSum_succ]
    ring
  have swap : ∀ v : Fin p × Fin q → ℝ, (univ.filter fun z => v z ≠ 0).image Prod.snd =
      (univ.filter fun z : Fin q × Fin p => v z.swap ≠ 0).image Prod.fst := fun v => by
    ext j
    simp
  have disjoint : ∀ z u, w z ≠ 0 → w u ≠ 0 → z.1 < u.1 → ¬ u.2 < z.2 := fun z u hz hu h3 h4 =>
    lt_irrefl (partialSum y z.2) <|
      (lt_of_overlap (hX (Nat.le_succ _)) (hY (Nat.le_succ _)) hz).1.trans_le (hX h3) |>.trans <|
      (lt_of_overlap (hX (Nat.le_succ _)) (hY (Nat.le_succ _)) hu).2.trans_le (hY h4)
  have hw : IsChain (· ≤ ·) {z | w z ≠ 0} := fun z hz u hu _ => by
    rcases lt_trichotomy z.1 u.1 with h | h | h
    · exact .inl ⟨h.le, not_lt.1 (disjoint z u hz hu h)⟩
    · exact (le_total z.2 u.2).imp (fun h' => ⟨h.le, h'⟩) fun h' => ⟨h.ge, h'⟩
    · exact .inr ⟨h.le, not_lt.1 (disjoint u z hu hz h)⟩
  refine ⟨w, ⟨h0, ⟨by simpa using hw, ?_, ?_⟩, h1, h2⟩, fun v ⟨hv0, hv, hv1, hv2⟩ => ?_⟩
  · rw [image_support h0 h1]
    exact hxK
  · rw [swap, image_support (fun z => h0 z.swap) h2]
    exact hyL
  · exact weights_unique hv0 h0 (by simpa using hv.1) hw (fun i => (hv1 i).trans (h1 i).symm)
      fun j => (hv2 j).trans (h2 j).symm

end Triangulation

/-! ### The product of two simplices -/

/-- Comparison. For two simplices the complex is the order complex of the grid of pairs. -/
theorem productTriangulation_top {α β : Type*} [LinearOrder α] [LinearOrder β] :
    productTriangulation (⊤ : PreAbstractSimplicialComplex α) (⊤ : PreAbstractSimplicialComplex β) =
      (OrderComplex.orderComplex (α × β)).toPreAbstractSimplicialComplex := by
  ext s
  exact ⟨fun h => ⟨Finset.image_nonempty.1 h.2.1, h.1⟩, fun h => ⟨h.2, h.1.image _, h.1.image _⟩⟩

open CategoryTheory MonoidalCategory Simplicial in
/-- Comparison. Its simplices of dimension `n` are the nondegenerate `n`-simplices of the simplicial
set `Δ[p] ⊗ Δ[q]`. -/
theorem mem_iff_existsUnique_nonDegenerate {p q n : ℕ} {s : Finset (Fin (p + 1) × Fin (q + 1))}
    (hs : s.card = n + 1) :
    s ∈ productTriangulation ⊤ ⊤ ↔ ∃! z, z ∈ (Δ[p] ⊗ Δ[q] : SSet.{0}).nonDegenerate n ∧
      Set.range (SSet.prodStdSimplex.objEquiv z) = s := by
  rw [productTriangulation_top]
  refine (OrderComplex.Sanity.mem_iff_exists_strictMono hs).trans
    ⟨fun ⟨x, hx, hxs⟩ => ?_, fun ⟨z, hz, _⟩ => ?_⟩
  · refine ⟨SSet.prodStdSimplex.objEquiv.symm ⟨x, hx.monotone⟩, ⟨?_, ?_⟩, fun z hz => ?_⟩
    · rw [SSet.prodStdSimplex.nonDegenerate_iff_strictMono_objEquiv, Equiv.apply_symm_apply]
      exact hx
    · rw [Equiv.apply_symm_apply]
      exact hxs
    · refine (Equiv.eq_symm_apply _).2 (OrderHom.ext _ _ ?_)
      refine (StrictMono.range_inj ?_ hx).1 (hz.2.trans hxs.symm)
      exact (SSet.prodStdSimplex.nonDegenerate_iff_strictMono_objEquiv z).1 hz.1
  · exact ⟨_, (SSet.prodStdSimplex.nonDegenerate_iff_strictMono_objEquiv z).1 hz.1, hz.2⟩

/-- Example. A square is cut into two triangles by the diagonal from `(0, 0)` to `(1, 1)`; the other
diagonal is no edge. -/
theorem square : {(0, 0), (1, 0), (1, 1)} ∈
      productTriangulation (⊤ : PreAbstractSimplicialComplex (Fin 2))
        (⊤ : PreAbstractSimplicialComplex (Fin 2)) ∧
    {(0, 0), (0, 1), (1, 1)} ∈ productTriangulation (⊤ : PreAbstractSimplicialComplex (Fin 2))
      (⊤ : PreAbstractSimplicialComplex (Fin 2)) ∧
    {(0, 1), (1, 0)} ∉ productTriangulation (⊤ : PreAbstractSimplicialComplex (Fin 2))
      (⊤ : PreAbstractSimplicialComplex (Fin 2)) := by
  simp only [productTriangulation_top]
  refine ⟨OrderComplex.Sanity.mem_iff.2 (by decide), OrderComplex.Sanity.mem_iff.2 (by decide),
    fun h => absurd (OrderComplex.Sanity.mem_iff.1 h) (by decide)⟩

/-- Non-example. When two vertices of `L` span no edge, the two pairs with these second entries and
the same first entry span none. -/
theorem notMem {L : PreAbstractSimplicialComplex (Fin 2)} (hL : {0, 1} ∉ L) :
    {(0, 0), (0, 1)} ∉ productTriangulation (⊤ : PreAbstractSimplicialComplex (Fin 2)) L :=
  fun h => hL h.2.2

/-- The vertices of a simplex of the prism are listed in increasing order. -/
theorem vertices_strictMono {n : ℕ} (i : Fin (n + 1)) :
    StrictMono (Prism.vertices (fun k : Fin (n + 1) => (k, (0 : Fin 2))) (fun k => (k, 1)) i) := by
  have hv : ∀ j, Prism.vertices (fun k : Fin (n + 1) => (k, (0 : Fin 2))) (fun k => (k, 1)) i j =
      (i.predAbove j, if j ≤ i.castSucc then 0 else 1) := fun j => by
    unfold Prism.vertices
    split_ifs <;> rfl
  intro j k hjk
  rw [hv, hv]
  refine lt_of_le_of_ne ⟨Fin.predAbove_right_monotone i hjk.le, ?_⟩ fun h => ?_
  · by_cases h : j ≤ i.castSucc
    · simp [h]
    · have h1 : ¬ k ≤ i.castSucc := fun h1 => h (hjk.le.trans h1)
      simp [h, h1]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [Fin.predAbove, Fin.lt_def, Fin.le_def] at h1 h2 hjk
    split_ifs at h1 h2 <;> simp [Fin.ext_iff] at h1 h2 <;> simp at * <;> omega

/-- Example. The simplices of full dimension of the prism over a simplex are those with the vertices
`(0, 0), …, (i, 0), (i, 1), …, (n, 1)`. -/
theorem prism {n : ℕ} {s : Finset (Fin (n + 1) × Fin 2)} (hs : s.card = n + 2) :
    s ∈ productTriangulation ⊤ ⊤ ↔
      ∃ i, s = univ.image (Prism.vertices (fun k => (k, 0)) (fun k => (k, 1)) i) := by
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, hxy, h1⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (t := (univ : Finset (Fin (n + 1)))) (by simp [hs])
      fun (x : Fin (n + 1) × Fin 2) (_ : x ∈ s) => mem_univ x.1
    have h2 : ∀ e, (x.1, e) ∈ s := fun e => by
      obtain ⟨i, a⟩ := x
      obtain ⟨j, b⟩ := y
      obtain rfl : i = j := h1
      obtain rfl | rfl : e = a ∨ e = b := by
        have : a ≠ b := fun h => hxy (h ▸ rfl)
        omega
      exacts [hx, hy]
    refine ⟨x.1, eq_of_subset_of_card_le (fun ⟨k, e⟩ hz => mem_image.2 ?_) ?_⟩
    · obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
      · have h3 : k ≤ x.1 := (h.1.total hz (h2 1)).elim (fun h => h.1) fun h => absurd h.2 (by simp)
        refine ⟨k.castSucc, mem_univ _, ?_⟩
        simp [Prism.vertices, h3, Fin.predAbove_castSucc_of_le _ _ h3]
      · have h3 : x.1 ≤ k := (h.1.total hz (h2 0)).elim (fun h => absurd h.2 (by simp)) fun h => h.1
        refine ⟨k.succ, mem_univ _, ?_⟩
        simp [Prism.vertices, h3, Fin.predAbove_succ_of_le _ _ h3]
    · rw [card_image_of_injective _ (vertices_strictMono _).injective, hs, card_univ,
        Fintype.card_fin]
  · rintro ⟨i, rfl⟩
    refine ⟨?_, univ_nonempty.image _ |>.image _, univ_nonempty.image _ |>.image _⟩
    rw [coe_image, coe_univ, Set.image_univ]
    exact (vertices_strictMono i).monotone.isChain_range

end Published2.ProductTriangulationSanity
