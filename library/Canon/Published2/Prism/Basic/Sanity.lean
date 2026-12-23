/-
Tests for the standard triangulation of a prism and the prism operator.
-/
import Canon.Published2.Prism.Basic
import Canon.Published2.SingularHomology.Prism
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for the triangulated prism

* The lists of vertices over a point, an edge and a triangle; the list of a longer prism from
  that of the prism over a face.
* Faces.  The first simplex has the top of the prism as a face, the last one the bottom, and
  two neighbours have the face between them in common.
* Geometry.  In `Δⁿ × [0, 1]` the vertices of each simplex are affinely independent, the
  simplices cover the prism, and two neighbours meet exactly in their common face.
* Mathlib.  The lists are those of the non-degenerate simplices of highest dimension of the
  simplicial set `Δ[n] ⊗ Δ[1]`.
* The prism operator over a point, an edge and a triangle, and the homotopy formula
  `∂P = top - bottom - P∂` in all dimensions.  So two maps of sets of vertices are homotopic on
  cochains.
* Singular chains.  The value of the prism operator of a homotopy on a singular simplex.
-/

namespace Published2.PrismTests

open Prism

section Vertices

variable {V : Type*} {n : ℕ}

/-- Over a point the prism is an edge. -/
theorem vertices_point (x y : V) : vertices ![x] ![y] 0 = ![x, y] := by
  ext j; fin_cases j <;> rfl

/-- Over an edge the prism is a square, cut into two triangles. -/
theorem vertices_edge (x₀ x₁ y₀ y₁ : V) :
    vertices ![x₀, x₁] ![y₀, y₁] 0 = ![x₀, y₀, y₁] ∧
      vertices ![x₀, x₁] ![y₀, y₁] 1 = ![x₀, x₁, y₁] := by
  constructor <;> (ext j; fin_cases j <;> rfl)

/-- Over a triangle the prism is cut into three tetrahedra. -/
theorem vertices_triangle (x₀ x₁ x₂ y₀ y₁ y₂ : V) :
    vertices ![x₀, x₁, x₂] ![y₀, y₁, y₂] 0 = ![x₀, y₀, y₁, y₂] ∧
      vertices ![x₀, x₁, x₂] ![y₀, y₁, y₂] 1 = ![x₀, x₁, y₁, y₂] ∧
      vertices ![x₀, x₁, x₂] ![y₀, y₁, y₂] 2 = ![x₀, x₁, x₂, y₂] := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext j; fin_cases j <;> rfl)

/-- With numbers as labels. -/
theorem vertices_numbers :
    vertices ![0, 1, 2] ![10, 11, 12] 1 = ![0, 1, 11, 12] ∧
      vertices ![0, 1, 2, 3] ![10, 11, 12, 13] 2 = ![0, 1, 2, 12, 13] := by
  decide

/-- The first simplex is the join of the first vertex with the top. -/
theorem vertices_zero (a b : Fin (n + 1) → V) : vertices a b 0 = Fin.cons (a 0) b := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · simp [vertices]

/-- Each further simplex is the join of the first vertex with a simplex of the prism over the
opposite face. -/
theorem vertices_succ (a b : Fin (n + 2) → V) (i : Fin (n + 1)) :
    vertices a b i.succ = Fin.cons (a 0) (vertices (Fin.tail a) (Fin.tail b) i) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [vertices]
  · simp only [vertices, Fin.cons_succ, Fin.tail]
    rw [← Fin.succ_castSucc, Fin.succ_predAbove_succ]
    simp [Fin.succ_le_succ_iff]

/-- The vertex at which the list leaves the bottom. -/
theorem vertices_castSucc (a b : Fin (n + 1) → V) (i : Fin (n + 1)) :
    vertices a b i i.castSucc = a i := by
  simp [vertices]

/-- The vertex at which the list arrives at the top. -/
theorem vertices_self_succ (a b : Fin (n + 1) → V) (i : Fin (n + 1)) :
    vertices a b i i.succ = b i := by
  simp [vertices, Fin.castSucc_lt_succ.not_ge]

/-- The face opposite to the last vertex on the bottom: bottom vertices before `i`, then top
vertices. -/
theorem vertices_castSucc_succAbove (a b : Fin (n + 1) → V) (i j : Fin (n + 1)) :
    vertices a b i (i.castSucc.succAbove j) = if j < i then a j else b j := by
  unfold vertices
  rcases lt_or_ge j i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa using h), if_pos (by simpa using h.le),
      if_pos h, Fin.predAbove_castSucc_of_le _ _ h.le]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa using h),
      if_neg (not_le.2 (Fin.castSucc_lt_succ_iff.2 h)), if_neg h.not_gt,
      Fin.predAbove_succ_of_le _ _ h]

/-- The face opposite to the first vertex on the top: bottom vertices up to `i`, then top
vertices. -/
theorem vertices_succ_succAbove (a b : Fin (n + 1) → V) (i j : Fin (n + 1)) :
    vertices a b i (i.succ.succAbove j) = if j ≤ i then a j else b j := by
  unfold vertices
  rcases le_or_gt j i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h),
      if_pos (by simpa using h), if_pos h, Fin.predAbove_castSucc_of_le _ _ h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h),
      if_neg (not_le.2 (Fin.castSucc_lt_succ_iff.2 h.le)), if_neg h.not_ge,
      Fin.predAbove_succ_of_le _ _ h.le]

/-- The top of the prism is a face of the first simplex, the bottom a face of the last one. -/
theorem vertices_top_bottom (a b : Fin (n + 1) → V) :
    vertices a b 0 ∘ Fin.succ = b ∧ vertices a b (Fin.last n) ∘ Fin.castSucc = a := by
  constructor
  · rw [vertices_zero]
    rfl
  · ext j
    simpa [Fin.succAbove_last, Fin.le_last] using vertices_succ_succAbove a b (Fin.last n) j

/-- Two neighbouring simplices have the face between them in common. -/
theorem vertices_common_face (a b : Fin (n + 2) → V) (i : Fin (n + 1)) :
    vertices a b i.castSucc ∘ i.castSucc.succ.succAbove =
      vertices a b i.succ ∘ i.succ.castSucc.succAbove := by
  ext j
  simp only [Function.comp_apply, vertices_castSucc_succAbove, vertices_succ_succAbove,
    Fin.le_castSucc_iff]

end Vertices

section Mathlib

open CategoryTheory Simplicial MonoidalCategory SSet.prodStdSimplex

/-- **Mathlib.**  With the vertices `(j, 0)` at the bottom and `(j, 1)` at the top, the lists are
those of the vertices of the non-degenerate simplices of highest dimension in the product
`Δ[n] ⊗ Δ[1]` of simplicial sets, in Mathlib's numbering. -/
theorem nonDegenerateEquiv₁_eq_vertices {n : ℕ} (i : Fin (n + 1)) :
    ⇑(objEquiv (nonDegenerateEquiv₁ i : (Δ[n] ⊗ Δ[1] : SSet.{0}).nonDegenerate (n + 1)).1) =
      vertices (fun j => (j, (0 : Fin 2))) (fun j => (j, 1)) i := by
  ext1 j
  have h₁ : (objEquiv (nonDegenerateEquiv₁ i : (Δ[n] ⊗ Δ[1] : SSet.{0}).nonDegenerate (n + 1)).1
      j).1 = i.predAbove j := rfl
  have h₂ : (objEquiv (nonDegenerateEquiv₁ i : (Δ[n] ⊗ Δ[1] : SSet.{0}).nonDegenerate (n + 1)).1
      j).2 = SSet.stdSimplex.objMk₁.{0} i.succ.castSucc j := rfl
  by_cases h : j ≤ i.castSucc
  · refine Prod.ext (h₁.trans (by simp [vertices, h])) ?_
    rw [h₂, SSet.stdSimplex.objMk₁_of_castSucc_lt _ _ (by simpa using h)]
    simp [vertices, h]
  · refine Prod.ext (h₁.trans (by simp [vertices, h])) ?_
    rw [h₂, SSet.stdSimplex.objMk₁_of_le_castSucc _ _ (by simpa using h)]
    simp [vertices, h]

end Mathlib

section Geometry

variable {n : ℕ}

/-- The vertices of the bottom `Δⁿ × 0` of the geometric prism. -/
def bottom (n : ℕ) (j : Fin (n + 1)) : (Fin (n + 1) → ℝ) × ℝ := (Pi.single j 1, 0)

/-- The vertices of the top `Δⁿ × 1` of the geometric prism. -/
def top (n : ℕ) (j : Fin (n + 1)) : (Fin (n + 1) → ℝ) × ℝ := (Pi.single j 1, 1)

/-- A point `(x, t)` lies in the `i`-th simplex exactly when `x` lies in the simplex `Δⁿ` and `t`
lies between the sum of the coordinates of `x` after the `i`-th and the sum with the `i`-th. -/
theorem mem_convexHull_vertices_iff (i : Fin (n + 1)) (p : (Fin (n + 1) → ℝ) × ℝ) :
    p ∈ convexHull ℝ (Set.range (vertices (bottom n) (top n) i)) ↔
      p.1 ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∑ j ∈ Finset.Ioi i, p.1 j ≤ p.2 ∧
        p.2 ≤ ∑ j ∈ Finset.Ici i, p.1 j := by
  constructor
  · intro hp
    have hconv : Convex ℝ {p : (Fin (n + 1) → ℝ) × ℝ | p.1 ∈ stdSimplex ℝ (Fin (n + 1)) ∧
        ∑ j ∈ Finset.Ioi i, p.1 j ≤ p.2 ∧ p.2 ≤ ∑ j ∈ Finset.Ici i, p.1 j} := by
      intro x hx y hy s t hs ht hst
      refine ⟨convex_stdSimplex ℝ _ hx.1 hy.1 hs ht hst, ?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Prod.snd_add, Prod.smul_snd, Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hx.2.1 hs)
          (mul_le_mul_of_nonneg_left hy.2.1 ht)
      · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Prod.snd_add, Prod.smul_snd, Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hx.2.2 hs)
          (mul_le_mul_of_nonneg_left hy.2.2 ht)
    refine convexHull_min ?_ hconv hp
    rintro _ ⟨k, rfl⟩
    have hsum : ∀ (s : Finset (Fin (n + 1))) (j : Fin (n + 1)),
        ∑ l ∈ s, (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) l = if j ∈ s then 1 else 0 := by
      intro s j
      simp
    refine Fin.succAboveCases i.castSucc ?_ (fun j => ?_) k
    · rw [vertices_castSucc]
      refine ⟨single_mem_stdSimplex ℝ i, ?_, ?_⟩ <;> simp [bottom]
    · rw [vertices_castSucc_succAbove]
      split_ifs with h
      · refine ⟨single_mem_stdSimplex ℝ j, ?_, ?_⟩
        · simp [bottom, h.not_gt]
        · simp only [bottom, hsum]; split_ifs <;> norm_num
      · refine ⟨single_mem_stdSimplex ℝ j, ?_, ?_⟩
        · simp only [top, hsum]; split_ifs <;> norm_num
        · simp [top, not_lt.1 h]
  · rintro ⟨hx, h1, h2⟩
    have hi : ∑ j ∈ Finset.Ici i, p.1 j = p.1 i + ∑ j ∈ Finset.Ioi i, p.1 j := by
      rw [← Finset.Ioi_insert, Finset.sum_insert (by simp)]
    let c : ℝ := ∑ j ∈ Finset.Ici i, p.1 j - p.2
    have hp : p = ∑ o : Option (Fin (n + 1)),
        (o.elim c fun j => p.1 j - if j = i then c else 0) •
          (o.elim (bottom n i) fun j => if j < i then bottom n j else top n j) := by
      rw [Fintype.sum_option]
      refine Prod.ext ?_ ?_
      · ext l
        simp only [Option.elim, Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply,
          Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        have : ∀ j, (if j < i then bottom n j else top n j).1 l = if j = l then 1 else 0 := by
          intro j
          split_ifs with h1 h2 <;> simp_all [bottom, top, eq_comm]
        simp only [this]
        simp [bottom, Pi.single_apply]
      · simp only [Option.elim, Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_eq_mul]
        have : ∀ j, (if j < i then bottom n j else top n j).2 =
            if j ∈ Finset.Ici i then 1 else 0 := by
          intro j
          rcases lt_or_ge j i with h | h
          · simp [bottom, h, h.not_ge]
          · simp [top, h, h.not_gt]
        simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp [bottom, c]
    rw [hp]
    refine (convex_convexHull ℝ _).sum_mem (fun o _ => ?_) ?_ (fun o _ => subset_convexHull ℝ _ ?_)
    · rcases o with _ | j
      · exact sub_nonneg.2 h2
      · simp only [Option.elim]
        split_ifs with h
        · subst h
          simp only [c]
          linarith
        · simpa using hx.1 j
    · rw [Fintype.sum_option]
      simp [hx.2]
    · rcases o with _ | j
      · exact ⟨i.castSucc, vertices_castSucc _ _ i⟩
      · exact ⟨i.castSucc.succAbove j, vertices_castSucc_succAbove _ _ i j⟩

/-- **The simplices cover the prism** `Δⁿ × [0, 1]`. -/
theorem iUnion_convexHull_vertices :
    ⋃ i, convexHull ℝ (Set.range (vertices (bottom n) (top n) i)) =
      stdSimplex ℝ (Fin (n + 1)) ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext p
  simp only [Set.mem_iUnion, mem_convexHull_vertices_iff, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨i, hx, h1, h2⟩
    refine ⟨hx, (Finset.sum_nonneg fun j _ => hx.1 j).trans h1, h2.trans ?_⟩
    rw [← hx.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hx.1 j
  · rintro ⟨hx, h0, h1⟩
    by_contra! h
    have key : ∀ i : Fin (n + 1), ∑ j ∈ Finset.Ioi i, p.1 j > p.2 := by
      intro i
      induction i using Fin.induction with
      | zero =>
        by_contra! h'
        have := h 0 hx h'
        rw [show Finset.Ici (0 : Fin (n + 1)) = Finset.univ by ext; simp, hx.2] at this
        linarith
      | succ i ih =>
        by_contra! h'
        have := h _ hx h'
        rw [show Finset.Ici i.succ = Finset.Ioi i.castSucc by
          ext j; simp [Fin.castSucc_lt_iff_succ_le]] at this
        linarith
    have := key (Fin.last n)
    rw [show Finset.Ioi (Fin.last n) = ∅ by ext j; simp [Fin.le_last], Finset.sum_empty] at this
    linarith

/-- **The simplices are not degenerate**: the vertices of each are affinely independent. -/
theorem affineIndependent_vertices (i : Fin (n + 1)) :
    AffineIndependent ℝ (vertices (bottom n) (top n) i) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h
  rw [Finset.univ.weightedVSub_eq_linear_combination hw, Fin.sum_univ_succAbove _ i.castSucc] at h
  simp only [vertices_castSucc, vertices_castSucc_succAbove] at h
  have h₁ : ∀ l, (if l = i then w i.castSucc else 0) + w (i.castSucc.succAbove l) = 0 := by
    intro l
    have := congrFun (congrArg Prod.fst h) l
    have h' : ∀ j, (if j < i then bottom n j else top n j).1 l = if j = l then 1 else 0 := by
      intro j
      split_ifs with h1 h2 <;> simp_all [bottom, top, eq_comm]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, h'] at this
    simpa [bottom, Pi.single_apply] using this
  have h₂ : w (i.castSucc.succAbove i) = 0 := by
    have := congrArg Prod.snd h
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_eq_mul] at this
    rw [Finset.sum_eq_single i] at this
    · simpa [bottom, top] using this
    · intro j _ hj
      have := h₁ j
      rw [if_neg hj, zero_add] at this
      rw [this, zero_mul]
    · simp
  have h₃ : w i.castSucc = 0 := by
    have := h₁ i
    rwa [if_pos rfl, h₂, add_zero] at this
  intro k
  refine Fin.succAboveCases i.castSucc h₃ (fun j => ?_) k
  simpa [h₃] using h₁ j

/-- **Neighbours meet in their common face.**  Two neighbouring simplices of the geometric prism
have no points in common but those of the face between them. -/
theorem convexHull_vertices_inter (i : Fin (n + 1)) :
    convexHull ℝ (Set.range (vertices (bottom (n + 1)) (top (n + 1)) i.castSucc)) ∩
        convexHull ℝ (Set.range (vertices (bottom (n + 1)) (top (n + 1)) i.succ)) =
      convexHull ℝ (Set.range (vertices (bottom (n + 1)) (top (n + 1)) i.castSucc ∘
        i.castSucc.succ.succAbove)) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_inter
    (convexHull_mono (Set.range_comp_subset_range _ _)) ?_)
  · obtain ⟨⟨hx, h1, -⟩, -, -, h2⟩ := And.imp (mem_convexHull_vertices_iff _ _).1
      (mem_convexHull_vertices_iff _ _).1 hp
    rw [show Finset.Ici i.succ = Finset.Ioi i.castSucc by
      ext j; simp [Fin.castSucc_lt_iff_succ_le]] at h2
    have hp : p = ∑ j, p.1 j • vertices (bottom (n + 1)) (top (n + 1)) i.castSucc
        (i.castSucc.succ.succAbove j) := by
      simp only [vertices_succ_succAbove]
      refine Prod.ext ?_ ?_
      · ext l
        have : ∀ j, (if j ≤ i.castSucc then bottom (n + 1) j else top (n + 1) j).1 l =
            if j = l then 1 else 0 := by
          intro j
          split_ifs with h1 h2 <;> simp_all [bottom, top, eq_comm]
        simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, this, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · have : ∀ j, (if j ≤ i.castSucc then bottom (n + 1) j else top (n + 1) j).2 =
            if j ∈ Finset.Ioi i.castSucc then 1 else 0 := by
          intro j
          rcases le_or_gt j i.castSucc with h | h
          · simp [bottom, h, h.not_gt]
          · simp [top, h, h.not_ge]
        simp only [Prod.snd_sum, Prod.smul_snd, this, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter]
        exact le_antisymm h2 h1
    rw [hp]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => hx.1 j) hx.2
      fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩
  · rw [vertices_common_face]
    exact convexHull_mono (Set.range_comp_subset_range _ _)

end Geometry

section Operator

variable {V A : Type*} [AddCommGroup A] {n : ℕ}

/-- Over a point: the edge from the bottom to the top. -/
theorem operator_point (f : (Fin 2 → V) → A) (x y : V) :
    Prism.operator f ![x] ![y] = f ![x, y] := by
  simp [Prism.operator, vertices_point]

/-- Over an edge: the difference of two triangles. -/
theorem operator_edge (f : (Fin 3 → V) → A) (x₀ x₁ y₀ y₁ : V) :
    Prism.operator f ![x₀, x₁] ![y₀, y₁] = f ![x₀, y₀, y₁] - f ![x₀, x₁, y₁] := by
  simp [Prism.operator, Fin.sum_univ_two, vertices_edge, sub_eq_add_neg]

/-- Over a triangle: the alternating sum of three tetrahedra. -/
theorem operator_triangle (f : (Fin 4 → V) → A) (x₀ x₁ x₂ y₀ y₁ y₂ : V) :
    Prism.operator f ![x₀, x₁, x₂] ![y₀, y₁, y₂] =
      f ![x₀, y₀, y₁, y₂] - f ![x₀, x₁, y₁, y₂] + f ![x₀, x₁, x₂, y₂] := by
  simp [Prism.operator, Fin.sum_univ_three, vertices_triangle, sub_eq_add_neg]

/-- The values `4`, `2`, `1` at the three tetrahedra give `4 - 2 + 1`. -/
theorem operator_numbers :
    Prism.operator (fun t : Fin 4 → ℕ => if t 1 = 10 then (4 : ℤ) else if t 2 = 11 then 2 else 1)
      ![0, 1, 2] ![10, 11, 12] = 3 := by
  decide

/-- The boundary of functions: the alternating sum of the values on the faces. -/
def boundary (f : (Fin (n + 1) → V) → A) (t : Fin (n + 2) → V) : A :=
  ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • f (t ∘ j.succAbove)

/-- The prism over a simplex is the join of its first vertex with the top and with the prism
over the opposite face. -/
theorem operator_cons (f : (Fin (n + 3) → V) → A) (x y : V) (a b : Fin (n + 1) → V) :
    Prism.operator f (Fin.cons x a) (Fin.cons y b) =
      f (Fin.cons x (Fin.cons y b)) - Prism.operator (fun t => f (Fin.cons x t)) a b := by
  unfold Prism.operator
  rw [Fin.sum_univ_succ, vertices_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [vertices_succ, Fin.tail_cons, Fin.tail_cons]
    simp [pow_succ]

theorem boundary_cons (f : (Fin (n + 2) → V) → A) (x : V) (t : Fin (n + 2) → V) :
    boundary f (Fin.cons x t) = f t - boundary (fun u => f (Fin.cons x u)) t := by
  unfold boundary
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : (Fin.cons x t : Fin (n + 3) → V) ∘ i.succ.succAbove = Fin.cons x (t ∘ i.succAbove) := by
      ext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [this]
    simp [pow_succ]

theorem operator_sub (f g : (Fin (n + 2) → V) → A) (a b : Fin (n + 1) → V) :
    Prism.operator (fun t => f t - g t) a b = Prism.operator f a b - Prism.operator g a b := by
  simp [Prism.operator, smul_sub, Finset.sum_sub_distrib]

/-- The homotopy formula over a point: the boundary of an edge is its end minus its start. -/
theorem operator_boundary_point (f : (Fin 1 → V) → A) (x y : V) :
    Prism.operator (boundary f) ![x] ![y] = f ![y] - f ![x] := by
  have h₀ : ![x, y] ∘ Fin.succ = ![y] := by ext j; fin_cases j; rfl
  have h₁ : ![x, y] ∘ Fin.succAbove 1 = ![x] := by ext j; fin_cases j; rfl
  simp [operator_point, boundary, Fin.sum_univ_two, h₀, h₁, sub_eq_add_neg]

/-- **The homotopy formula** `∂P = top - bottom - P∂` in every dimension `n + 1`. -/
theorem operator_boundary (f : (Fin (n + 2) → V) → A) (a b : Fin (n + 2) → V) :
    Prism.operator (boundary f) a b = f b - f a -
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        Prism.operator f (a ∘ j.succAbove) (b ∘ j.succAbove) := by
  have hcons : ∀ {m : ℕ} (x : V) (t : Fin (m + 1) → V) (j : Fin (m + 1)),
      (Fin.cons x t : Fin (m + 2) → V) ∘ j.succ.succAbove =
        (Fin.cons x (t ∘ j.succAbove) : Fin (m + 1) → V) := by
    intro m x t j
    ext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp
  induction n with
  | zero =>
    obtain ⟨x₀, x₁, rfl⟩ : ∃ x₀ x₁, a = ![x₀, x₁] :=
      ⟨a 0, a 1, by ext j; fin_cases j <;> rfl⟩
    obtain ⟨y₀, y₁, rfl⟩ : ∃ y₀ y₁, b = ![y₀, y₁] :=
      ⟨b 0, b 1, by ext j; fin_cases j <;> rfl⟩
    have h₂ : ∀ u v : V, ![u, v] ∘ Fin.succ = ![v] ∧ ![u, v] ∘ Fin.succAbove 1 = ![u] :=
      fun u v => ⟨by ext j; fin_cases j; rfl, by ext j; fin_cases j; rfl⟩
    have h₃ : ∀ u v w : V, ![u, v, w] ∘ Fin.succ = ![v, w] ∧
        ![u, v, w] ∘ Fin.succAbove 1 = ![u, w] ∧ ![u, v, w] ∘ Fin.succAbove 2 = ![u, v] :=
      fun u v w => ⟨by ext j; fin_cases j <;> rfl, by ext j; fin_cases j <;> rfl,
        by ext j; fin_cases j <;> rfl⟩
    simp [operator_edge, boundary, Fin.sum_univ_two, Fin.sum_univ_three, h₂, h₃, operator_point]
    abel
  | succ n ih =>
    obtain ⟨x, a, rfl⟩ : ∃ x a', a = Fin.cons x a' :=
      ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
    obtain ⟨y, b, rfl⟩ : ∃ y b', b = Fin.cons y b' :=
      ⟨b 0, Fin.tail b, (Fin.cons_self_tail b).symm⟩
    have h₀ : ∀ (x : V) (t : Fin (n + 2) → V),
        (Fin.cons x t : Fin (n + 3) → V) ∘ Fin.succAbove 0 = t := fun x t => by ext; simp
    rw [operator_cons, Fin.sum_univ_succ]
    simp only [boundary_cons, operator_sub, ih, h₀, hcons, operator_cons]
    simp only [boundary, smul_sub, Finset.sum_sub_distrib, Fin.val_zero, pow_zero, one_smul,
      Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
    abel

/-- **The homotopy operator** `K` of two maps `φ` and `ψ` of sets of vertices: the coboundary `δ` of
functions of lists of vertices satisfies `K δ + δ K = ψ^* - φ^*`. -/
theorem operator_comp_add {W : Type*} (φ ψ : W → V) (f : (Fin (n + 2) → V) → A)
    (v : Fin (n + 2) → W) :
    Prism.operator (boundary f) (φ ∘ v) (ψ ∘ v) +
      boundary (fun w => Prism.operator f (φ ∘ w) (ψ ∘ w)) v = f (ψ ∘ v) - f (φ ∘ v) := by
  rw [operator_boundary]
  exact sub_add_cancel _ _

end Operator

section SingularChains

open CategoryTheory Opposite Simplicial SingularHomology

universe u v

/-- The prism operator on singular chains.  For a homotopy `F` and a singular simplex `s`, take the
function that sends a list `t` of vertices of the prism to the singular simplex `F ∘ (1 × s) ∘ [t]`.
The operator gives the chain `P s` that is the value of the prism operator of `F`. -/
theorem operator_singularChain (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (F : f.Homotopy g) {n : ℕ}
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    Prism.operator (fun t => Finsupp.single (((TopCat.of Y).toSSetObjEquiv (op ⦋n + 1⦌)).symm
        (F.toContinuousMap.comp (((ContinuousMap.id unitInterval).prodMap s).comp
          (prismSimplex t)))) (1 : R)) (fun k => (0, k)) (fun k => (1, k)) =
      prismOperator R F n (Finsupp.single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm s) 1) :=
  ((Finsupp.linearCombination_single R _ _).trans (by
    rw [one_smul, Equiv.apply_symm_apply])).symm

end SingularChains

end Published2.PrismTests
