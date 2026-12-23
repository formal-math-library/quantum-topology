import Canon.JonesRep.PathModel
import Canon.Lemmas.JonesRep.PathModel
import Canon.Lemmas.PrincipalGraph.Walks
import Canon.Lemmas.SmallIndexSubfactors.CatalanWalks
import Canon.PrincipalGraph.Dynkin
import Canon.Published.PathAlgebra.StringAlgebra
import Canon.Published.Subfactor.PathAlgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# Tests for string algebras

The edge paths are counted by the powers of the adjacency matrix, and on the path `A_{r-1}` they
are the walks of the path model of Aharonov, Jones and Landau. Values: the numbers of paths on
small Dynkin diagrams, on a double edge and on the infinite path. The pairs of paths multiply as
matrix units and span the algebra; its dimension is the sum of the squares of the numbers of
paths. The embedding in the next level extends both paths of a pair by a common edge. For a finite
bipartite graph with a Perron–Frobenius eigenvector the string algebras are the path algebras of
`Published.Subfactor.MarkovDiagram`.
-/

namespace Published.PathAlgebra

universe u

open PointedGraph

variable {V : Type u}

section Paths

variable (G : PointedGraph V) [DecidableEq V] [∀ w : V, Fintype (Σ v : V, Fin (G.adj v w))]

/-- Property. The edge paths of `n` steps to `v` are counted by the numbers of walks, which are
defined by the adjacency matrix. Several edges between two vertices give different paths. -/
theorem card_edgePath (n : ℕ) (v : V) : Fintype.card (EdgePath G n v) = G.walkCount n v := by
  induction n generalizing v with
  | zero =>
    rw [walkCount_zero]
    change Fintype.card {_x : PUnit.{u + 1} // v = G.base} = _
    split_ifs with h
    · rw [Fintype.card_eq_one_iff]
      exact ⟨⟨PUnit.unit, h⟩, fun _ => rfl⟩
    · exact Fintype.card_eq_zero_iff.2 ⟨fun x => h x.2⟩
  | succ n ih =>
    have h1 : Fintype.card (EdgePath G (n + 1) v) =
        ∑ e : (Σ w : V, Fin (G.adj w v)), G.walkCount n e.1 := by
      change Fintype.card (Σ e : (Σ w : V, Fin (G.adj w v)), EdgePath G n e.1) = _
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun e _ => ih e.1
    have h2 := G.walkCount_succ_eq_sum n v
      (Finset.univ.image fun e : (Σ w : V, Fin (G.adj w v)) => e.1) fun w hw => by
        rw [G.adj_comm] at hw
        exact Finset.mem_image.2 ⟨⟨w, ⟨0, Nat.pos_of_ne_zero hw⟩⟩, Finset.mem_univ _, rfl⟩
    rw [h1, h2, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image
      fun e : (Σ w : V, Fin (G.adj w v)) => e.1) (g := fun e => e.1)
      fun e _ => Finset.mem_image_of_mem _ (Finset.mem_univ e)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2], Finset.sum_const,
      smul_eq_mul, mul_comm, G.adj_comm]
    congr 1
    have h3 : (Finset.univ.filter fun e : (Σ w : V, Fin (G.adj w v)) => e.1 = w) =
        Finset.univ.map ⟨Sigma.mk w, sigma_mk_injective⟩ := by
      ext ⟨a, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro rfl
        exact ⟨i, rfl⟩
      · rintro ⟨j, hj⟩
        exact (congrArg Sigma.fst hj).symm
    rw [h3, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Property. On a finite graph the edge paths of `n` steps to `v` are counted by an entry of the
`n`-th power of the adjacency matrix. -/
theorem card_edgePath_eq_pow [Fintype V] (n : ℕ) (v : V) :
    Fintype.card (EdgePath G n v) = (Matrix.of G.adj ^ n) G.base v :=
  (card_edgePath G n v).trans (G.walkCount_eq_pow n v)

end Paths

section Values

/-- Value. On the path with three vertices one path of two steps returns to the base vertex. -/
theorem card_edgePath_three_two_zero : Fintype.card (EdgePath (dynkinTypeA 3) 2 0) = 1 := by
  decide

/-- Value. On the path with three vertices one path of two steps ends at the other end. -/
theorem card_edgePath_three_two_two : Fintype.card (EdgePath (dynkinTypeA 3) 2 2) = 1 := by
  decide

/-- Value. On the path with three vertices two paths of three steps end in the middle. -/
theorem card_edgePath_three_three_one : Fintype.card (EdgePath (dynkinTypeA 3) 3 1) = 2 := by
  decide

/-- Non-example. The middle vertex is not the end of a path of two steps. -/
theorem isEmpty_edgePath_three_two_one : IsEmpty (EdgePath (dynkinTypeA 3) 2 1) :=
  Fintype.card_eq_zero_iff.1 (by decide)

/-- Value. A double edge gives two paths of one step and four closed paths of two steps. -/
theorem card_edgePath_double_edge : Fintype.card (EdgePath (affineDynkinA 1) 1 1) = 2 ∧
    Fintype.card (EdgePath (affineDynkinA 1) 2 0) = 4 := by
  decide

/-- Value. The closed paths at the end of the infinite path are counted by the Catalan numbers. The
graph is infinite, but every vertex has at most two neighbours. -/
theorem card_edgePath_infinite [∀ w : ℕ, Fintype (Σ v : ℕ, Fin (dynkinAInfty.adj v w))] (k : ℕ) :
    Fintype.card (EdgePath dynkinAInfty (2 * k) 0) = catalan k :=
  (card_edgePath dynkinAInfty (2 * k) 0).trans
    (SmallIndexSubfactors.walkCount_dynkinAInfty_two_mul k)

end Values

section Line

/-- The edges of the path `A_{m+1}`: one between neighbours and none otherwise. -/
theorem adj_dynkinTypeA (m : ℕ) (v w : Fin (m + 1)) : (dynkinTypeA (m + 1)).adj v w =
    if (v : ℕ) + 1 = w ∨ (w : ℕ) + 1 = v then 1 else 0 := by
  simp only [dynkinTypeA, ofSimpleGraph, SimpleGraph.adjMatrix_apply, SimpleGraph.fromRel_adj]
  congr 1
  apply propext
  constructor
  · exact fun h => h.2
  · refine fun h => ⟨?_, h⟩
    rintro rfl
    omega

/-- The sequence of the vertices of an edge path on `A_{m+1}`, where the vertices are counted from
one, is a walk. -/
def lineWalk {m : ℕ} : (n : ℕ) → (v : Fin (m + 1)) → EdgePath (dynkinTypeA (m + 1)) n v →
    JonesRep.Path (m + 2) n (v + 1)
  | 0, v, p => ⟨fun _ => v.succ, by
      have hv : v = 0 := p.2
      subst hv
      exact ⟨rfl, rfl, fun _ => Nat.succ_ne_zero _, fun j => j.elim0⟩⟩
  | n + 1, w, p => ⟨Fin.snoc (α := fun _ => Fin (m + 2)) (lineWalk n p.1.1 p.2).1 w.succ,
      JonesRep.isPath_snoc (lineWalk n p.1.1 p.2).2 w.succ (Nat.succ_ne_zero _) (by
        have h : (dynkinTypeA (m + 1)).adj p.1.1 w ≠ 0 := (Fin.pos p.1.2).ne'
        rw [adj_dynkinTypeA] at h
        have h1 : ((p.1.1 : Fin (m + 1)) : ℕ) + 1 = w ∨ (w : ℕ) + 1 = (p.1.1 : Fin (m + 1)) := by
          by_contra hne
          exact h (if_neg hne)
        simp only [Fin.val_succ]
        omega)⟩

theorem lineWalk_injective {m : ℕ} : ∀ (n : ℕ) (v : Fin (m + 1)),
    Function.Injective (lineWalk (m := m) n v)
  | 0, _, _, _, _ => Subtype.ext rfl
  | n + 1, w, ⟨⟨a, i⟩, p⟩, ⟨⟨b, j⟩, q⟩, h => by
    have h1 := congrArg Subtype.val h
    have h2 := congrArg (Fin.init (α := fun _ => Fin (m + 2))) h1
    simp only [lineWalk, Fin.init_snoc] at h2
    have h3 := congrFun h2 (Fin.last n)
    have h4 : (a : ℕ) + 1 = b + 1 := by
      rw [← (lineWalk n a p).2.2.1, ← (lineWalk n b q).2.2.1, h3]
    obtain rfl : a = b := Fin.ext (Nat.succ_injective h4)
    obtain rfl : p = q := lineWalk_injective n a (Subtype.ext h2)
    have h5 : (dynkinTypeA (m + 1)).adj a w ≤ 1 := by
      rw [adj_dynkinTypeA]
      split_ifs <;> omega
    obtain rfl : i = j := Fin.ext (by omega)
    rfl

theorem lineWalk_surjective {m : ℕ} : ∀ (n : ℕ) (v : Fin (m + 1)),
    Function.Surjective (lineWalk (m := m) n v)
  | 0, v, q => by
    have h : v = 0 := Fin.ext (Nat.succ_injective (q.2.2.1.symm.trans q.2.1))
    refine ⟨⟨PUnit.unit, h⟩, Subtype.ext (funext fun j => Fin.ext ?_)⟩
    obtain rfl : j = Fin.last 0 := Fin.ext (by omega)
    exact q.2.2.1.symm
  | n + 1, w, q => by
    have h0 := q.2.2.2.1 (Fin.last n).castSucc
    have h1 := q.2.2.2.2 (Fin.last n)
    have h2 : (q.1 (Fin.last n).succ : ℕ) = w + 1 := q.2.2.1
    have h3 := JonesRep.isPath_init q.2
    obtain ⟨a, ha⟩ : ∃ a : Fin (m + 1), (q.1 (Fin.last n).castSucc : ℕ) = a + 1 :=
      ⟨⟨(q.1 (Fin.last n).castSucc : ℕ) - 1, by omega⟩, by simp; omega⟩
    rw [ha] at h3
    obtain ⟨p, hp⟩ := lineWalk_surjective n a ⟨_, h3⟩
    have h4 : 0 < (dynkinTypeA (m + 1)).adj a w := by
      rw [adj_dynkinTypeA, if_pos (by omega)]
      exact one_pos
    refine ⟨⟨⟨a, ⟨0, h4⟩⟩, p⟩, Subtype.ext ?_⟩
    simp only [lineWalk, hp]
    rw [show w.succ = q.1 (Fin.last (n + 1)) from Fin.ext h2.symm, Fin.snoc_init_self]

/-- Property. On the path with `r - 1` vertices, `r = m + 2`, the edge paths are the walks of the
path model of the Jones representation: both are given by the sequence of their vertices, which
the path model numbers from one. -/
theorem lineWalk_bijective (m n : ℕ) (v : Fin (m + 1)) :
    Function.Bijective (lineWalk (m := m) n v) :=
  ⟨lineWalk_injective n v, lineWalk_surjective n v⟩

end Line

section Extension

/-- The path `ξ` followed by an edge at its end. -/
def EdgePath.snoc {G : PointedGraph V} {n : ℕ} {v w : V} (ξ : EdgePath G n v)
    (i : Fin (G.adj v w)) : EdgePath G (n + 1) w :=
  ⟨⟨v, i⟩, ξ⟩

/-- Property. Every path of `n + 1` steps is a path of `n` steps followed by an edge. -/
theorem EdgePath.exists_eq_snoc {G : PointedGraph V} {n : ℕ} {w : V} (p : EdgePath G (n + 1) w) :
    ∃ (v : V) (ξ : EdgePath G n v) (i : Fin (G.adj v w)), p = ξ.snoc i :=
  ⟨p.1.1, p.2, p.1.2, rfl⟩

/-- Property. Paths of `n + 1` steps agree exactly when they agree without their last edges and have
the same last edge. -/
theorem EdgePath.snoc_inj {G : PointedGraph V} {n : ℕ} {v w : V} {ξ η : EdgePath G n v}
    {i j : Fin (G.adj v w)} : ξ.snoc i = η.snoc j ↔ ξ = η ∧ i = j := by
  constructor
  · intro h
    have h1 : (⟨v, i⟩ : Σ v : V, Fin (G.adj v w)) = ⟨v, j⟩ := congrArg Sigma.fst h
    obtain rfl : i = j := eq_of_heq (Sigma.mk.inj h1).2
    exact ⟨eq_of_heq (Sigma.mk.inj h).2, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Property. Paths with different last edges or different last but one vertices differ. -/
theorem EdgePath.snoc_ne_of_ne {G : PointedGraph V} {n : ℕ} {v v' w : V} {ξ : EdgePath G n v}
    {η : EdgePath G n v'} {i : Fin (G.adj v w)} {j : Fin (G.adj v' w)} (h : v ≠ v') :
    ξ.snoc i ≠ η.snoc j :=
  fun h1 => h (congrArg (fun p : EdgePath G (n + 1) w => p.1.1) h1)

end Extension

namespace StringAlgebra

variable {G : PointedGraph V} [DecidableEq V]

section Product

variable [∀ w : V, Fintype (Σ v : V, Fin (G.adj v w))] {n : ℕ}

/-- Property. The product `(ξ, η) (η, ζ)` is `(ξ, ζ)`. -/
theorem string_mul_string_same {v : V} (ξ η ζ : EdgePath G n v) :
    string ξ η * string η ζ = string ξ ζ := by
  rw [string, string, ← Pi.single_mul, Matrix.single_mul_single_same, one_mul, string]

/-- Property. The product `(ξ, η) (ξ', η')` vanishes when `η` and `ξ'` are different paths with the
same end. -/
theorem string_mul_string_of_ne {v : V} {ξ η ξ' η' : EdgePath G n v} (h : η ≠ ξ') :
    string ξ η * string ξ' η' = 0 := by
  rw [string, string, ← Pi.single_mul, Matrix.single_mul_single_of_ne _ _ _ _ h, Pi.single_zero]

/-- Property. The product of two pairs of paths with different ends vanishes. -/
theorem string_mul_string_of_end_ne {v w : V} (h : v ≠ w) (ξ η : EdgePath G n v)
    (ξ' η' : EdgePath G n w) : string ξ η * string ξ' η' = 0 := by
  funext u
  rw [Pi.mul_apply, string, string]
  by_cases hu : u = v
  · subst hu
    rw [Pi.single_eq_of_ne h, mul_zero, Pi.zero_apply]
  · rw [Pi.single_eq_of_ne hu, zero_mul, Pi.zero_apply]

omit [∀ w : V, Fintype (Σ v : V, Fin (G.adj v w))] in
/-- Property. The adjoint of `(ξ, η)` is `(η, ξ)`. -/
theorem star_string {v : V} (ξ η : EdgePath G n v) : star (string ξ η) = string η ξ := by
  rw [string, ← Pi.single_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single,
    star_one, string]

end Product

section Finite

variable [Fintype V] {n : ℕ}

/-- Property. Every element is the combination of the pairs `(ξ, η)` with its coefficients. -/
theorem eq_sum_string (x : StringAlgebra G n) :
    x = ∑ v : V, ∑ ξ : EdgePath G n v, ∑ η : EdgePath G n v, x v ξ η • string ξ η := by
  have h (v : V) : ∑ ξ : EdgePath G n v, ∑ η : EdgePath G n v, x v ξ η • string ξ η =
      Pi.single v (x v) := by
    conv_rhs => rw [Matrix.matrix_eq_sum_single (x v)]
    rw [← LinearMap.single_apply ℂ (fun v => Matrix (EdgePath G n v) (EdgePath G n v) ℂ), map_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [LinearMap.single_apply, string, ← Pi.single_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun v _ => h v, Finset.univ_sum_single]

/-- Property. The unit is the sum of the pairs `(ξ, ξ)`. -/
theorem sum_string_self : ∑ v : V, ∑ ξ : EdgePath G n v, string ξ ξ = 1 := by
  rw [eq_sum_string (1 : StringAlgebra G n)]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.sum_eq_single ξ (fun η _ h => by
    rw [Pi.one_apply, Matrix.one_apply_ne h.symm, zero_smul]) fun h => absurd (Finset.mem_univ ξ) h,
    Pi.one_apply, Matrix.one_apply_eq, one_smul]

/-- Property. The dimension is the number of the pairs of paths with a common end. -/
theorem finrank_eq : Module.finrank ℂ (StringAlgebra G n) =
    ∑ v : V, Fintype.card (EdgePath G n v) ^ 2 := by
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, pow_two]

/-- Value. The string algebra of level zero is the field of complex numbers. -/
theorem finrank_zero : Module.finrank ℂ (StringAlgebra G 0) = 1 := by
  rw [finrank_eq, Finset.sum_eq_single G.base]
  · rw [show Fintype.card (EdgePath G 0 G.base) = 1 from
      Fintype.card_eq_one_iff.2 ⟨⟨PUnit.unit, rfl⟩, fun _ => rfl⟩, one_pow]
  · intro v _ h
    rw [show Fintype.card (EdgePath G 0 v) = 0 from
      Fintype.card_eq_zero_iff.2 ⟨fun x => h x.2⟩, zero_pow two_ne_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end Finite

section Values

/-- Value. On the path with three vertices the algebra of level two is `ℂ × ℂ`. -/
theorem finrank_three_two : Module.finrank ℂ (StringAlgebra (dynkinTypeA 3) 2) = 2 := by
  rw [finrank_eq]
  decide

/-- Value. On the path with three vertices the algebra of level three is the algebra of `2 × 2`
matrices. -/
theorem finrank_three_three : Module.finrank ℂ (StringAlgebra (dynkinTypeA 3) 3) = 4 := by
  rw [finrank_eq]
  decide

/-- Value. A double edge gives `2 × 2` matrices at level one. -/
theorem finrank_double_edge : Module.finrank ℂ (StringAlgebra (affineDynkinA 1) 1) = 4 := by
  rw [finrank_eq]
  decide

end Values

section Inclusion

variable [∀ w : V, Fintype (Σ v : V, Fin (G.adj v w))] {n : ℕ}

/-- Property. The coefficient of the image at two paths with the same last edge is the coefficient
at the two paths without their last edge. -/
theorem incl_apply_same (x : StringAlgebra G n) {v w : V} (ξ η : EdgePath G n v)
    (i : Fin (G.adj v w)) : incl G n x w (ξ.snoc i) (η.snoc i) = x v ξ η :=
  Matrix.blockDiagonal'_apply_eq (fun e : (Σ v : V, Fin (G.adj v w)) => x e.1) ⟨v, i⟩ ξ η

/-- Property. The coefficient of the image at two paths with different last edges between the same
vertices is zero. -/
theorem incl_apply_of_ne (x : StringAlgebra G n) {v w : V} (ξ η : EdgePath G n v)
    {i j : Fin (G.adj v w)} (h : i ≠ j) : incl G n x w (ξ.snoc i) (η.snoc j) = 0 :=
  Matrix.blockDiagonal'_apply_ne (fun e : (Σ v : V, Fin (G.adj v w)) => x e.1) (k := ⟨v, i⟩)
    (k' := ⟨v, j⟩) ξ η fun h1 => h (eq_of_heq (Sigma.mk.inj h1).2)

/-- Property. The coefficient of the image at two paths with different last but one vertices is
zero. -/
theorem incl_apply_of_vertex_ne (x : StringAlgebra G n) {v v' w : V} (h : v ≠ v')
    (ξ : EdgePath G n v) (η : EdgePath G n v') (i : Fin (G.adj v w)) (j : Fin (G.adj v' w)) :
    incl G n x w (ξ.snoc i) (η.snoc j) = 0 :=
  Matrix.blockDiagonal'_apply_ne (fun e : (Σ v : V, Fin (G.adj v w)) => x e.1) (k := ⟨v, i⟩)
    (k' := ⟨v', j⟩) ξ η fun h1 => h (congrArg Sigma.fst h1)

/-- Property. When every vertex meets an edge, different elements have different images. -/
theorem incl_injective (h : ∀ v : V, ∃ w : V, G.adj v w ≠ 0) : Function.Injective (incl G n) := by
  intro x y hxy
  funext v
  ext ξ η
  obtain ⟨w, hw⟩ := h v
  have h1 := congrFun (congrFun (congrFun hxy w) (ξ.snoc ⟨0, Nat.pos_of_ne_zero hw⟩))
    (η.snoc ⟨0, Nat.pos_of_ne_zero hw⟩)
  rwa [incl_apply_same, incl_apply_same] at h1

end Inclusion

/-- Property. The coefficient of `(ξ, η)` at two paths with the same end `v`. -/
theorem string_apply_same {n : ℕ} {v : V} (ξ η ξ' η' : EdgePath G n v) :
    string ξ η v ξ' η' = if ξ = ξ' ∧ η = η' then 1 else 0 := by
  rw [string, Pi.single_eq_same, Matrix.single_apply]

/-- Property. The coefficient of `(ξ, η)` at two paths with another end is zero. -/
theorem string_apply_of_ne {n : ℕ} {v w : V} (h : w ≠ v) (ξ η : EdgePath G n v) :
    string ξ η w = 0 := by
  rw [string, Pi.single_eq_of_ne h]

/-- Property. The image of `(ξ, η)` is the sum of the pairs `(ξ e, η e)`, where `e` runs through the
edges at the common end of `ξ` and `η`. -/
theorem incl_string [Fintype V] {n : ℕ} {v : V} (ξ η : EdgePath G n v) :
    incl G n (string ξ η) = ∑ w : V, ∑ i : Fin (G.adj v w), string (ξ.snoc i) (η.snoc i) := by
  funext u
  have h1 : (∑ w : V, ∑ i : Fin (G.adj v w), string (ξ.snoc i) (η.snoc i)) u =
      ∑ i : Fin (G.adj v u), string (ξ.snoc i) (η.snoc i) u := by
    rw [Finset.sum_apply, Finset.sum_eq_single u, Finset.sum_apply]
    · intro w _ hw
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => string_apply_of_ne hw.symm _ _
    · exact fun h => absurd (Finset.mem_univ u) h
  rw [h1]
  ext p q
  obtain ⟨a, ξ', i, rfl⟩ := p.exists_eq_snoc
  obtain ⟨b, η', j, rfl⟩ := q.exists_eq_snoc
  rw [Matrix.sum_apply]
  simp only [string_apply_same]
  by_cases hab : a = b
  · subst hab
    by_cases hva : v = a
    · subst hva
      simp only [EdgePath.snoc_inj]
      by_cases hij : i = j
      · subst hij
        rw [incl_apply_same, string_apply_same, Finset.sum_eq_single i]
        · simp
        · intro k _ hk
          rw [if_neg fun h => hk h.1.2]
        · exact fun h => absurd (Finset.mem_univ i) h
      · rw [incl_apply_of_ne _ _ _ hij]
        refine (Finset.sum_eq_zero fun k _ => if_neg fun h => hij ?_).symm
        rw [← h.1.2, ← h.2.2]
    · rw [Finset.sum_eq_zero fun k _ => if_neg fun h => EdgePath.snoc_ne_of_ne hva h.1]
      by_cases hij : i = j
      · subst hij
        rw [incl_apply_same, string_apply_of_ne (Ne.symm hva), Matrix.zero_apply]
      · rw [incl_apply_of_ne _ _ _ hij]
  · rw [incl_apply_of_vertex_ne _ hab]
    refine (Finset.sum_eq_zero fun k _ => if_neg fun h => hab ?_).symm
    have h2 : v = a := by
      by_contra hva
      exact EdgePath.snoc_ne_of_ne hva h.1
    have h3 : v = b := by
      by_contra hvb
      exact EdgePath.snoc_ne_of_ne hvb h.2
    exact h2.symm.trans h3

section DoubleEdge

/-- The path of one step along the edge `i` of the double edge. -/
def alongEdge (i : Fin 2) : EdgePath (affineDynkinA 1) 1 (1 : Fin 2) :=
  ⟨⟨(0 : Fin 2), i⟩, ⟨PUnit.unit, rfl⟩⟩

/-- Value. On a double edge let `ξ` be the path along the first edge. At two equal paths of two
steps the image of `(ξ, ξ)` has the coefficient one if the path begins with the first edge, and zero
if it begins with the second. -/
theorem incl_string_double_edge (i j : Fin 2) :
    incl (affineDynkinA 1) 1 (string (alongEdge 0) (alongEdge 0)) (0 : Fin 2)
        ⟨⟨(1 : Fin 2), j⟩, alongEdge i⟩ ⟨⟨(1 : Fin 2), j⟩, alongEdge i⟩ =
      if i = 0 then 1 else 0 := by
  refine (incl_apply_same (G := affineDynkinA 1) (w := (0 : Fin 2))
    (string (alongEdge 0) (alongEdge 0)) (alongEdge i) (alongEdge i) j).trans
    ((string_apply_same _ _ _ _).trans (if_congr ?_ rfl rfl))
  revert i
  decide

end DoubleEdge

end StringAlgebra

section MarkovDiagram

open Published.Subfactor

variable [Fintype V]

/-- The graph of `D` with the base vertex `b`. -/
def pointed (D : MarkovDiagram V) (b : V) : PointedGraph V where
  adj := D.adj
  adj_comm := D.adj_comm
  base := b

variable {D : MarkovDiagram V} {b : V}

/-- An edge path from `b`, as a path of the diagram `D` whose paths start at `b`. -/
def levelPath (hb : D.dim b = 1) :
    ∀ (n : ℕ) (v : V), EdgePath (pointed D b) n v → {p : D.LevelPath n // p.last = v}
  | 0, v, ξ => ⟨⟨⟨b, ⟨0, by omega⟩⟩, fun _ => b, fun i => i.elim0, rfl, fun i => i.elim0,
      fun i => i.elim0⟩, ξ.2.symm⟩
  | n + 1, w, ξ => ⟨(levelPath hb n ξ.1.1 ξ.2).1.snoc ⟨ξ.1.1, w, ξ.1.2⟩
      (levelPath hb n ξ.1.1 ξ.2).2.symm, by
        simp [MarkovDiagram.LevelPath.last, MarkovDiagram.LevelPath.snoc]⟩

/-- The last step of the path which belongs to `ξ` is the last edge of `ξ`. -/
theorem levelPath_dart_last (hb : D.dim b = 1) (n : ℕ) (w : V)
    (ξ : EdgePath (pointed D b) (n + 1) w) :
    (levelPath hb (n + 1) w ξ).1.dart (Fin.last n) = ⟨ξ.1.1, w, ξ.1.2⟩ := by
  simp [levelPath, MarkovDiagram.LevelPath.snoc]

/-- Without its last step, the path which belongs to `ξ` is that of `ξ` without its last edge. -/
theorem levelPath_init (hb : D.dim b = 1) (n : ℕ) (w : V)
    (ξ : EdgePath (pointed D b) (n + 1) w) :
    (levelPath hb (n + 1) w ξ).1.init = (levelPath hb n ξ.1.1 ξ.2).1 := by
  simp [levelPath, MarkovDiagram.LevelPath.snoc, MarkovDiagram.LevelPath.init]

theorem levelPath_injective (hb : D.dim b = 1) : ∀ (n : ℕ),
    Function.Injective fun s : Σ v : V, EdgePath (pointed D b) n v => (levelPath hb n s.1 s.2).1
  | 0, ⟨v, ξ⟩, ⟨w, η⟩, _ => by
    obtain rfl : v = w := ξ.2.trans η.2.symm
    exact congrArg (Sigma.mk v) (Subtype.ext rfl)
  | n + 1, ⟨v, ξ⟩, ⟨w, η⟩, h => by
    have h1 := congrArg (fun p : D.LevelPath (n + 1) => p.dart (Fin.last n)) h
    have h2 := congrArg MarkovDiagram.LevelPath.init h
    simp only [levelPath_dart_last, levelPath_init] at h1 h2
    have h3 := levelPath_injective hb n (a₁ := ⟨ξ.1.1, ξ.2⟩) (a₂ := ⟨η.1.1, η.2⟩) h2
    obtain ⟨⟨a, i⟩, ξ⟩ := ξ
    obtain ⟨⟨c, j⟩, η⟩ := η
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj h3
    obtain rfl := eq_of_heq h3
    injection h1 with _ h4 h5
    subst h4
    obtain rfl := eq_of_heq h5
    rfl

theorem levelPath_surjective (hb : D.dim b = 1) (h0 : ∀ v : V, v ≠ b → D.dim v = 0) : ∀ (n : ℕ),
    Function.Surjective fun s : Σ v : V, EdgePath (pointed D b) n v => (levelPath hb n s.1 s.2).1
  | 0, p => by
    have h1 : p.first.1 = b := by
      by_contra h
      have h2 := p.first.2.pos
      rw [h0 _ h] at h2
      exact h2.false
    have h2 : p.first = ⟨b, ⟨0, by omega⟩⟩ := by
      obtain ⟨⟨v, i⟩, _⟩ := p
      obtain rfl : v = b := h1
      refine congrArg (Sigma.mk v) (Fin.ext ?_)
      have := i.2
      omega
    exact ⟨⟨b, ⟨PUnit.unit, rfl⟩⟩, MarkovDiagram.LevelPath.ext_dart h2.symm fun i => i.elim0⟩
  | n + 1, p => by
    obtain ⟨⟨v, ξ⟩, hξ⟩ := levelPath_surjective hb h0 n p.init
    have h1 : v = (p.dart (Fin.last n)).src :=
      (levelPath hb n v ξ).2.symm.trans ((congrArg MarkovDiagram.LevelPath.last hξ).trans
        p.last_init)
    obtain ⟨e, he⟩ : ∃ e : D.Dart, e = p.dart (Fin.last n) := ⟨_, rfl⟩
    rw [← he] at h1
    subst h1
    have h2 := (levelPath_init hb n e.dst ⟨⟨e.src, e.index⟩, ξ⟩).trans hξ
    refine ⟨⟨e.dst, ⟨⟨e.src, e.index⟩, ξ⟩⟩, MarkovDiagram.LevelPath.ext_dart ?_ fun i => ?_⟩
    · exact (congrArg MarkovDiagram.LevelPath.first h2 :)
    · induction i using Fin.lastCases with
      | last => exact (levelPath_dart_last hb n e.dst ⟨⟨e.src, e.index⟩, ξ⟩).trans he
      | cast i => exact congrArg (fun q : D.LevelPath n => q.dart i) h2

/-- The edge paths from `b` to the vertices of the graph are the paths of the diagram. -/
noncomputable def pathEquiv (hb : D.dim b = 1) (h0 : ∀ v : V, v ≠ b → D.dim v = 0) (n : ℕ) :
    (Σ v : V, EdgePath (pointed D b) n v) ≃ D.LevelPath n :=
  Equiv.ofBijective _ ⟨levelPath_injective hb n, levelPath_surjective hb h0 n⟩

variable [DecidableEq V] [∀ w : V, Fintype (Σ v : V, Fin ((pointed D b).adj v w))]

omit [∀ w : V, Fintype (Σ v : V, Fin ((pointed D b).adj v w))] in
/-- The entry of the block matrix at two paths with a common end. -/
theorem blockDiagonal_apply_same (hb : D.dim b = 1) (h0 : ∀ v : V, v ≠ b → D.dim v = 0) {n : ℕ}
    (x : StringAlgebra (pointed D b) n) (v : V) (ξ η : EdgePath (pointed D b) n v) :
    Matrix.reindex (pathEquiv hb h0 n) (pathEquiv hb h0 n) (Matrix.blockDiagonal' x)
      (levelPath hb n v ξ).1 (levelPath hb n v η).1 = x v ξ η := by
  have h (ξ : EdgePath (pointed D b) n v) :
      (pathEquiv hb h0 n).symm (levelPath hb n v ξ).1 = ⟨v, ξ⟩ :=
    (pathEquiv hb h0 n).symm_apply_apply ⟨v, ξ⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, h, h, Matrix.blockDiagonal'_apply_eq]

omit [∀ w : V, Fintype (Σ v : V, Fin ((pointed D b).adj v w))] in
/-- The entry of the block matrix at two paths with different ends. -/
theorem blockDiagonal_apply_ne (hb : D.dim b = 1) (h0 : ∀ v : V, v ≠ b → D.dim v = 0) {n : ℕ}
    (x : StringAlgebra (pointed D b) n) {p q : D.LevelPath n} (h : p.last ≠ q.last) :
    Matrix.reindex (pathEquiv hb h0 n) (pathEquiv hb h0 n) (Matrix.blockDiagonal' x) p q = 0 := by
  obtain ⟨⟨v, ξ⟩, rfl⟩ := (pathEquiv hb h0 n).surjective p
  obtain ⟨⟨w, η⟩, rfl⟩ := (pathEquiv hb h0 n).surjective q
  have h1 : v ≠ w := fun h1 => h (by
    subst h1
    exact (levelPath hb n v ξ).2.trans (levelPath hb n v η).2.symm)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_ne _ _ _ h1]

/-- **The two path algebras.** The string algebra of the graph with the base vertex `b` is the path
algebra of the diagram. The coefficient of a pair of paths becomes the entry at these paths. -/
noncomputable def toPathAlgebra (hb : D.dim b = 1) (h0 : ∀ v : V, v ≠ b → D.dim v = 0) (n : ℕ) :
    StringAlgebra (pointed D b) n ≃⋆ₐ[ℂ] D.pathAlgebra n where
  toFun x := ⟨Matrix.reindex (pathEquiv hb h0 n) (pathEquiv hb h0 n) (Matrix.blockDiagonal' x),
    fun _ _ h => blockDiagonal_apply_ne hb h0 x h⟩
  invFun y v := fun ξ η => y.1 (levelPath hb n v ξ).1 (levelPath hb n v η).1
  left_inv x := by
    funext v ξ η
    exact blockDiagonal_apply_same hb h0 x v ξ η
  right_inv y := by
    refine Subtype.ext (Matrix.ext fun p q => ?_)
    by_cases h : p.last = q.last
    · obtain ⟨⟨v, ξ⟩, rfl⟩ := (pathEquiv hb h0 n).surjective p
      obtain ⟨⟨w, η⟩, rfl⟩ := (pathEquiv hb h0 n).surjective q
      obtain rfl : v = w := (levelPath hb n v ξ).2.symm.trans (h.trans (levelPath hb n w η).2)
      exact blockDiagonal_apply_same hb h0 _ v ξ η
    · exact (blockDiagonal_apply_ne hb h0 _ h).trans (y.2 p q h).symm
  map_mul' x y := by
    refine Subtype.ext ?_
    change Matrix.reindex _ _ (Matrix.blockDiagonal' (x * y)) =
      Matrix.reindex _ _ (Matrix.blockDiagonal' x) * Matrix.reindex _ _ (Matrix.blockDiagonal' y)
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv]
    exact congrArg (fun M => Matrix.submatrix M _ _) (Matrix.blockDiagonal'_mul x y)
  map_add' x y := Subtype.ext (congrArg (Matrix.reindex _ _) (Matrix.blockDiagonal'_add x y))
  map_smul' c x := Subtype.ext (congrArg (Matrix.reindex _ _) (Matrix.blockDiagonal'_smul c x))
  map_star' x := Subtype.ext (congrArg (Matrix.reindex _ _)
    (Matrix.blockDiagonal'_conjTranspose x).symm)

/-- The entry of the image of `x` at two paths with a common end is the coefficient of this pair. -/
theorem toPathAlgebra_apply (hb : D.dim b = 1) (h0 : ∀ v : V, v ≠ b → D.dim v = 0) {n : ℕ}
    (x : StringAlgebra (pointed D b) n) (v : V) (ξ η : EdgePath (pointed D b) n v) :
    (toPathAlgebra hb h0 n x).1 (levelPath hb n v ξ).1 (levelPath hb n v η).1 = x v ξ η :=
  blockDiagonal_apply_same hb h0 x v ξ η

/-- The isomorphisms carry the map from level `n` to level `n + 1` of the string algebras to the
inclusion of the path algebras. -/
theorem toPathAlgebra_incl (hb : D.dim b = 1) (h0 : ∀ v : V, v ≠ b → D.dim v = 0) (n : ℕ)
    (x : StringAlgebra (pointed D b) n) :
    toPathAlgebra hb h0 (n + 1) (StringAlgebra.incl (pointed D b) n x) =
      D.inclusion n (toPathAlgebra hb h0 n x) := by
  refine Subtype.ext (Matrix.ext fun p q => ?_)
  obtain ⟨⟨w, ξ⟩, rfl⟩ := (pathEquiv hb h0 (n + 1)).surjective p
  obtain ⟨⟨w', η⟩, rfl⟩ := (pathEquiv hb h0 (n + 1)).surjective q
  change _ = D.extendMatrix n (toPathAlgebra hb h0 n x).1 (levelPath hb (n + 1) w ξ).1
    (levelPath hb (n + 1) w' η).1
  rw [MarkovDiagram.extendMatrix, levelPath_dart_last, levelPath_dart_last, levelPath_init,
    levelPath_init]
  by_cases hw : w = w'
  · subst hw
    refine (toPathAlgebra_apply hb h0 _ w ξ η).trans ?_
    obtain ⟨⟨v, i⟩, ξ⟩ := ξ
    obtain ⟨⟨v', j⟩, η⟩ := η
    split_ifs with h
    · injection h with h1 _ h3
      dsimp only at h1 h3
      subst h1
      obtain rfl := eq_of_heq h3
      exact (Matrix.blockDiagonal'_apply_eq
        (fun e : (Σ v : V, Fin ((pointed D b).adj v w)) => x e.1) ⟨v, i⟩ ξ η).trans
          (toPathAlgebra_apply hb h0 x v ξ η).symm
    · refine Matrix.blockDiagonal'_apply_ne
        (fun e : (Σ v : V, Fin ((pointed D b).adj v w)) => x e.1) (k := ⟨v, i⟩) (k' := ⟨v', j⟩)
        ξ η fun h1 => h ?_
      obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
      obtain rfl := eq_of_heq h1
      rfl
  · rw [if_neg fun h => hw (congrArg BipartiteMultigraph.Dart.dst h)]
    exact blockDiagonal_apply_ne hb h0 _ fun h1 =>
      hw ((levelPath hb (n + 1) w ξ).2.symm.trans (h1.trans (levelPath hb (n + 1) w' η).2))

/-- Property. For a finite bipartite graph with a Perron–Frobenius eigenvector, in which the paths
start at the vertex `b`, the string algebra of each level is the path algebra of this level, and the
embeddings in the next level agree. -/
theorem exists_starAlgEquiv_pathAlgebra (hb : D.dim b = 1)
    (h0 : ∀ v : V, v ≠ b → D.dim v = 0) :
    ∃ φ : ∀ n : ℕ, StringAlgebra (pointed D b) n ≃⋆ₐ[ℂ] D.pathAlgebra n,
      ∀ (n : ℕ) (x : StringAlgebra (pointed D b) n),
        φ (n + 1) (StringAlgebra.incl (pointed D b) n x) = D.inclusion n (φ n x) :=
  ⟨toPathAlgebra hb h0, toPathAlgebra_incl hb h0⟩

end MarkovDiagram

end Published.PathAlgebra
