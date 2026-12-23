import Canon.PlanarAlgebra.GraphPlanarAlgebra
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Path algebras

A finite bipartite multigraph, read again and again in alternating directions, is the Bratteli
diagram of a tower of finite-dimensional algebras. The algebra of level `n` has one matrix unit for
each pair of paths of `n` steps with a common end. A Perron–Frobenius eigenvector of the graph gives
the tower its Markov trace and its Jones projections, which satisfy the relations of Temperley and
Lieb.

The paths start at an extra vertex `⋆`, from which a given number of edges leads to each even
vertex. If there is one such edge, to a vertex `v`, then these are the paths which start at `v`.

## Main definitions

* `MarkovDiagram`: a graph with the edges from `⋆` and a normalised Perron–Frobenius eigenvector.
* `MarkovDiagram.LevelPath`: the paths of a level.
* `MarkovDiagram.pathAlgebra`: the path algebra of a level.
* `MarkovDiagram.inclusion`: the inclusion of a level in the next one.
* `MarkovDiagram.generator`: the generators of Temperley and Lieb.
* `MarkovDiagram.jonesProjection`: the Jones projections.
* `MarkovDiagram.pathWeight`, `MarkovDiagram.markovTrace`: the weights of the paths and the Markov
  trace.
-/

universe u

namespace Published.Subfactor

/-- The data of a tower of path algebras: a finite bipartite multigraph, the number `dim v` of edges
which join an extra vertex `⋆` to a vertex `v`, all on the even side, and a positive eigenvector
`weight` of the adjacency matrix for the eigenvalue `modulus`, scaled so that the sum of the
products `dim v * weight v` is one.

The first algebra of the tower is the sum of the matrix algebras of the sizes `dim v`, and
`weight v` is the trace of a minimal projection in the summand of `v`.

See more: jones-penneys-embedding-theorem-finite p.13
See more: jones-penneys-embedding-theorem-finite p.15
Convention: the graph may be disconnected, and `dim` may vanish at an even vertex, which then occurs in the later algebras only; the source has connected graphs and positive sizes. -/
structure MarkovDiagram (V : Type u) [Fintype V] extends BipartiteMultigraph V where
  /-- The number of edges from `⋆` to a vertex. -/
  dim : V → ℕ
  /-- The edges from `⋆` lead to even vertices. -/
  side_of_dim_ne_zero : ∀ v, dim v ≠ 0 → side v = false
  /-- The eigenvalue, the square root of the index. -/
  modulus : ℝ
  /-- The eigenvector. -/
  weight : V → ℝ
  /-- The eigenvector is positive and belongs to the positive eigenvalue `modulus`. -/
  isPerronFrobenius : toBipartiteMultigraph.IsPerronFrobenius modulus weight
  /-- The unit of the first algebra has trace one. -/
  sum_dim_mul_weight : ∑ v, (dim v : ℝ) * weight v = 1

namespace MarkovDiagram

variable {V : Type u} [Fintype V] (D : MarkovDiagram V)

/-- The paths of level `n`: an edge from `⋆` to a vertex of the graph, followed by `n` steps along
edges of the graph. The step `i` leads from `vertex i` to `vertex (i + 1)`.

See more: jones-penneys-embedding-theorem-finite p.14 -/
@[ext]
structure LevelPath (n : ℕ) where
  /-- The edge from `⋆`. -/
  first : Σ v : V, Fin (D.dim v)
  /-- The vertices after `⋆`. -/
  vertex : Fin (n + 1) → V
  /-- The steps. -/
  dart : Fin n → D.Dart
  vertex_zero : vertex 0 = first.1
  src_dart : ∀ i, (dart i).src = vertex i.castSucc
  dst_dart : ∀ i, (dart i).dst = vertex i.succ

variable {D} {n : ℕ}

theorem finite_dart : Finite D.Dart :=
  Finite.of_injective
    (fun e : D.Dart => (⟨e.src, e.dst, e.index⟩ : Σ v w : V, Fin (D.adj v w)))
    fun e f h => by
      cases e
      cases f
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simpa using h

namespace LevelPath

instance : Finite (D.LevelPath n) := by
  have := finite_dart (D := D)
  exact Finite.of_injective (fun p : D.LevelPath n => (p.first, p.vertex, p.dart))
    fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact LevelPath.ext h.1 h.2.1 h.2.2

noncomputable instance : Fintype (D.LevelPath n) := Fintype.ofFinite _

noncomputable instance : DecidableEq (D.LevelPath n) := Classical.decEq _

/-- A path is determined by its edge from `⋆` and its steps. -/
theorem ext_dart {p q : D.LevelPath n} (h₀ : p.first = q.first) (h : ∀ i, p.dart i = q.dart i) :
    p = q := by
  refine LevelPath.ext h₀ (funext fun i => ?_) (funext h)
  induction i using Fin.cases with
  | zero => rw [p.vertex_zero, q.vertex_zero, h₀]
  | succ i => rw [← p.dst_dart, ← q.dst_dart, h]

/-- The vertex at which a path ends. -/
def last (p : D.LevelPath n) : V := p.vertex (Fin.last n)

/-- The path without its last step. -/
def init (p : D.LevelPath (n + 1)) : D.LevelPath n where
  first := p.first
  vertex i := p.vertex i.castSucc
  dart i := p.dart i.castSucc
  vertex_zero := p.vertex_zero
  src_dart i := p.src_dart i.castSucc
  dst_dart i := p.dst_dart i.castSucc

theorem last_init (p : D.LevelPath (n + 1)) : p.init.last = (p.dart (Fin.last n)).src :=
  (p.src_dart (Fin.last n)).symm

/-- The path with one more step. -/
def snoc (p : D.LevelPath n) (e : D.Dart) (h : e.src = p.last) : D.LevelPath (n + 1) where
  first := p.first
  vertex := Fin.snoc (α := fun _ => V) p.vertex e.dst
  dart := Fin.snoc (α := fun _ => D.Dart) p.dart e
  vertex_zero := by
    have h₀ : (0 : Fin (n + 2)) = Fin.castSucc 0 := rfl
    rw [h₀, Fin.snoc_castSucc, p.vertex_zero]
  src_dart i := by
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.snoc_castSucc, h]; rfl
    | cast i => rw [Fin.snoc_castSucc, Fin.snoc_castSucc, p.src_dart]
  dst_dart i := by
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
    | cast i => rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, p.dst_dart]

open Classical in
/-- A sum over the paths with a given last step is a sum over the paths which can be followed by
this step. -/
theorem sum_init (e : D.Dart) (f : D.LevelPath n → ℂ) (hf : ∀ s, s.last ≠ e.src → f s = 0) :
    ∑ r : D.LevelPath (n + 1), (if r.dart (Fin.last n) = e then f r.init else 0) = ∑ s, f s := by
  rw [← Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ {s | s.last = e.src})
    fun s _ hs => hf s (by simpa using hs)]
  refine Finset.sum_bij' (fun r _ => r.init)
    (fun s hs => s.snoc e (Finset.mem_filter.1 hs).2.symm) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [r.last_init, hr]
  · intro s hs
    simp [snoc]
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ext_dart rfl fun i => ?_
    induction i using Fin.lastCases with
    | last => simp [snoc, hr]
    | cast i => simp [snoc, init]
  · intro s hs
    exact ext_dart rfl fun i => by simp [snoc, init]
  · intro r hr
    rfl

/-- Two paths agree except at the steps `i` and `i + 1`, and each of them takes at the step `i + 1`
the edge of its step `i` back. -/
def Related (i : Fin (n + 1)) (p q : D.LevelPath (n + 2)) : Prop :=
  p.first = q.first ∧ (∀ j, j ≠ i.castSucc → j ≠ i.succ → p.dart j = q.dart j) ∧
    p.dart i.succ = (p.dart i.castSucc).rev ∧ q.dart i.succ = (q.dart i.castSucc).rev

/-- Such paths visit the same vertices, except between the steps `i` and `i + 1`. -/
theorem Related.vertex_eq {i : Fin (n + 1)} {p q : D.LevelPath (n + 2)} (h : Related i p q)
    {j : Fin (n + 3)} (hj : j ≠ i.castSucc.succ) : p.vertex j = q.vertex j := by
  obtain ⟨h₀, h, hp, hq⟩ := h
  have aux : ∀ k, k ≠ i.castSucc.succ → k ≠ i.succ.succ → p.vertex k = q.vertex k := by
    intro k hk hk'
    induction k using Fin.cases with
    | zero => rw [p.vertex_zero, q.vertex_zero, h₀]
    | succ k =>
      rw [← p.dst_dart, ← q.dst_dart, h k (fun e => hk (e ▸ rfl)) fun e => hk' (e ▸ rfl)]
  by_cases hj' : j = i.succ.succ
  · rw [hj', ← p.dst_dart, ← q.dst_dart, hp, hq]
    change (p.dart _).src = (q.dart _).src
    rw [p.src_dart, q.src_dart]
    exact aux _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
  · exact aux j hj hj'

end LevelPath

variable (D) (n)

/-- The path algebra of level `n`: the matrices, with rows and columns indexed by the paths of level
`n`, whose entry at two paths is zero unless they end at the same vertex. The matrix unit at two
paths `p` and `q` with the same end is the loop at `⋆` which runs through `p` and back through `q`.

See more: jones-penneys-embedding-theorem-finite p.14 -/
noncomputable def pathAlgebra : StarSubalgebra ℂ (Matrix (D.LevelPath n) (D.LevelPath n) ℂ) where
  carrier := {x | ∀ p q, p.last ≠ q.last → x p q = 0}
  mul_mem' {x y} hx hy p q h := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : p.last = r.last
    · rw [hy r q (hr ▸ h), mul_zero]
    · rw [hx p r hr, zero_mul]
  add_mem' {x y} hx hy p q h := by
    rw [Matrix.add_apply, hx p q h, hy p q h, add_zero]
  algebraMap_mem' c p q h := by
    rw [Matrix.algebraMap_matrix_apply, if_neg]
    rintro rfl
    exact h rfl
  star_mem' {x} hx p q h := by
    rw [Matrix.star_apply, hx q p (Ne.symm h), star_zero]

open Classical in
/-- The matrix with the entry of `x` at two paths which differ in their first `n` steps only, and
zero at all other paths. -/
noncomputable def extendMatrix (x : Matrix (D.LevelPath n) (D.LevelPath n) ℂ) :
    Matrix (D.LevelPath (n + 1)) (D.LevelPath (n + 1)) ℂ := fun p q =>
  if p.dart (Fin.last n) = q.dart (Fin.last n) then x p.init q.init else 0

variable {D n} in
theorem extendMatrix_one : D.extendMatrix n 1 = 1 := by
  classical
  ext p q
  rw [extendMatrix, Matrix.one_apply, Matrix.one_apply, ← ite_and]
  refine if_congr ⟨fun h => ?_, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩ rfl rfl
  refine LevelPath.ext_dart (congrArg LevelPath.first h.2 :) fun i => ?_
  induction i using Fin.lastCases with
  | last => exact h.1
  | cast i => exact congrFun (congrArg LevelPath.dart h.2) i

variable {D n} in
theorem extendMatrix_mul {x : Matrix (D.LevelPath n) (D.LevelPath n) ℂ} (hx : x ∈ D.pathAlgebra n)
    (y : Matrix (D.LevelPath n) (D.LevelPath n) ℂ) :
    D.extendMatrix n (x * y) = D.extendMatrix n x * D.extendMatrix n y := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [extendMatrix]
  split_ifs with h
  · rw [Matrix.mul_apply, ← LevelPath.sum_init (p.dart (Fin.last n))]
    · refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r.dart (Fin.last n) = p.dart (Fin.last n)
      · rw [if_pos hr, if_pos hr.symm, if_pos (hr.trans h)]
      · rw [if_neg hr, if_neg (Ne.symm hr), zero_mul]
    · intro s hs
      rw [hx _ _ (by rw [LevelPath.last_init]; exact hs.symm), zero_mul]
  · refine (Finset.sum_eq_zero fun r _ => ?_).symm
    by_cases hr : p.dart (Fin.last n) = r.dart (Fin.last n)
    · rw [if_neg fun h' => h (hr.trans h'), mul_zero]
    · rw [if_neg hr, zero_mul]

variable {D n} in
theorem extendMatrix_mem (x : Matrix (D.LevelPath n) (D.LevelPath n) ℂ) :
    D.extendMatrix n x ∈ D.pathAlgebra (n + 1) := by
  intro p q h
  refine if_neg fun h' => h ?_
  change p.vertex (Fin.last n).succ = q.vertex (Fin.last n).succ
  rw [← p.dst_dart, ← q.dst_dart, h']

open Classical in
/-- The inclusion of the path algebra of level `n` in that of level `n + 1`: the image of `x` leaves
the last step of a path as it is and acts on the steps before it as `x` does.

See more: jones-penneys-embedding-theorem-finite p.14 -/
noncomputable def inclusion : D.pathAlgebra n →⋆ₐ[ℂ] D.pathAlgebra (n + 1) :=
  { AlgHom.ofLinearMap
      { toFun x := ⟨D.extendMatrix n x, extendMatrix_mem x.1⟩
        map_add' x y := by
          refine Subtype.ext (Matrix.ext fun p q => ?_)
          change ite _ _ _ = (D.extendMatrix n x.1 + D.extendMatrix n y.1) p q
          rw [Matrix.add_apply, extendMatrix, extendMatrix]
          split_ifs
          · rfl
          · rw [add_zero]
        map_smul' c x := by
          refine Subtype.ext (Matrix.ext fun p q => ?_)
          change ite _ _ _ = (c • D.extendMatrix n x.1) p q
          rw [Matrix.smul_apply, extendMatrix]
          split_ifs
          · rfl
          · rw [smul_zero] }
      (Subtype.ext extendMatrix_one) fun x y => Subtype.ext (extendMatrix_mul x.2 y.1) with
    map_star' x := by
      refine Subtype.ext (Matrix.ext fun p q => ?_)
      change ite _ _ _ = star (D.extendMatrix n x.1 q p)
      rw [extendMatrix, apply_ite star, star_zero]
      exact if_congr eq_comm rfl rfl }

open Classical in
/-- The generator of Temperley and Lieb which acts on the steps `i` and `i + 1` of the paths of
level `n + 2`, with loop value `modulus`. Its entry at two paths is zero unless they agree at all
other steps and both come back, after these two steps, to the vertex `z` before them; if `a` and `b`
are the vertices which the two paths visit in between, then the entry is `√(λ a * λ b) / λ z`, where
`λ` is the eigenvector.

See more: jones-penneys-embedding-theorem-finite p.16
Convention: the steps are counted from zero, and the generator is given in each algebra which contains it; the source has `F n` with `n = i + 1` in the first such algebra. -/
noncomputable def generator (i : Fin (n + 1)) : D.pathAlgebra (n + 2) :=
  ⟨fun p q =>
    if LevelPath.Related i p q then
      (√(D.weight (p.dart i.castSucc).dst * D.weight (q.dart i.castSucc).dst) /
        D.weight (p.dart i.castSucc).src : ℝ)
    else 0,
    fun _ _ h => if_neg fun h' => h (h'.vertex_eq (by simp [Fin.ext_iff]; omega))⟩

/-- The Jones projection at the steps `i` and `i + 1` of the paths of level `n + 2`: the generator
of Temperley and Lieb divided by its loop value.

See more: jones-penneys-embedding-theorem-finite p.5
See more: jones-penneys-embedding-theorem-finite p.16 -/
noncomputable def jonesProjection (i : Fin (n + 1)) : D.pathAlgebra (n + 2) :=
  (D.modulus⁻¹ : ℂ) • D.generator n i

variable {D n} in
/-- The weight of a path of level `n`, which is the trace of its diagonal matrix unit: the entry of
the eigenvector at the last vertex, divided by the `n`-th power of the modulus.

See more: jones-penneys-embedding-theorem-finite p.15 -/
noncomputable def pathWeight (p : D.LevelPath n) : ℝ := D.weight p.last / D.modulus ^ n

/-- The Markov trace on the path algebra of level `n`: the sum of the diagonal entries, each
multiplied by the weight of its path.

See more: jones-penneys-embedding-theorem-finite p.15 -/
noncomputable def markovTrace : D.pathAlgebra n →ₗ[ℂ] ℂ where
  toFun x := ∑ p, (pathWeight p : ℂ) * x.1 p p
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

end MarkovDiagram

end Published.Subfactor
