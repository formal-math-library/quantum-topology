/-
Orderings of the simplices of a triangulation that agree with the orientation of a manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.Euclidean
import Canon.Triangulation.Simplex

/-!
# Positive orderings of the simplices of a triangulation

An ordering `s₀, …, s_d` of the vertices of a simplex of a triangulated oriented manifold `M` is
positive when the affine coordinates of the open simplex with respect to `s₁ - s₀, …, s_d - s₀`
are an orientation-preserving parametrisation of a part of `M`.  The same is said through a map
of `M` to the triangulated space, for triangulations of a manifold with a collapsed side.

## Main definitions

* `TriangulationB.openSimplex d`: the open simplex of dimension `d` in `ℝᵈ`.
* `TriangulationB.IsPositiveOrdering`: the ordering of a simplex of a triangulated manifold
  agrees with the orientation.
* `TriangulationB.IsPositiveOrderingOver`: the same through a map of the manifold to the
  triangulated space.
* `TriangulationB.IsSmoothlyOrientable`: every simplex of the top dimension has such an ordering.
-/

open scoped Manifold

namespace TriangulationB

/-- The open standard simplex of dimension `d` in `ℝᵈ`: the points with positive coordinates of
sum less than one. -/
def openSimplex (d : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{t | (∀ i, 0 < t i) ∧ ∑ i, t i < 1}, by
    have h : {t : EuclideanSpace ℝ (Fin d) | (∀ i, 0 < t i) ∧ ∑ i, t i < 1} =
        (⋂ i, {t | 0 < t i}) ∩ {t | ∑ i, t i < 1} := by ext; simp
    rw [h]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (PiLp.continuous_apply 2 _ i)).inter
      (isOpen_lt (continuous_finsetSum _ fun i _ => PiLp.continuous_apply 2 _ i)
        continuous_const)⟩

/-- The barycentric coordinates of a point of the open simplex: `1 - ∑ t` at the vertex `0` and
`t i` at the vertex `i + 1`. -/
noncomputable def barycentric {d : ℕ} (t : openSimplex d) : stdSimplex ℝ (Fin (d + 1)) :=
  ⟨Fin.cons (1 - ∑ i, t.1 i) fun i => t.1 i, fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using t.2.2.le
    · simpa using (t.2.1 j).le, by simp [Fin.sum_univ_succ]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {X : Type*} [TopologicalSpace X]

/-- Let `π : M → X` be a map from a manifold oriented by `o` to the triangulated space `X`.  The
ordering `s 0, …, s d` is *positive over* `π` when it lists distinct vertices that span a simplex
and the open simplex is the image under `π` of an orientation-preserving parametrisation `F`: the
point `t` of the open standard simplex of `ℝᵈ` goes to a point of `M` over the point of `X` with
barycentric coordinate `t i` at `s (i + 1)` and `1 - ∑ t` at `s 0`.  The map `π` is the identity
for a triangulated manifold and, for a cobordism with a collapsed side, the collapse. -/
def IsPositiveOrderingOver (o : Manifold.Orientation I M) (π : M → X) (T : TriangulationB X)
    {d : ℕ} (s : Fin (d + 1) → Fin T.numVertices) : Prop :=
  Function.Injective s ∧
    ∃ (hs : Finset.univ.image s ∈ T.faces) (F : openSimplex d → M),
      (∀ t, π (F t) = T.toHomeomorph ⟨stdSimplex.map s (barycentric t),
        T.complex.map_mem_realization s hs (fun j => Finset.mem_image_of_mem s (Finset.mem_univ j))
          (barycentric t)⟩) ∧
      ((Manifold.Orientation.euclidean d).restrictOpens (openSimplex d)).Preserves o F

/-- Let `T` be a triangulation of a manifold `M` oriented by `o`.  The ordering `s 0, …, s d` of
the vertices of a simplex is *positive* when the orientation that it gives to the simplex, for
which the affine coordinates along `s 1 - s 0, …, s d - s 0` are positive, is the one induced by
`o`.  On a closed manifold the signs that tell which top simplices have a positive increasing order
are an orientation of `T`, so that the two top simplices on every simplex of codimension one induce
opposite signs on it: `TriangulationB.exists_orientation_sign_eq_one_iff_isPositiveOrdering`.

See more: barrett-westbury-pl-invariants p.3
See more: kirillov-balsam-turaev-viro-extended-tqft p.24
Convention: the affine coordinates of the open simplex are a parametrisation with invertible derivative, so only simplices of the dimension of `M` have positive orderings, and a triangulation is compared with the smooth structure on open simplices of top dimension only. -/
def IsPositiveOrdering (o : Manifold.Orientation I M) (T : TriangulationB M) {d : ℕ}
    (s : Fin (d + 1) → Fin T.numVertices) : Prop :=
  T.IsPositiveOrderingOver o id s

/-- A triangulation of dimension `d` is compatible with the smooth oriented manifold over it:
every simplex has at most `d + 1` vertices, and every one with `d + 1` vertices has a positive
ordering. -/
def IsSmoothlyOrientable (o : Manifold.Orientation I M) (π : M → X) (T : TriangulationB X)
    (d : ℕ) : Prop :=
  ∀ s ∈ T.faces, s.card ≤ d + 1 ∧ (s.card = d + 1 →
    ∃ v : Fin (d + 1) → Fin T.numVertices, Finset.univ.image v = s ∧ IsPositiveOrderingOver o π T v)

end TriangulationB
