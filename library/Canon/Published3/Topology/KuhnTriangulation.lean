/-
The Kuhn (Freudenthal) triangulation of the cube lattice.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.UnitInterval

/-!
# The Kuhn triangulation of the cube lattice

The unit cubes of the lattice `ℤ^n` are cut into `n!` simplices each, one for every order in which
the coordinates can be raised from `0` to `1`. These simplices fit together along the faces of the
cubes, and give a triangulation of `ℝ^n` whose vertices are the lattice points.

## Main definitions

* `Published3.kuhnTriangulation ι`: the triangulation of `ℝ^ι`, as an abstract simplicial complex.
* `Published3.kuhnBox ι N`: its part in the box `[0, N]^ι`.
* `Published3.kuhnVertex π j`: the vertices of the simplex of the unit cube given by the
  permutation `π`.
* `Published3.kuhnSimplex π`: this simplex, as a subset of `ℝ^n`.
* `Published3.kuhnMap π`: the affine map from the standard simplex onto it.

## See more

* H. Freudenthal, *Simplizialzerlegungen von beschränkter Flachheit*, Ann. of Math. 43 (1942)
* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Develop. 4 (1960)
-/

noncomputable section

namespace Published3

/-- The **Kuhn triangulation** (Freudenthal triangulation) of `ℝ^ι`, as an abstract simplicial
complex. The vertices are the lattice points, and a nonempty finite set of them is a simplex if it
is totally ordered by the coordinatewise order and no two of its points differ by more than `1` in
a coordinate. So an `m`-simplex is a sequence `v⁰ > v¹ > ⋯ > vᵐ` with `|v⁰ - vᵐ|_∞ ≤ 1`.

See more: standard textbooks
Convention: the set `ι` of coordinates need not be finite; the source has `ι = {1, …, N}`. -/
def kuhnTriangulation (ι : Type*) : AbstractSimplicialComplex (ι → ℤ) where
  faces := {s | s.Nonempty ∧ ∀ v ∈ s, ∀ w ∈ s, (v ≤ w ∨ w ≤ v) ∧ ∀ i, |v i - w i| ≤ 1}
  isRelLowerSet_faces := fun _ ⟨h₀, h⟩ ↦
    ⟨h₀, fun _ hts ht ↦ ⟨ht, fun v hv w hw ↦ h v (hts hv) w (hts hw)⟩⟩
  singleton_mem v := by simp

/-- The **Kuhn triangulation of the box** `[0, N]^ι`: the part of the Kuhn triangulation of `ℝ^ι`
whose vertices are the lattice points with coordinates `0, 1, …, N`. For `N = 1` this is the
triangulation of the unit cube.

See more: standard textbooks -/
def kuhnBox (ι : Type*) (N : ℕ) : AbstractSimplicialComplex (ι → Fin (N + 1)) where
  faces := {s | s.map (Fin.valEmbedding.trans Nat.castEmbedding).arrowCongrRight ∈
    (kuhnTriangulation ι).faces}
  isRelLowerSet_faces := fun _ hs ↦ ⟨Finset.map_nonempty.1 hs.1, fun _ hts ht ↦
    ((kuhnTriangulation ι).isRelLowerSet_faces hs).2 (Finset.map_subset_map.2 hts) (ht.map)⟩
  singleton_mem v := by
    rw [Set.mem_ofPred_eq, Finset.map_singleton]
    exact (kuhnTriangulation ι).singleton_mem _

variable {n : ℕ}

/-- The vertices `0, e_{π 0}, e_{π 0} + e_{π 1}, …, (1, …, 1)` of the simplex of the Kuhn
triangulation of the unit cube that belongs to the permutation `π`: in the vertex number `j` the
coordinates `π 0, …, π (j - 1)` are `1` and the others are `0`.

See more: standard notion (H. W. Kuhn's triangulation of the cube by permutations) -/
def kuhnVertex (π : Equiv.Perm (Fin n)) (j : Fin (n + 1)) : Fin n → ℤ :=
  fun i ↦ if (π.symm i).castSucc < j then 1 else 0

/-- The simplex of the Kuhn triangulation of the unit cube that belongs to the permutation `π`: the
set of the points of the cube whose coordinates decrease along `π`, that is,
`1 ≥ x_{π 0} ≥ x_{π 1} ≥ ⋯ ≥ x_{π (n - 1)} ≥ 0`. These are the `n!` simplices into which the unit
cube breaks.

See more: standard textbooks -/
def kuhnSimplex (π : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc 0 1) ∧ Antitone (x ∘ π)}

/-- The affine map from the standard `n`-simplex to the unit cube that sends the vertices of the
standard simplex, in their order, to the vertices `0, e_{π 0}, e_{π 0} + e_{π 1}, …` of the simplex
that belongs to `π`.

See more: standard textbooks -/
def kuhnMap (π : Equiv.Perm (Fin n)) : C(stdSimplex ℝ (Fin (n + 1)), Fin n → unitInterval) where
  toFun t i := ⟨∑ j, t j * kuhnVertex π j i, Finset.sum_nonneg fun j _ ↦
    mul_nonneg (t.2.1 j) (by unfold kuhnVertex; split_ifs <;> simp),
    (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (t.2.1 j)
      (by unfold kuhnVertex; split_ifs <;> simp)).trans_eq t.2.2⟩
  continuous_toFun := by
    refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    exact continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp continuous_subtype_val).mul continuous_const

end Published3
