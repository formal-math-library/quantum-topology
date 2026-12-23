import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The infinite Grassmannian `G_n(ℝ^∞) = BO(n)`

`TopCat.infiniteGrassmannian n` is the space of the linear subspaces of dimension `n` of `ℝ^∞`,
the space of finitely supported sequences of real numbers. It is the union of the Grassmannians
`G_n(ℝ^q)` of the `n`-planes of `ℝ^q`, each with the quotient topology of the Stiefel manifold
`V_n(ℝ^q)` of orthonormal frames, and it carries the topology of the union: a set of planes is
open exactly when the frames of each `V_n(ℝ^q)` whose span lies in it form an open set.
-/

namespace TopCat

/-- The inclusion `ℝ^q → ℝ^∞` of the first `q` coordinates: a vector `(x_0, …, x_{q-1})` goes to
the sequence `(x_0, …, x_{q-1}, 0, 0, …)`. -/
noncomputable def finiteCoordinates (q : ℕ) : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  (Finsupp.lmapDomain ℝ ℝ (Fin.val : Fin q → ℕ)).comp
    (((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin q)).symm.toLinearMap).comp
      (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toLinearMap)

theorem finiteCoordinates_injective (q : ℕ) : Function.Injective (finiteCoordinates q) :=
  (Finsupp.mapDomain_injective Fin.val_injective).comp
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin q)).symm.injective.comp
      (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).injective)

/-- The coordinates of a vector of `ℝ^q` in `ℝ^∞`: its own coordinates, then zeros. -/
theorem finiteCoordinates_apply (q : ℕ) (x : EuclideanSpace ℝ (Fin q)) (i : ℕ) :
    finiteCoordinates q x i = if h : i < q then x ⟨i, h⟩ else 0 := by
  by_cases h : i < q
  · rw [dif_pos h]
    exact Finsupp.mapDomain_apply Fin.val_injective _ (⟨i, h⟩ : Fin q)
  · rw [dif_neg h]
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => h (hj ▸ j.2)

/-- The plane of `ℝ^∞` spanned by an orthonormal frame of `n` vectors of `ℝ^q`, a point of the
Stiefel manifold `V_n(ℝ^q)`: the frame is an `n`-tuple of orthonormal vectors, and its span is a
linear subspace of dimension `n` of `ℝ^q ⊂ ℝ^∞`. -/
noncomputable def infiniteGrassmannianSpan {n q : ℕ}
    (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) :
    {W : Submodule ℝ (ℕ →₀ ℝ) // Module.rank ℝ W = n} :=
  ⟨Submodule.span ℝ (Set.range fun i => finiteCoordinates q (v.1 i)),
    have h := v.2.linearIndependent.map' (finiteCoordinates q)
      (LinearMap.ker_eq_bot.2 (finiteCoordinates_injective q))
    ((rank_span h).trans ((Cardinal.mk_range_eq _ h.injective).trans (Cardinal.mk_fin n)))⟩

/-- The infinite Grassmannian `G_n(ℝ^∞)`, the classifying space `BO(n)`: a topological space
whose points are the linear subspaces of dimension `n` of `ℝ^∞`. It is the union over `q` of the
Grassmannians `G_n(ℝ^q)` of the `n`-planes of `ℝ^q`, the images of the maps
`TopCat.infiniteGrassmannianSpan` from the Stiefel manifolds `V_n(ℝ^q)` of orthonormal `n`-frames
of `ℝ^q`, which have the topology of subspaces of the `n`-fold products of `ℝ^q`. Each
`G_n(ℝ^q)` has the quotient topology of `V_n(ℝ^q)`, and the union has the direct limit topology:
a set `U` of planes is open exactly when, for every `q`, the frames of `V_n(ℝ^q)` whose span
lies in `U` form an open set of frames.

See more: May, A Concise Course in Algebraic Topology, Ch. 23 §1; Freed, Bordism: old and new; Ranicki,
Algebraic and Geometric Surgery
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.163.
See more: May, A Concise Course in Algebraic Topology, Ch. 23 §1; Freed, Bordism: old and new; Ranicki,
Algebraic and Geometric Surgery
Convention: `ℝ^∞` is the space of finitely supported sequences of real numbers, in which `ℝ^q` is the subspace of the sequences that vanish from the index `q` on; the topology is the finest one for which all the maps from the Stiefel manifolds are continuous, which is the union topology of the quotient topologies of the spaces `G_n(ℝ^q)`. -/
noncomputable def infiniteGrassmannian (n : ℕ) : TopCat :=
  @TopCat.of {W : Submodule ℝ (ℕ →₀ ℝ) // Module.rank ℝ W = n}
    (⨆ q : ℕ, TopologicalSpace.coinduced (infiniteGrassmannianSpan (n := n) (q := q))
      instTopologicalSpaceSubtype)

end TopCat
