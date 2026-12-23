import Canon.Geometry.Manifold.SmoothSingularChains

/-!
# Smooth singular simplices

* `Published2.SmoothSimplex.Simplex`: the smooth singular simplices of a manifold.
* `Published2.SmoothSimplex.Simplex.const`: the constant ones.
-/

open scoped Manifold ContDiff

namespace Published2.SmoothSimplex

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]

/-- The smooth singular simplices of dimension `k` of a manifold `M`: the smooth maps from the
standard `k`-simplex, the convex hull of the basis vectors of `ℝ^(k + 1)`, to `M`.  They are the
maps that extend to smooth maps on an open neighbourhood of the simplex in `ℝ^(k + 1)`.

See more: goldman-invariant-functions p.12 -/
def Simplex (k : ℕ) : Type u := Manifold.SmoothSimplex I M k

variable {M} in
/-- The smooth singular simplex that takes the whole standard simplex to the point `x`.

See more: standard textbooks -/
def Simplex.const (k : ℕ) (x : M) : Simplex I M k :=
  ⟨fun _ => x, Set.univ, fun _ => x, isOpen_univ, Set.subset_univ _, contMDiffOn_const, fun _ => rfl⟩

end Published2.SmoothSimplex
