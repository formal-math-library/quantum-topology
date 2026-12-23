/-
The vertices of an orthoscheme complex.
-/
import Canon.Geometry.Metric.OrthoschemeComplex

/-!
# Vertices of an orthoscheme complex

Brady and McCammond realise the order complex of a graded poset with the metric in which the simplex
of a maximal chain is a standard orthoscheme.  Every element `x` of the poset gives a vertex `v_x` of
this space.

## Main definitions

* `Published.Geometry.orthoschemeVertex`: the vertex `v_x`, as a point of the orthoscheme complex.
-/

namespace Published.Geometry

/-- The vertex `v_x` of an orthoscheme complex that belongs to the element `x`: the point whose
barycentric coordinate at `x` is one, and whose other barycentric coordinates are zero.

See more: brady-mccammond-braids-posets-orthoschemes p.14
See more: brady-mccammond-braids-posets-orthoschemes p.3
Convention: the complex and the ranks are arbitrary, as for the orthoscheme complex itself; the source's case is the complex of all finite chains of a graded poset. -/
noncomputable def orthoschemeVertex {V : Type*} (K : AbstractSimplicialComplex V) (rank : V → ℤ)
    (x : V) : Geometry.OrthoschemeComplex K rank where
  weight := Finsupp.single x 1
  weight_nonneg y := by
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  sum_weight := by simp
  support_mem := by simp [K.singleton_mem]

end Published.Geometry
