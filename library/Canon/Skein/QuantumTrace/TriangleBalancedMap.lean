import Canon.Skein.QuantumTrace.Basic

/-!
# The balanced maps `k_i` of the triangle

The triangle `T` is the triangulated surface with one face and three edges `e_0, e_1, e_2`, the
indices read modulo `3`; here it is `CombinatorialTriangulation.disjointTriangles Unit`, whose
edge `e_j` is the pair `((), j)`. A map from the edges to the integers is balanced when its values
on the three edges of the face add up to an even number. The map `k_i` takes the value `0` on
`e_i` and the value `1` on the two other edges.

## Main definitions

* `CombinatorialTriangulation.triangleBalancedMap`: the balanced map `k_i` of the triangle.
-/

namespace CombinatorialTriangulation

/-- The balanced map `k_i` of the triangle `T`, for `i` modulo `3`: the map from the three edges
of `T` to the integers with `k_i (e_i) = 0` and `k_i (e_{i+1}) = k_i (e_{i+2}) = 1`. Its values on
the three edges of the face add up to `2`, so it is an element of the module of balanced maps of
the triangulation of `T`.

See more: korinman-stated-skein-survey p.20
Convention: the triangle is `disjointTriangles Unit`, its edge `e_j` is the pair `((), j)` with `j` in `Fin 3`, and the indices are added modulo `3`; the ground ring and the parameter of the source play no part in the maps `k_i`. -/
def triangleBalancedMap (i : Fin 3) : (disjointTriangles Unit).balancedMaps :=
  ⟨fun e ↦ if e.2 = i then 0 else 1, fun _ ↦ ⟨1, by
    change (if (0 : Fin 3) = i then (0 : ℤ) else 1) + (if (1 : Fin 3) = i then 0 else 1) +
      (if (2 : Fin 3) = i then 0 else 1) = 1 + 1
    fin_cases i <;> rfl⟩⟩

end CombinatorialTriangulation
