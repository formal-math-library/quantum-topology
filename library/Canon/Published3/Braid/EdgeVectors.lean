import Canon.Lemmas.Links3.Braid.EdgeCells
import Canon.Published3.Braid.ToRelative

/-!
# The vectors of the cells of pairs of points on the edges

Let `H_2(C̃)` be the homology of the covering space of the Lawrence–Krammer representation and `F` a
field of fractions of the ring `Λ` of Laurent polynomials.  The lifted triangles and rectangles of
pairs of points on the edges between the punctures have classes in the homology modulo the part near
their ends.  Over `F` these classes come from the homology of `C̃`.

## Main definitions

* `Published3.LawrenceKrammer.triangleVector F a`: the vector of the triangle.
* `Published3.LawrenceKrammer.rectangleVector F hab`: the vector of the rectangle.
-/

open Braid Set TensorProduct

namespace Published3.LawrenceKrammer

variable {n : ℕ} (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
  [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]

/-- Over the field of fractions exactly one vector of the homology of the covering space is mapped
to the class of the triangle, wherever the triangle is cut off. -/
theorem existsUnique_triangleVector (a : Fin (n - 1)) :
    ∃! v : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2,
      ∀ (ε : ℝ) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)),
        (toRelative _ _ 2).baseChange F v = 1 ⊗ₜ edgeTriangle a hε :=
  ⟨_, (baseChange_edgeTriangle_iff F a _).2 rfl, fun v => (baseChange_edgeTriangle_iff F a v).1⟩

/-- Over the field of fractions exactly one vector of the homology of the covering space is mapped
to the class of the rectangle, wherever the rectangle is cut off. -/
theorem existsUnique_rectangleVector {a b : Fin (n - 1)} (hab : a < b) :
    ∃! v : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2,
      ∀ (ε : ℝ) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)),
        (toRelative _ _ 2).baseChange F v = 1 ⊗ₜ edgeRectangle hab hε :=
  ⟨_, (baseChange_edgeRectangle_iff F hab _).2 rfl,
    fun v => (baseChange_edgeRectangle_iff F hab v).1⟩

/-- The vector of the edge `E_a` in the homology of the covering space over the field of fractions
`F` of `Λ`: the one vector of `F ⊗ H_2(C̃)` that `j_*` maps, for every `ε`, to the class of the
lifted triangle of the pairs of points of `E_a`, cut off at `ε`.  So some multiple of the triangle
closes up: for some `λ ≠ 0` in `Λ` it is `1 / λ` times a class of `H_2(C̃)` that `j_*` maps to `λ`
times the class of the triangle.  For the surface of a fork this is the formula
`(1 - q)² (1 + q t) [Σ̃(F)] = j_* [Σ̃₂(F)]` of the source.

See more: standard textbooks
See more: bigelow-braid-groups-linear p.5
Convention: the lift and the orientation of the triangle are those of `edgeTriangle`. -/
noncomputable def triangleVector (a : Fin (n - 1)) :
    F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2 :=
  (existsUnique_triangleVector F a).choose

/-- The vector of two edges `E_a` and `E_b`, `a < b`, in the homology of the covering space over the
field of fractions `F` of `Λ`: the one vector of `F ⊗ H_2(C̃)` that `j_*` maps, for every `ε`, to
the class of the lifted rectangle of the pairs of a point of `E_a` and a point of `E_b`, cut off at
`ε`.  So some multiple of the rectangle closes up: for some `λ ≠ 0` in `Λ` it is `1 / λ` times a
class of `H_2(C̃)` that `j_*` maps to `λ` times the class of the rectangle.  For the surface of a
fork this is the formula `(1 - q)² (1 + q t) [Σ̃(F)] = j_* [Σ̃₂(F)]` of the source.

See more: standard textbooks
See more: bigelow-braid-groups-linear p.5
Convention: the lift and the orientation of the rectangle are those of `edgeRectangle`. -/
noncomputable def rectangleVector {a b : Fin (n - 1)} (hab : a < b) :
    F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2 :=
  (existsUnique_rectangleVector F hab).choose

end Published3.LawrenceKrammer
