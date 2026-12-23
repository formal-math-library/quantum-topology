import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# The degree of a map of spheres

A continuous map `f` of the sphere `Sᵐ`, `m > 0`, to itself acts on the infinite cyclic group
`H_m(Sᵐ; ℤ)` as the multiplication by an integer, the degree of `f`. Here `m = n + 1`.

## Main definitions

* `Published3.IsSphereDegree f d`: the map `f` has the degree `d`.
* `Published3.sphereDegree f`: the degree of `f`.
-/

open Metric

namespace Published3

variable {n : ℕ}

/-- The continuous map `f` of the unit sphere `Sⁿ⁺¹` of `ℝⁿ⁺²` to itself **has the degree** `d`: the
map `f_*` that it induces on the homology group `H_{n+1}(Sⁿ⁺¹; ℤ)` is the multiplication by the
integer `d`, that is `f_* α = d α` for every class `α`.

See more: Friedl, Algebraic Topology I–VI, §45.4, Definition; Ranicki, Algebraic and Geometric Surgery,
Definition 6.11
Convention: the dimension of the sphere is written `n + 1`, so that it is positive. -/
def IsSphereDegree (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) (d : ℤ) : Prop :=
  ∀ α : (TopCat.singularHomology ℤ (n + 1)).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)),
    ((TopCat.singularHomology ℤ (n + 1)).map (TopCat.ofHom f)).hom α = d • α

/-- Every continuous map of a sphere of positive dimension to itself has a degree, because
`H_{n+1}(Sⁿ⁺¹; ℤ)` is infinite cyclic. -/
theorem exists_isSphereDegree (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) : ∃ d, IsSphereDegree f d := by
  obtain ⟨e⟩ := AlgebraicTopology.nonempty_singularHomology_sphere_linearEquiv
    (ModuleCat.of ℤ ℤ) n.succ_ne_zero
  have : IsAddCyclic ((TopCat.singularHomology ℤ (n + 1)).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))) :=
    isAddCyclic_of_surjective e.symm e.symm.surjective
  exact AddMonoidHom.map_addCyclic
    ((TopCat.singularHomology ℤ (n + 1)).map (TopCat.ofHom f)).hom.toAddMonoidHom

/-- The **degree** of a continuous map `f` of the unit sphere `Sⁿ⁺¹` of `ℝⁿ⁺²` to itself: the
integer `d` such that `f_* α = d α` for every class `α` of `H_{n+1}(Sⁿ⁺¹; ℤ)`.

See more: Friedl, Algebraic Topology I–VI, §45.4, Definition; Ranicki, Algebraic and Geometric Surgery,
Definition 6.11
Convention: the dimension of the sphere is written `n + 1`, so that it is positive. -/
noncomputable def sphereDegree (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) : ℤ :=
  (exists_isSphereDegree f).choose

end Published3
