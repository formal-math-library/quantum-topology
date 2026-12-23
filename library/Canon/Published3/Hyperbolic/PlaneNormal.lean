/-
Unit normal vectors of oriented planes, the opposite orientation, and invariant families of planes.
-/
import Canon.Published3.Hyperbolic.OrientedPlane

/-!
# Normal vectors and families of oriented planes

An oriented plane of hyperbolic 3-space is a plane with a positive and a negative side.  In the
hyperboloid model it is orthogonal to a unit vector of Minkowski space that points to the positive
side.  An isometry carries oriented planes to oriented planes, together with their sides, so a
group of isometries may permute a family of them.

## Main definitions

* `Published3.Hyperbolic.OrientedPlane.normal`: the unit normal vector.
* `Published3.Hyperbolic.OrientedPlane.reverse`: the plane with the other orientation.
* `Published3.Hyperbolic.OrientedPlane.IsPermutedBy`: families permuted by a group of isometries.
-/

namespace Published3.Hyperbolic.OrientedPlane

/-- The **unit normal vector** of the oriented plane `u`: the vector `n` of Minkowski space `ℝ⁴`
with `⟨n, n⟩ = 1` for which `u` is the set of the points of the hyperboloid orthogonal to `n`, and
its positive side is that of the points whose product with `n` is positive.

Original citation: Ratcliffe, Foundations of Hyperbolic Manifolds.
See more: Martelli, An introduction to Coxeter polyhedra, arXiv:2601.07552, Section 1.3
Convention: the form of Minkowski space is `Hyperboloid.minkowskiForm`, negative on the first coordinate, and the points of the upper half-space are placed on the hyperboloid by `Published3.HyperboloidModel.ofHalfSpace`. -/
noncomputable def normal (u : OrientedPlane) : Fin 4 → ℝ :=
  ![-(u.a + u.d) / 2, u.b.re, u.b.im, (u.a - u.d) / 2]

/-- The oriented plane `u` with the **opposite orientation**: the same plane, with its positive and
its negative side exchanged.

Original citation: Ratcliffe, Foundations of Hyperbolic Manifolds.
See more: standard notion (DeBlois, Trigonometry of partially truncated hyperbolic triangles and tetrahedra,
arXiv:2403.04494, Lemma 1.5) -/
def reverse (u : OrientedPlane) : OrientedPlane where
  a := -u.a
  b := -u.b
  d := -u.d
  normSq_sub_mul := by simpa using u.normSq_sub_mul

/-- The family `u` of oriented planes is **permuted by the group `Γ`** of isometries of hyperbolic
3-space: every isometry in `Γ` carries each plane of the family to a plane of the family, and its
positive side to the positive side of that plane, in such a way that the indices are permuted.

See more: standard notion (E. B. Vinberg, Hyperbolic reflection groups)
Convention: an isometry carries an oriented plane to another one when it preserves the signed distance to them. -/
def IsPermutedBy {ι : Type*} (u : ι → OrientedPlane)
    (Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)) : Prop :=
  ∀ γ ∈ Γ, ∃ σ : Equiv.Perm ι, ∀ i p, (u (σ i)).side (γ p) = (u i).side p

end Published3.Hyperbolic.OrientedPlane
