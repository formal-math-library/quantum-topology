/-
Fixed points of isometries of hyperbolic space on the sphere at infinity.
-/
import Canon.Lemmas.Links.Hyperbolic.BoundaryMap

/-!
# Fixed points at infinity

The isometries of hyperbolic space act on the sphere at infinity. The fixed points there tell the
kinds of isometries apart: a parabolic isometry has one, a loxodromic isometry has two. The elements
of a discrete group that fix a given point at infinity form the subgroup that belongs to a cusp.

## Main definitions

* `Published.Hyperbolic.fixedAtInfinity g`: the points at infinity that the isometry `g` fixes.
* `Published.Hyperbolic.stabilizerAtInfinity Γ p`: the elements of the group `Γ` of isometries that
  fix the point `p` at infinity.
-/

noncomputable section

open Hyperbolic

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The set of the points of the sphere at infinity that an isometry `g` of hyperbolic space fixes.

See more: purcell-hyperbolic-knot-theory p.49 -/
def fixedAtInfinity (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    Set (OnePoint (EuclideanSpace ℝ (Fin n))) :=
  {p | boundaryMap g p = p}

/-- The action of the isometries of hyperbolic space on the sphere at infinity, as a homomorphism
to the group of its permutations. -/
def boundaryPerm :
    (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) →* Equiv.Perm (OnePoint (EuclideanSpace ℝ (Fin n))) where
  toFun g := ⟨boundaryMap g, boundaryMap g⁻¹, fun p => (boundaryMap_inv_eq_iff g _ p).2 rfl,
    fun p => (boundaryMap_inv_eq_iff g p _).1 rfl⟩
  map_one' := Equiv.ext boundaryMap_one
  map_mul' g h := Equiv.ext (boundaryMap_mul g h)

/-- The stabilizer of a point `p` of the sphere at infinity in a group `Γ` of isometries of
hyperbolic space: the subgroup of the elements of `Γ` that fix `p`.

See more: thurston-gt3m-notes p.197 -/
def stabilizerAtInfinity (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    (p : OnePoint (EuclideanSpace ℝ (Fin n))) : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :=
  Γ ⊓ (MulAction.stabilizer (Equiv.Perm (OnePoint (EuclideanSpace ℝ (Fin n)))) p).comap boundaryPerm

end Published.Hyperbolic

end
