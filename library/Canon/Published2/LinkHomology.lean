/-
Linking numbers with the components of a link, as coordinates of the homology of its complement.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Links2.LinkHomology.Coordinates
import Canon.Published2.Homology.Hurewicz

/-!
# Linking numbers and the first homology group of a link complement

The first homology group of the complement of a link with `n` components in the 3-sphere is free
abelian of rank `n`, with the meridians of the components as a basis.  The coordinates of a class
are its linking numbers with the components.

## Main definitions

* `Published2.LinkHomology.linkingEquiv L`: the isomorphism `H₁(S³ − L; ℤ) ≅ ℤⁿ`.
* `Published2.LinkHomology.linkingHom L a`: the homomorphism of `H₁(S³ − L; ℤ)` to an abelian group
  that sends the meridian of the `i`-th component to `a i`.
* `Published2.LinkHomology.linkingCochain L i p`: the singular 1-cochain of the complement that
  counts the linking with the `i`-th component of paths closed up at a base point.
-/

open scoped Manifold Simplicial
open Metric AlgebraicTopology Opposite

noncomputable section

namespace Published2.LinkHomology

variable {n : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- The isomorphism `H₁(S³ − L; ℤ) ≅ ℤⁿ` given by the linking numbers with the components of a link
`L` with `n` components in the 3-sphere.  It is the isomorphism that sends the homology class of
every positively oriented meridian of the `i`-th component to the `i`-th standard vector; the
`i`-th coordinate of the class of an oriented knot `K` outside `L` is the linking number of `K` with
the `i`-th component.

See more: beke-hayden-tour-dimension-four p.6
Convention: the source has a knot, `n = 1`. -/
def linkingEquiv : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of L.complement) ≃ₗ[ℤ] (Fin n → ℤ) :=
  Classical.choose (p := fun e => ∀ (i : Fin n) (x : L.complement)
      (g : FundamentalGroup L.complement x), L.IsMeridian i g →
        e (Homology.hurewiczMap x g).toAdd = Pi.single i 1)
    (exists_linearEquiv_meridian L)

/-- The homomorphism `H₁(S³ − L; ℤ) → A` to an abelian group that the elements `a i` of `A`, one for
each component of the link `L`, determine: a class `c` goes to `∑ i, lk(c, Lᵢ) a i`, so that the
meridian of the `i`-th component goes to `a i`.

See more: standard textbooks -/
def linkingHom {A : Type*} [AddCommGroup A] (a : Fin n → A) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of L.complement) →+ A :=
  AddMonoidHom.mk' (fun c => ∑ i, linkingEquiv L c i • a i) fun c d => by
    simp [add_smul, Finset.sum_add_distrib]

/-- The singular 1-cochain of the complement of the link `L` that counts the linking with the `i`-th
component.  Let `p y` be a path from the base point `x` to `y`, for every point `y`.  A singular
1-simplex `σ`, a path from `y` to `z`, is closed up to the loop that runs along `p y`, `σ` and back
along `p z`; its value is the linking number of this loop with the `i`-th component.

See more: standard textbooks
Convention: the edge of the standard simplex is run from its vertex 0 to its vertex 1. -/
def linkingCochain (i : Fin n) {x : L.complement} (p : ∀ y, Path x y)
    (σ : (TopCat.toSSet.obj (TopCat.of L.complement)) _⦋1⦌) : ℤ :=
  let f : C(unitInterval, L.complement) :=
    (TopCat.toSSetObjEquiv (TopCat.of L.complement) (op ⦋1⦌) σ).comp
      (stdSimplexHomeomorphUnitInterval.symm : C(_, _))
  let γ : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
  linkingEquiv L (Homology.hurewiczMap x (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (((p (f 0)).trans γ).trans (p (f 1)).symm)))).toAdd i

end Published2.LinkHomology
