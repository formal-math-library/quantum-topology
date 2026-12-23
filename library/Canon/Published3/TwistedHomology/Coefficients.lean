/-
The maps that changes of space and of coefficients induce on chains with twisted coefficients and on
their homology.
-/
import Canon.Lemmas.Links3.TwistedHomology.Chain
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Change of coefficients

A map of simplicial sets with group actions, together with a map of representations of the two
groups, possibly over different rings, induces a map of the complexes of chains with twisted
coefficients, and a map of their homology.

## Main definitions

* `Published3.twistedCoefficientMap`: the map of complexes;
* `Published3.twistedHomologyCoefficientMap`: the map of homology.
-/

universe u

open CategoryTheory Opposite Simplicial Published3.TwistedHomology

noncomputable section

namespace Published3

variable {k k' G G' : Type u} [CommRing k] [CommRing k'] [Group G] [Group G']
  {A : Rep.{u} k G} {A' : Rep.{u} k' G'} {L : SimplicialObject (Action (Type u) G)}
  {L' : SimplicialObject (Action (Type u) G')}

/-- The *map of chains with twisted coefficients induced by a map of simplicial sets and a change of
coefficients*.  The data are homomorphisms `σ : k → k'` of rings and `e : G → G'` of groups, a map
`θ : L → L'` of simplicial sets with `θ(g x) = e(g) θ(x)`, and an additive map `φ : A → A'` from a
representation of `G` over `k` to one of `G'` over `k'`, with `φ(c a) = σ(c) φ(a)` and
`φ(g a) = e(g) φ(a)`.  The class of `x ⊗ a`, for an `n`-simplex `x` of `L` and `a` in `A`, goes to
the class of `θ(x) ⊗ φ(a)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.118.
See more: Löh, Group Cohomology & Bounded Cohomology: an introduction for topologists (preliminary
version, 2010), Definition 1.3.7, Remark 1.3.8; Seong, A Torres formula for twisted Reidemeister
torsion, arXiv:2412.00080, Definition 2.1
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.119.
See more: Löh, Group Cohomology & Bounded Cohomology: an introduction for topologists (preliminary
version, 2010), Definition 1.3.7, Remark 1.3.8; Seong, A Torres formula for twisted Reidemeister
torsion, arXiv:2412.00080, Definition 2.1
Convention: for a space the simplicial set is that of its universal covering, and no subspace is divided out; a map that is semilinear along `σ` is a linear map to the complex over `k` that `σ` makes of the complex over `k'`. -/
def twistedCoefficientMap (σ : k →+* k') (e : G →* G') (θ : L ⟶ L' ⋙ Action.res (Type u) e)
    (φ : A.V →ₛₗ[σ] A'.V) (hφ : ∀ g a, φ (A.ρ g a) = A'.ρ (e g) (φ a)) :
    twistedChains A L ⟶ ((ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex _).obj
      (twistedChains A' L') :=
  twistedChainsDesc
    (fun n x =>
      { toFun := fun a => twistedChain A' L' n ((θ.app (op ⦋n⦌)).hom x) (φ a)
        map_add' := fun a b => by
          rw [map_add, map_add]
          rfl
        map_smul' := fun c a => by
          rw [map_smulₛₗ, map_smul]
          rfl })
    (fun n g x a => (congrArg₂ (fun y b => twistedChain A' L' n y b)
      (ConcreteCategory.congr_hom ((θ.app (op ⦋n⦌)).comm g) x) (hφ g a)).trans
        (twistedChain_smul (e g) _ _))
    fun n x a => (d_twistedChain n _ (φ a)).trans (Finset.sum_congr rfl fun i _ => by
      change _ = σ ((-1 : k) ^ (i : ℕ)) • twistedChain A' L' n
        ((θ.app (op ⦋n⦌)).hom ((L.δ i).hom x)) (φ a)
      rw [map_pow, map_neg, map_one]
      exact congrArg (fun y => (-1 : k') ^ (i : ℕ) • twistedChain A' L' n y (φ a))
        (ConcreteCategory.congr_hom (congrArg Action.Hom.hom
          (θ.naturality (SimplexCategory.δ i).op)) x).symm)

/-- The *map of homology with twisted coefficients induced by a map of simplicial sets and a change
of coefficients* `(σ, e, θ, φ)`: the class of a cycle goes to the class of its image under
`twistedCoefficientMap`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.118.
See more: Löh, Group Cohomology & Bounded Cohomology: an introduction for topologists (preliminary
version, 2010), Definition 1.3.7, Remark 1.3.8; Seong, A Torres formula for twisted Reidemeister
torsion, arXiv:2412.00080, Definition 2.1
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.119.
See more: Löh, Group Cohomology & Bounded Cohomology: an introduction for topologists (preliminary
version, 2010), Definition 1.3.7, Remark 1.3.8; Seong, A Torres formula for twisted Reidemeister
torsion, arXiv:2412.00080, Definition 2.1
Convention: for a space the simplicial set is that of its universal covering, and no subspace is divided out; a map that is semilinear along `σ` is a linear map to the module over `k` that `σ` makes of the module over `k'`. -/
def twistedHomologyCoefficientMap (σ : k →+* k') (e : G →* G')
    (θ : L ⟶ L' ⋙ Action.res (Type u) e) (φ : A.V →ₛₗ[σ] A'.V)
    (hφ : ∀ g a, φ (A.ρ g a) = A'.ρ (e g) (φ a)) (n : ℕ) :
    (twistedChains A L).homology n ⟶
      (ModuleCat.restrictScalars.{u} σ).obj ((twistedChains A' L').homology n) :=
  HomologicalComplex.homologyMap (twistedCoefficientMap σ e θ φ hφ) n ≫
    (((twistedChains A' L').sc n).mapHomologyIso (ModuleCat.restrictScalars.{u} σ)).hom

end Published3

end
