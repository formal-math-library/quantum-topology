/-
The strict Segal condition for the Γ-space of a simplicial commutative monoid.
-/
import Canon.Published2.GammaMonoid

/-!
# The Segal isomorphism of a simplicial commutative monoid

The Γ-space of a simplicial commutative monoid satisfies the Segal condition strictly: its value at
`⟨m⟩` is not only weakly equivalent but isomorphic to the product of `m` copies of its value at
`⟨1⟩`.

## Main definitions

* `Published2.SimplicialMonoid.segalIso A m`: this isomorphism.
-/

universe u

open CategoryTheory HigherCat Limits Published2.GammaMonoid

namespace Published2.SimplicialMonoid

/-- The Segal morphism with the number `β` picks the entry `β` of a tuple. -/
theorem map_segalMorphism_apply (M : AddCommMonCat.{u}) {m : ℕ} (β : Fin m) (a : Fin m → M)
    (j : Fin 1) : (gammaSet.obj M).map (SegalGamma.segalMorphism m β) a j = a β := by
  have h (i : Fin m) : (SegalGamma.segalMorphism m β).hom.toFun i.succ = j.succ ↔ i = β := by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [SegalGamma.segalMorphism, Fin.ext_iff]
  change (∑ i with (SegalGamma.segalMorphism m β).hom.toFun i.succ = j.succ, a i) = a β
  simp [h, Finset.filter_eq']

/-- The **Segal isomorphism** of a simplicial commutative monoid `A`.  The value at `⟨m⟩` of the
Γ-space of `A`, the simplicial set of the `m`-tuples of simplices of `A`, is the product of `m`
copies of the value at `⟨1⟩`, the simplicial set of the `1`-tuples.  The projections are the maps
that the `m` Segal morphisms from `⟨m⟩` to `⟨1⟩` induce.

See more: johnson-freyd-scheimbauer-oplax-transformations p.82
See more: schwede-symmetric-spectra p.167 -/
noncomputable def segalIso (A : SimplicialObject AddCommMonCat.{u}) (m : ℕ) :
    (gammaSpace.obj A).obj m ≅ ∏ᶜ fun _ : Fin m => (gammaSpace.obj A).obj (1 : ℕ) where
  hom := Pi.lift fun β => (gammaSpace.obj A).map (SegalGamma.segalMorphism m β)
  inv :=
    { app := fun k => ↾fun x β =>
        (Pi.π (fun _ : Fin m => (gammaSpace.obj A).obj (1 : ℕ)) β).app k x 0
      naturality := fun k l f => by
        ext x
        funext β
        exact congrFun (NatTrans.naturality_apply
          (Pi.π (fun _ : Fin m => (gammaSpace.obj A).obj (1 : ℕ)) β) f x) 0 }
  hom_inv_id := by
    ext k a
    funext β
    have h := Pi.lift_π (fun β : Fin m => (gammaSpace.obj A).map (SegalGamma.segalMorphism m β)) β
    exact (congrArg (fun η => η.app k a 0) h).trans (map_segalMorphism_apply _ β a 0)
  inv_hom_id := by
    refine Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    ext k x
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact map_segalMorphism_apply _ β _ 0

end Published2.SimplicialMonoid
