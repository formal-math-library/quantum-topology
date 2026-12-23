import Canon.Braid.Homological.Representation
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# The covering transformations on the homology of the Lawrence–Krammer cover

Let `C̃ = Braid.LKCover P` be the covering space of the configuration space `C` of pairs of points
of the punctured disc, with covering group `ℤ × ℤ`.  The covering transformations act on the
singular homology of `C̃`, and on its relative homology modulo the preimage of a set of
configurations.  Both are modules over the ring of Laurent polynomials in two variables, the group
ring of the covering group.

## Main definitions

* `Published3.LawrenceKrammer.deckAction P k`: the action on the homology of degree `k` of `C̃`.
* `Published3.LawrenceKrammer.relativeDeckAction P U k`: the action on the homology of degree `k`
  of `C̃` modulo the preimage of `U`.
* `Published3.LawrenceKrammer.RelativeHomology P U k`: this relative homology as a module over the
  ring of Laurent polynomials.
-/

open Braid AlgebraicTopology

namespace Published3.LawrenceKrammer

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The action of the group `ℤ × ℤ` of covering transformations of the covering space `C̃` of the
configuration space on the singular homology `H_k(C̃)` with integer coefficients: a covering
transformation acts by the map that it induces on homology.

See more: bigelow-braid-groups-linear p.2
Convention: the degree `k` is a parameter, the source's case being `k = 2`; `q` and `t` are the group elements `(1, 0)` and `(0, 1)`. -/
noncomputable def deckAction (k : ℕ) :
    Representation ℤ (Multiplicative (ℤ × ℤ))
      (((singularHomologyFunctor (ModuleCat ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (LKCover P))) :=
  deckRep P ℤ k

variable (U : Set (PairConfig P))

/-- The preimage `Ũ` of a set `U` of configurations in the covering space `C̃`. -/
def above : Set (LKCover P) :=
  LKCover.proj P ⁻¹' U

/-- A covering transformation maps the preimage of a set of configurations into itself. -/
theorem mapsTo_deck (g : Multiplicative (ℤ × ℤ)) :
    Set.MapsTo ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P))
      (above P U) (above P U) :=
  fun _ hx => hx

/-- The action of the group `ℤ × ℤ` of covering transformations of the covering space `C̃` of the
configuration space on the relative singular homology `H_k(C̃, Ũ)` with integer coefficients, where
`Ũ` is the preimage in `C̃` of a set `U` of configurations: a covering transformation maps `Ũ` onto
itself and acts by the map that it induces on relative homology.

See more: bigelow-braid-groups-linear p.5
Convention: `U` is any set of configurations and `k` any degree; in the source `U` consists of the pairs with a point near one of two punctures, and `k = 2`. -/
noncomputable def relativeDeckAction (k : ℕ) :
    Representation ℤ (Multiplicative (ℤ × ℤ))
      (relativeHomology ℤ Set.univ (above P U) (Set.subset_univ _) k) where
  toFun g := (relativeHomology.map ℤ
    ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) (Set.subset_univ _)
    (Set.subset_univ _) (Set.mapsTo_univ _ _) (mapsTo_deck P U g) k).hom
  map_one' := by
    have h : ((LKCover.deck P 1 : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) =
        ContinuousMap.id (LKCover P) := by
      rw [map_one]
      rfl
    exact congrArg ModuleCat.Hom.hom ((relativeHomology.map_congr ℤ h _ _ _ _
      (Set.mapsTo_univ _ _) (Set.mapsTo_id _) k).trans (relativeHomology.map_id ℤ _ _ _ k))
  map_mul' g g' := by
    have h : ((LKCover.deck P (g * g') : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) =
        ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)).comp
          ((LKCover.deck P g' : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) := by
      rw [map_mul]
      rfl
    exact congrArg ModuleCat.Hom.hom ((relativeHomology.map_congr ℤ h _ _ _ _
      (Set.mapsTo_univ _ _) ((mapsTo_deck P U g).comp (mapsTo_deck P U g')) k).trans
      (relativeHomology.map_comp ℤ _ _ _ (Set.subset_univ _) _ (Set.mapsTo_univ _ _)
        (mapsTo_deck P U g') (Set.mapsTo_univ _ _) (mapsTo_deck P U g) k))

noncomputable section

/-- The relative homology `H_k(C̃, Ũ)` of the covering space `C̃` of the configuration space modulo
the preimage `Ũ` of a set `U` of configurations, as a module over the ring `Λ = ℤ[q, q⁻¹, t, t⁻¹]`
of Laurent polynomials.  The underlying group is relative singular homology with integer
coefficients; `Λ` is the group ring of the group `ℤ × ℤ` of covering transformations, which act by
the maps that they induce.

See more: bigelow-braid-groups-linear p.5
Convention: `Λ` is `MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))`, with `q` the group element `(1, 0)` and `t` the group element `(0, 1)`; `U` is any set of configurations and `k` any degree. -/
def RelativeHomology (k : ℕ) : Type :=
  (relativeDeckAction P U k).asModule
deriving AddCommGroup, Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))

end

end Published3.LawrenceKrammer
