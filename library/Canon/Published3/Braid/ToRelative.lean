import Canon.Lemmas.Links3.SingularHomology.HomologyUniv
import Canon.Published3.Braid.RelativeCoverHomology
import Mathlib.RepresentationTheory.Intertwining

/-!
# From the homology of the Lawrence–Krammer cover to its relative homology

Let `C̃` be the covering space of the Lawrence–Krammer representation and `Ũ` the preimage of a set
`U` of configurations.  The map `j_* : H_k(C̃) → H_k(C̃, Ũ)` of the exact sequence of the pair is a
map of modules over the ring `Λ` of Laurent polynomials.

## Main definitions

* `Published3.LawrenceKrammer.toRelative P U k`: the map `j_*`.
-/

open Braid AlgebraicTopology CategoryTheory Set

namespace Published3.LawrenceKrammer

variable (P : Finset (Metric.ball (0 : ℂ) 1)) (U : Set (PairConfig P))

/-- The map from the homology of the covering space to the relative homology commutes with the
covering transformations. -/
theorem fromAbsolute_deckAction (k : ℕ) (g : Multiplicative (ℤ × ℤ))
    (v : ((singularHomologyFunctor (ModuleCat ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (LKCover P))) :
    ((SingularHomology.homologyIsoUniv ℤ (LKCover P) k).hom ≫
        relativeHomology.fromAbsolute ℤ univ (above P U) (subset_univ _) k).hom
        (deckAction P k g v) =
      relativeDeckAction P U k g (((SingularHomology.homologyIsoUniv ℤ (LKCover P) k).hom ≫
        relativeHomology.fromAbsolute ℤ univ (above P U) (subset_univ _) k).hom v) :=
  (congrArg (relativeHomology.fromAbsolute ℤ univ (above P U) (subset_univ _) k).hom
    (congrArg (fun f => f.hom v) (SingularHomology.homologyIsoUniv_naturality ℤ
      ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) k))).trans
    (congrArg (fun f => f.hom ((SingularHomology.homologyIsoUniv ℤ (LKCover P) k).hom.hom v))
      (relativeHomology.fromAbsolute_naturality ℤ
        ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P))
        (subset_univ (above P U)) (subset_univ _) (mapsTo_univ _ _) (mapsTo_deck P U g) k).symm)

/-- The map `j_* : H_k(C̃) → H_k(C̃, Ũ)` from the homology of the covering space `C̃` to its
homology modulo the preimage `Ũ` of a set `U` of configurations, as a map of modules over the ring
`Λ` of Laurent polynomials.

See more: bigelow-braid-groups-linear p.5
Convention: `U` is any set of configurations and `k` any degree, the source's case being `k = 2`. -/
noncomputable def toRelative (k : ℕ) :
    coverHomology P k →ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] RelativeHomology P U k :=
  Representation.IntertwiningMap.equivLinearMapAsModule _ _
    (((SingularHomology.homologyIsoUniv ℤ (LKCover P) k).hom ≫ relativeHomology.fromAbsolute ℤ univ
      (above P U) (subset_univ _) k).hom.intertwiningMap_of_isIntertwiningMap (deckAction P k)
        (relativeDeckAction P U k) (fromAbsolute_deckAction P U k))

end Published3.LawrenceKrammer
