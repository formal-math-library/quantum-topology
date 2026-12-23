import Canon.Braid.Homological.Representation.Sanity
import Canon.Lemmas.Links3.SingularHomology.HomologyUniv
import Canon.Lemmas.Links3.SingularHomology.PathClass
import Canon.Published3.Braid.RelativeCoverHomology
import Mathlib.RepresentationTheory.Intertwining

/-!
# Tests of the covering transformations on the homology of the Lawrence–Krammer cover

* The action on `H_k(C̃)` is the one that makes `Braid.coverHomology` a module over `Λ`.
* In degree zero it is trivial when there is a marked point; without marked points `t` acts as the
  identity, but `q` does not.
* The relative homology `H_k(C̃, Ũ)` is the module `Braid.coverHomology` for `U` empty, and zero for
  `U` the whole configuration space.
* The boundary map `H_{k+1}(C̃, Ũ) → H_k(Ũ)` commutes with the covering transformations.
* Modulo the fibre over one configuration, when there is a marked point, no covering transformation
  but the identity acts on the relative homology of degree one as the identity.
-/

namespace Published3.LawrenceKrammer

open Braid AlgebraicTopology CategoryTheory

variable (P : Finset (Metric.ball (0 : ℂ) 1)) (U : Set (PairConfig P))

/-! ### The homology of the covering space -/

/-- Link. In the module `Braid.coverHomology` the group element `g` of `Λ` acts by `deckAction`. -/
theorem of_smul_coverHomology (k : ℕ) (g : Multiplicative (ℤ × ℤ)) (v : coverHomology P k) :
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g • v = deckAction P k g v :=
  RepresentationSanity.of_smul P k g v

/-- Value. With a marked point the covering transformations act as the identity in degree zero. -/
theorem deckAction_zero (hP : P.Nonempty) (g : Multiplicative (ℤ × ℤ)) :
    deckAction P 0 g = 1 :=
  RepresentationSanity.coverHomologyMap_zero P hP _

/-- Value. Without marked points `t` acts as the identity in degree zero, but `q` does not. -/
theorem deckAction_empty_zero :
    deckAction ∅ 0 (Multiplicative.ofAdd (0, 1)) = 1 ∧
      deckAction ∅ 0 (Multiplicative.ofAdd (1, 0)) ≠ 1 := by
  refine ⟨LinearMap.ext fun v => ?_, fun h => ?_⟩
  · exact (of_smul_coverHomology ∅ 0 _ v).symm.trans (RepresentationSanity.t_smul_empty 0 v)
  · obtain ⟨v, hv⟩ := RepresentationSanity.exists_q_smul_ne_empty
    exact hv ((of_smul_coverHomology ∅ 0 _ v).trans (congrArg (fun f => f v) h))

/-! ### The relative homology -/

/-- Property. The group element `g` of `Λ` acts on `H_k(C̃, Ũ)` by `relativeDeckAction`. -/
theorem of_smul_relativeHomology (k : ℕ) (g : Multiplicative (ℤ × ℤ))
    (v : RelativeHomology P U k) :
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g • v = relativeDeckAction P U k g v := by
  show (relativeDeckAction P U k).asAlgebraHom
    (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) g) v = _
  rw [Representation.asAlgebraHom_of]

/-- Property. Modulo the whole covering space the relative homology is zero. -/
theorem subsingleton_relativeHomology_univ (k : ℕ) :
    Subsingleton (RelativeHomology P Set.univ k) :=
  relativeHomology.subsingleton_of_subset ℤ _ (fun _ _ => Set.mem_univ _) k

/-- Link. Modulo the empty set the relative homology is the module `Braid.coverHomology`. -/
theorem nonempty_relativeHomology_empty_equiv (k : ℕ) :
    Nonempty (coverHomology P k ≃ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
      RelativeHomology P ∅ k) := by
  have hE : IsEmpty (above P ∅) := ⟨fun x => x.2⟩
  let j := (SingularHomology.homologyIsoUniv ℤ (LKCover P) k).hom ≫
    relativeHomology.fromAbsolute ℤ Set.univ (above P ∅) (Set.subset_univ _) k
  have hj : ∀ g v, j.hom (deckAction P k g v) = relativeDeckAction P ∅ k g (j.hom v) := fun g v =>
    (congrArg (relativeHomology.fromAbsolute ℤ Set.univ (above P ∅) (Set.subset_univ _) k).hom
      (congrArg (fun f => f.hom v) (SingularHomology.homologyIsoUniv_naturality ℤ
        ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) k))).trans
      (congrArg (fun f => f.hom ((SingularHomology.homologyIsoUniv ℤ (LKCover P) k).hom.hom v))
        (relativeHomology.fromAbsolute_naturality ℤ
          ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P))
          (Set.subset_univ (above P ∅)) (Set.subset_univ _) (Set.mapsTo_univ _ _)
          (mapsTo_deck P ∅ g) k).symm)
  let J := Representation.IntertwiningMap.equivLinearMapAsModule _ _
    (j.hom.intertwiningMap_of_isIntertwiningMap (deckAction P k) (relativeDeckAction P ∅ k) hj)
  have := relativeHomology.isIso_fromAbsolute_of_isEmpty ℤ (Set.subset_univ (above P ∅)) k
  have hb : Function.Bijective J := ConcreteCategory.bijective_of_isIso j
  exact ⟨LinearEquiv.ofBijective J hb⟩

/-- Property. The boundary map `H_{k+1}(C̃, Ũ) → H_k(Ũ)` of the exact sequence of the pair commutes
with the covering transformations. -/
theorem boundary_relativeDeckAction (k : ℕ) (g : Multiplicative (ℤ × ℤ))
    (v : relativeHomology ℤ Set.univ (above P U) (Set.subset_univ _) (k + 1)) :
    (relativeHomology.boundary ℤ Set.univ (above P U) (Set.subset_univ _) k).hom
        (relativeDeckAction P U (k + 1) g v) =
      (HomologicalComplex.homologyMap (singularChainMap ℤ (restrictPair
        ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P))
        (mapsTo_deck P U g))) k).hom
        ((relativeHomology.boundary ℤ Set.univ (above P U) (Set.subset_univ _) k).hom v) :=
  (congrArg (fun f => f.hom v) (relativeHomology.boundary_naturality ℤ
    ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P))
    (Set.subset_univ (above P U)) (Set.subset_univ _) (Set.mapsTo_univ _ _)
    (mapsTo_deck P U g) k)).symm

variable {P}

/-- Value. Modulo the fibre over one configuration, with a marked point, no covering transformation
but the identity acts on the relative homology of degree one as the identity. -/
theorem relativeDeckAction_ne_one (hP : P.Nonempty) (c : PairConfig P)
    {g : Multiplicative (ℤ × ℤ)} (hg : g ≠ 1) : relativeDeckAction P {c} 1 g ≠ 1 := by
  have hd : DiscreteTopology (above P {c}) :=
    ((LKCover.isCoveringMap_proj P) c).discreteTopology_fiber
  have hp := LKCoverSanity.pathConnectedSpace_of_nonempty hP
  obtain ⟨x, hx⟩ := LKCover.proj_surjective P c
  let f := restrictPair ((LKCover.deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P))
    (mapsTo_deck P {c} g)
  let y : above P {c} := ⟨x, hx⟩
  obtain ⟨v, hv⟩ := SingularHomology.exists_boundary_eq ℤ (above P {c}) y (f y)
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_pointClass_single ℤ (above P {c})
  intro h
  have hne : ∀ z, f z ≠ z := fun z hz =>
    RepresentationSanity.deck_ne_self P g hg z (congrArg Subtype.val hz)
  have h1 : pointClass ℤ (f y) - pointClass ℤ y = pointClass ℤ (f (f y)) - pointClass ℤ (f y) := by
    rw [← homologyMap_pointClass, ← homologyMap_pointClass, ← map_sub, homologyMap_pointClass,
      ← hv, ← boundary_relativeDeckAction, h]
    rfl
  have h2 := congrArg (fun z => Φ z (f y)) h1
  simp only [map_sub, hΦ, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (hne _), Finsupp.single_eq_of_ne (hne _).symm] at h2
  omega

end Published3.LawrenceKrammer
