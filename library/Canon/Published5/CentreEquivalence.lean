import Canon.Lemmas.Published5.CentralizingFunctors
import Canon.Lemmas.Published5.InvertibleCentre
import Canon.Published5.InvertibleBimodule

/-!
# The equivalence of Drinfeld centres induced by an invertible bimodule category

Let `M` be a finite bimodule category over finite tensor categories `C` and `D`. A central object
`z` of `C` gives the bimodule functor `z ⊙ₗ -` from `M` to itself, and a central object `w` of `D`
gives the bimodule functor `- ⊙ᵣ w`. If `M` is invertible, then both functors, from the Drinfeld
centres of `C` and `D` to the category of bimodule functors from `M` to itself, are equivalences.
Together they give an equivalence of the two Drinfeld centres, which preserves the braiding.

## Main definitions

* `Published5.centreEquivalence`: the equivalence of Drinfeld centres that an invertible bimodule
  category induces.
* `Published5.centreEquivalenceBraided`: it is an equivalence of braided monoidal categories.

## Main results

* `Published5.IsInvertibleBimodule.isEquivalence_left`,
  `Published5.IsInvertibleBimodule.isEquivalence_right`: the functors `z ↦ z ⊙ₗ -` and
  `w ↦ - ⊙ᵣ w` are equivalences.
* `Published5.centreEquivalence_braiding`: the induced equivalence preserves the braiding.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory FurtherTheory TensorCat

universe w

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}

/-- If `M` is invertible, then `z ↦ z ⊙ₗ -` is an equivalence from the Drinfeld centre of `C` to the
category of bimodule functors from `M` to itself. -/
theorem IsInvertibleBimodule.isEquivalence_left (hM : IsInvertibleBimodule M) :
    (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence :=
  let ⟨_, ⟨cP⟩, ⟨cQ⟩⟩ := hM
  InvertibleCentre.isEquivalence_leftCentreFunctor cP cQ

/-- If `M` is invertible, then `w ↦ - ⊙ᵣ w` is an equivalence from the Drinfeld centre of `D` to the
category of bimodule functors from `M` to itself. -/
theorem IsInvertibleBimodule.isEquivalence_right (hM : IsInvertibleBimodule M) :
    (M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence :=
  let ⟨_, ⟨cP⟩, ⟨cQ⟩⟩ := hM
  InvertibleCentre.isEquivalence_rightCentreFunctor cP cQ

/-- The equivalence from the Drinfeld centre of `C` to the Drinfeld centre of `D` that an invertible
`C`-`D`-bimodule category `M` induces: `z` goes to `w` with `z ⊙ₗ - ≅ - ⊙ᵣ w`. It is the equivalence
`z ↦ z ⊙ₗ -` to the category of bimodule functors from `M` to itself followed by the inverse of the
equivalence `w ↦ - ⊙ᵣ w`.

See more: kong-zheng-center-functor-fully p.15
Convention: for finite tensor categories, with a unit that need not be simple. -/
def centreEquivalence (hM : IsInvertibleBimodule M) :
    DrinfeldCenter C.carrier ≌ DrinfeldCenter D.carrier :=
  have := hM.isEquivalence_left
  have := hM.isEquivalence_right
  (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).asEquivalence.trans
    (M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).asEquivalence.symm

/-- The monoidal structure of the functor between the Drinfeld centres, from those of `z ↦ z ⊙ₗ -`
and `w ↦ - ⊙ᵣ w`. -/
instance centreEquivalenceMonoidal (hM : IsInvertibleBimodule M) :
    (centreEquivalence hM).functor.Monoidal :=
  have := hM.isEquivalence_right
  let e := (M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).asEquivalence
  letI : e.functor.Monoidal :=
    (inferInstance : (M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).Monoidal)
  letI := e.inverseMonoidal
  (inferInstance : ((M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat) ⋙
    e.inverse).Monoidal)

/-- The equivalence of Drinfeld centres that an invertible bimodule category induces takes the
braiding of the first centre to the braiding of the second. -/
theorem centreEquivalence_braiding (hM : IsInvertibleBimodule M) (a b : DrinfeldCenter C.carrier) :
    Functor.LaxMonoidal.μ (centreEquivalence hM).functor a b ≫
        (centreEquivalence hM).functor.map (β_ a b).hom =
      (β_ _ _).hom ≫ Functor.LaxMonoidal.μ (centreEquivalence hM).functor b a :=
  have := hM.isEquivalence_right
  braided_comp_inverse (L := M.leftCentreFunctor) (R := M.rightCentreFunctor)
    (leftCentreModule M).braided
    (@MonoidalRightModule.braided _ _ _ _ _ _ _ (reverseBraiding _) _
      (rightCentreModule M).toMonoidalRightModule)
    M.centralize_leftCentre_rightCentre a b

/-- The equivalence from the Drinfeld centre of `C` to the Drinfeld centre of `D` that an invertible
`C`-`D`-bimodule category induces is a braided monoidal functor. -/
instance centreEquivalenceBraided (hM : IsInvertibleBimodule M) :
    (centreEquivalence hM).functor.Braided where
  braided := centreEquivalence_braiding hM

end Published5

end
