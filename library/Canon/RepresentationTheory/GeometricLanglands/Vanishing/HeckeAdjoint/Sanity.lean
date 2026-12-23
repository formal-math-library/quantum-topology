import Canon.RepresentationTheory.GeometricLanglands.Vanishing.HeckeAdjoint
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Averaging.Sanity

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory ShriekSheafFormalism
  AlgebraicGeometry.Laumon ComplementaryLemmas.ShriekSheaf VanishingAveragingSanity

namespace VanishingHeckeAdjointSanity

section General

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {F : ShriekSheafFormalism C}
  {κ : Type*} [Field κ] {ι : (FGAlgCat κ)ᵒᵖ ⥤ C} [ι.Full] [ι.Faithful]

/-- `H^{-d}_{k,E}` is `H^d_{k,E}` on the reversed correspondence `(h^→, h^←)` of `Mod^d_k`, with
the same `π`, `L^d_E` and the same normalisation `ℚ_ℓ(dk/2)[dk]` (FGV §2.2: `Mod^{-d}_k` is
`Mod^d_k` with `h^←`, `h^→` reversed).
Catalogue: rt-con-functor-h-d-k-e. -/
theorem negAveragingFunctor_eq_averagingFunctor_reverse (τ : F.HalfTateTwist ι) {Mod Coh Bun : C}
    (hl hr : Mod ⟶ Bun) (π : Mod ⟶ Coh) (L : F.D Coh) (d k : ℕ) :
    negAveragingFunctor τ hl hr π L d k = averagingFunctor τ hr hl π L d k := rfl

end General

section Model

/-- `H^{-d}_{k,E}` on functions on the points over the field with four elements, for any
correspondence: the sum over the modifications with `h^← = y` of `K(h^→) L(π)`, times
`4^{-dk/2} = 2^{-dk}`.
Catalogue: rt-con-functor-h-d-k-e. -/
theorem negAveragingFunctor_points {Mod Coh Bun : Space F₄} (hl hr : Mod ⟶ Bun) (π : Mod ⟶ Coh)
    (K : valModel.D Bun) (L : valModel.D Coh) (d k : ℕ) (y : (rationalPoints F₄).obj Bun) :
    ((negAveragingFunctor valTwist hl hr π L d k).obj K).as y = (2 : ℚ) ^ (-((d * k : ℕ) : ℤ)) *
      ∑ᶠ x ∈ {x | (rationalPoints F₄).map hl x = y},
        K.as ((rationalPoints F₄).map hr x) * L.as ((rationalPoints F₄).map π x) :=
  normalize_apply _ _ _

/-- `H^{-d}_{k,E}` for one modification `M = false ↪ M'' = true`: it reads `K` on the larger
bundle and lands on the smaller one, with normalisation `2^{-dk}` (`ℚ_ℓ(+dk/2)[+dk]`):
`H^{-d}(K)(false) = 2^{-dk} K(true) L`, for every `K`, `L`, `d`, `k` (also `d = 0`).
Catalogue: rt-con-functor-h-d-k-e. -/
theorem negAveragingFunctor_apply (K : valModel.D (cst Bool)) (L : valModel.D (cst PUnit))
    (d k : ℕ) : ((negAveragingFunctor valTwist toFalse toTrue (𝟙 _) L d k).obj K).as false =
      (2 : ℚ) ^ (-((d * k : ℕ) : ℤ)) * (K.as true * L.as PUnit.unit) :=
  (normalize_apply _ _ _).trans (congrArg _ ((finsum_punit (fun _ ↦ false) _ false).trans
    (if_pos rfl)))

/-- `H^{-d}_{k,E}` lowers the degree: nothing lands on the larger bundle `true`, for every `K`,
`L`, `d`, `k`.
Catalogue: rt-con-functor-h-d-k-e. -/
theorem negAveragingFunctor_larger (K : valModel.D (cst Bool)) (L : valModel.D (cst PUnit))
    (d k : ℕ) : ((negAveragingFunctor valTwist toFalse toTrue (𝟙 _) L d k).obj K).as true = 0 :=
  (normalize_apply _ _ _).trans (mul_eq_zero_of_right _ ((finsum_punit (fun _ ↦ false) _ true).trans
    (if_neg Bool.noConfusion)))

/-- `H^{-1}_{2,E}(δ_{true})(false) = 5/4` for `L^1_E = 5`: the normalisation is
`ℚ_ℓ(1·2/2)[1·2]`, i.e. `2^{-2}`.
Catalogue: rt-con-functor-h-d-k-e. -/
theorem negAveragingFunctor_test :
    ((negAveragingFunctor valTwist toFalse toTrue (𝟙 _) (Discrete.mk fun _ ↦ (5 : ℚ)) 1 2).obj
      (Discrete.mk fun b : Bool ↦ if b then (1 : ℚ) else 0)).as false = 5 / 4 := by
  refine (negAveragingFunctor_apply _ _ 1 2).trans ?_
  norm_num

end Model

end VanishingHeckeAdjointSanity

end
