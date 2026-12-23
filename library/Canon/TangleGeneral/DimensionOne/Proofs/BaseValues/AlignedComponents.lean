import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Caps

/-!
# Configurations at an aligned label with universal caps

At an aligned label the configurations are equivalent to the boundary data of based universal caps.
So their universal capped ones have the value of the based universal caps.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_components_of_isPullback`: chosen components of a
  fibre product over an equivalent space.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- **Chosen components of a fibre product over an equivalent space.**  Let `M` be the fibre
product of a fibration `κ` and a map `r` out of `A`, let `e` be a weak equivalence into `A`, and
let the composite of a value on `A` with `S`, a set of components of `M`, be a weak equivalence.
Then so is the composite of the value with the components over `S` of the fibre product along
`e`. -/
theorem isWeakEquivalence_components_of_isPullback {Y' A B K M E : SSet.{0}} [SSet.KanComplex Y']
    [SSet.KanComplex A] {κ : K ⟶ B} [Fibration κ] {r : A ⟶ B} {e : Y' ⟶ A}
    (he : Canon.IsWeakEquivalence e) {m : M ⟶ A} {n : M ⟶ K} (sq : IsPullback m n r κ)
    (S : Set (SSet.π₀ M)) (v : A ⟶ E)
    (h : Canon.IsWeakEquivalence ((componentsSubcomplex M S).ι ≫ m ≫ v)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (sq.lift (pullback.fst (e ≫ r) κ ≫ e) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition)) ⁻¹' S)).ι ≫
          pullback.fst (e ≫ r) κ ≫ e ≫ v) := by
  let φ := sq.lift (pullback.fst (e ≫ r) κ ≫ e) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)
  have : Fibration m := HigherCat.fibration_of_isPullback sq.flip
  have hφm : φ ≫ m = pullback.fst (e ≫ r) κ ≫ e := sq.lift_fst _ _ _
  have big : IsPullback (pullback.fst (e ≫ r) κ) φ e m := by
    refine IsPullback.of_bot ?_ hφm.symm sq
    rw [sq.lift_snd]
    exact IsPullback.of_hasPullback (e ≫ r) κ
  let U := componentsSubcomplex M S
  have : Fibration U.ι := Canon.fibration_componentsSubcomplex_ι M S
  have : Fibration (U.ι ≫ m) := inferInstance
  have sq₂ := isPullback_componentsLift φ S
  have hc := Canon.IsWeakEquivalence.of_isPullback he (sq₂.paste_vert big.flip)
  convert hc.comp h using 1
  refine Eq.trans ?_ (Canon.componentsLift_ι_assoc S _ _ (m ≫ v)).symm
  exact (congrArg (_ ≫ ·) ((reassoc_of% hφm) v).symm).trans (Category.assoc _ _ _).symm

end TangleGeneral.DimensionOne
