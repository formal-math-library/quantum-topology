import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.PlainInvariance
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# The weighted sum under a change of framings

A change of the framings of a link multiplies the term of each colouring in the weighted sum of a
numbered diagram by the twist scalars of the colours to the changes of the framing numbers.

## Main results

* `Canon.colouringSum_eq_sum_of_framings`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped ContDiff

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [HasScalarEnd_o k (𝟙_ C)] [Finite (SimpleClass C)]

/-- **Changing framings**: the weighted sum of a numbered diagram of a link is, over the
colourings, that of a numbered diagram with other framings with the twist scalars to the
differences of the framing numbers. -/
theorem colouringSum_eq_sum_of_framings {M : Link}
    {φ φ' : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (M.curve i) (φ i)} {hφ' : ∀ i, IsFraming (M.curve i) (φ' i)}
    {d d' : SlicedTangle (Fin M.numComponents) (SlicedTangle.NoCoupon (Fin M.numComponents)) [] []}
    (h : SlicedTangle.IsNumberedDiagram (F := ⟨M, φ, hφ⟩) d)
    (h' : SlicedTangle.IsNumberedDiagram (F := ⟨M, φ', hφ'⟩) d') (hd' : d'.IsComponentLabelled) :
    colouringSum k C d' hd' = ∑ f : Fin M.numComponents → SimpleClass C,
      (∏ i, qdim k (f i).rep) *
        (∏ i, twistScalar k (f i).rep ^ ((⟨M, φ', hφ'⟩ : SpatialFramedLink).framingNumber i -
          (⟨M, φ, hφ⟩ : SpatialFramedLink).framingNumber i)) *
        endScalar k (X := 𝟙_ C)
          (d.eval (fun i => (f i).rep) (SlicedTangle.noCouponMap fun i => (f i).rep)) := by
  rw [colouringSum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mul_assoc]
  congr 1
  let θ : Fin M.numComponents → kˣ := fun i =>
    Units.mk0 (twistScalar k (f i).rep) (twistScalar_ne_zero _)
  have e := SlicedTangle.eval_eq_smul_of_plainIsotopic (F := fun i => (f i).rep) (θ := θ)
    (fun i => twist_eq_smul (f i).rep) (d := d') (d' := d)
    (SlicedTangle.plainIsotopic_of_isNumberedDiagram h h').symm
  refine (congrArg (fun g : 𝟙_ C ⟶ 𝟙_ C => endScalar k g) e).trans ?_
  refine (endScalar_smul _ _).trans ?_
  rw [h.selfWeight_eq, h'.selfWeight_eq, ← Finset.prod_div_distrib, Units.coe_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, zpow_sub₀ (twistScalar_ne_zero _), div_eq_mul_inv]
  rfl

end Canon

end
