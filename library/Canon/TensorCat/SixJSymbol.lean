import Canon.TensorCat.FusionSpace
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The 6j-symbols of a semisimple multitensor category

Throughout, `C` is a multitensor category that is semisimple, its ground field `k` is
algebraically closed, a simple object `X_i` is chosen in each isomorphism class `i`, and
`H^l_{ij} = Hom(X_l, X_i ⊗ X_j)` are the fusion spaces (`TensorCat.fusionSpace`). A morphism
from `X_{i₄}` to a product of three simple objects factors through the simple summands of the
product of two of them, in one way for each bracketing:

* `TensorCat.leftBracketing`: from `⨁_j H^j_{i₁i₂} ⊗ H^{i₄}_{j i₃}` to
  `Hom(X_{i₄}, (X_{i₁} ⊗ X_{i₂}) ⊗ X_{i₃})`, `f ⊗ g ↦ g ≫ (f ▷ X_{i₃})`;
* `TensorCat.rightBracketing`: from `⨁_l H^{i₄}_{i₁l} ⊗ H^l_{i₂i₃}` to
  `Hom(X_{i₄}, X_{i₁} ⊗ (X_{i₂} ⊗ X_{i₃}))`, `a ⊗ b ↦ a ≫ (X_{i₁} ◁ b)`.

Both maps are bijective, and the two sums are the multiplicity spaces of `X_{i₄}` in the two
products. The associator, read through these bijections, is a linear isomorphism between the
two sums, `TensorCat.associatorOnMultiplicities`, and its matrix blocks are the 6j-symbols.

## Main definition

* `TensorCat.sixJSymbol k C i₁ i₂ i₃ i₄ j l`: the 6j-symbol, a linear map
  `H^j_{i₁i₂} ⊗ H^{i₄}_{j i₃} ⟶ H^{i₄}_{i₁l} ⊗ H^l_{i₂i₃}`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory TensorProduct DirectSum

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq (SimpleClass C)]

/-- The morphisms from `X_{i₄}` to `(X_{i₁} ⊗ X_{i₂}) ⊗ X_{i₃}` that pass through a simple
object `X_j` in the place of `X_{i₁} ⊗ X_{i₂}`: the linear map from
`⨁_j H^j_{i₁i₂} ⊗ H^{i₄}_{j i₃}` that sends `f ⊗ g`, in the summand of `j`, to the composite
`g ≫ (f ▷ X_{i₃})`. -/
noncomputable def leftBracketing (i₁ i₂ i₃ i₄ : SimpleClass C) :
    (⨁ j : SimpleClass C, fusionSpace k C i₁ i₂ j ⊗[k] fusionSpace k C j i₃ i₄) →ₗ[k]
      (i₄.out ⟶ (i₁.out ⊗ i₂.out) ⊗ i₃.out) :=
  DirectSum.toModule k (SimpleClass C) _ fun j =>
    TensorProduct.lift (LinearMap.mk₂ k
      (fun (f : j.out ⟶ i₁.out ⊗ i₂.out) (g : i₄.out ⟶ j.out ⊗ i₃.out) => g ≫ f ▷ i₃.out)
      (fun f f' g => (congrArg (g ≫ ·) (MonoidalPreadditive.add_whiskerRight f f')).trans
        (Preadditive.comp_add _ _ _ g (f ▷ i₃.out) (f' ▷ i₃.out)))
      (fun c f g => (congrArg (g ≫ ·) (MonoidalLinear.smul_whiskerRight c f i₃.out)).trans
        (Linear.comp_smul _ _ _ g c (f ▷ i₃.out)))
      (fun f g g' => Preadditive.add_comp _ _ _ g g' (f ▷ i₃.out))
      (fun c f g => Linear.smul_comp _ _ _ c g (f ▷ i₃.out)))

/-- The morphisms from `X_{i₄}` to `X_{i₁} ⊗ (X_{i₂} ⊗ X_{i₃})` that pass through a simple
object `X_l` in the place of `X_{i₂} ⊗ X_{i₃}`: the linear map from
`⨁_l H^{i₄}_{i₁l} ⊗ H^l_{i₂i₃}` that sends `a ⊗ b`, in the summand of `l`, to the composite
`a ≫ (X_{i₁} ◁ b)`. -/
noncomputable def rightBracketing (i₁ i₂ i₃ i₄ : SimpleClass C) :
    (⨁ l : SimpleClass C, fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l) →ₗ[k]
      (i₄.out ⟶ i₁.out ⊗ (i₂.out ⊗ i₃.out)) :=
  DirectSum.toModule k (SimpleClass C) _ fun l =>
    TensorProduct.lift (LinearMap.mk₂ k
      (fun (a : i₄.out ⟶ i₁.out ⊗ l.out) (b : l.out ⟶ i₂.out ⊗ i₃.out) => a ≫ i₁.out ◁ b)
      (fun a a' b => Preadditive.add_comp _ _ _ a a' (i₁.out ◁ b))
      (fun c a b => Linear.smul_comp _ _ _ c a (i₁.out ◁ b))
      (fun a b b' => (congrArg (a ≫ ·) (MonoidalPreadditive.whiskerLeft_add b b')).trans
        (Preadditive.comp_add _ _ _ a (i₁.out ◁ b) (i₁.out ◁ b')))
      (fun c a b => (congrArg (a ≫ ·) (MonoidalLinear.whiskerLeft_smul i₁.out c b)).trans
        (Linear.comp_smul _ _ _ a c (i₁.out ◁ b))))

/-- The associator on the multiplicity spaces of `X_{i₄}`: the linear map
`Φ^{i₄}_{i₁i₂i₃} : ⨁_j H^j_{i₁i₂} ⊗ H^{i₄}_{j i₃} ⟶ ⨁_l H^{i₄}_{i₁l} ⊗ H^l_{i₂i₃}` that
corresponds to the composition with the associator
`(X_{i₁} ⊗ X_{i₂}) ⊗ X_{i₃} ⟶ X_{i₁} ⊗ (X_{i₂} ⊗ X_{i₃})` when the two sums are identified
with the morphisms from `X_{i₄}` to the two products by `TensorCat.leftBracketing` and
`TensorCat.rightBracketing`. It is `0` if `TensorCat.rightBracketing` is not bijective, which
does not happen in a semisimple multitensor category over an algebraically closed field. -/
noncomputable def associatorOnMultiplicities (i₁ i₂ i₃ i₄ : SimpleClass C) :
    (⨁ j : SimpleClass C, fusionSpace k C i₁ i₂ j ⊗[k] fusionSpace k C j i₃ i₄) →ₗ[k]
      ⨁ l : SimpleClass C, fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l :=
  open Classical in
  if h : Function.Bijective (rightBracketing k C i₁ i₂ i₃ i₄) then
    (LinearEquiv.ofBijective (rightBracketing k C i₁ i₂ i₃ i₄) h).symm.toLinearMap ∘ₗ
      Linear.rightComp k i₄.out (α_ i₁.out i₂.out i₃.out).hom ∘ₗ leftBracketing k C i₁ i₂ i₃ i₄
  else 0

/-- The 6j-symbol of six isomorphism classes `i₁`, `i₂`, `i₃`, `i₄`, `j`, `l` of simple objects
of a semisimple multitensor category `C` over an algebraically closed field `k`: the linear map
`H^j_{i₁i₂} ⊗ H^{i₄}_{j i₃} ⟶ H^{i₄}_{i₁l} ⊗ H^l_{i₂i₃}` between tensor products of fusion
spaces which is the block, from the summand of `j` to the summand of `l`, of the isomorphism
`Φ^{i₄}_{i₁i₂i₃} : ⨁_j H^j_{i₁i₂} ⊗ H^{i₄}_{j i₃} ⟶ ⨁_l H^{i₄}_{i₁l} ⊗ H^l_{i₂i₃}` that the
associator `(X_{i₁} ⊗ X_{i₂}) ⊗ X_{i₃} ⟶ X_{i₁} ⊗ (X_{i₂} ⊗ X_{i₃})` induces on the
multiplicity spaces of `X_{i₄}`. So the 6j-symbols are determined by
`g ≫ (f ▷ X_{i₃}) ≫ α = ∑_l ∑_r a_r ≫ (X_{i₁} ◁ b_r)`, where `∑_r a_r ⊗ b_r` is the value of
the symbol with indices `j`, `l` at `f ⊗ g`.

Convention: `0` when `TensorCat.rightBracketing` is not bijective, which never happens for a semisimple multitensor category over an algebraically closed field; defined for every `k`-linear monoidal category with bilinear tensor product; `X_i` is the chosen representative `i.out` of the class `i`.

See more: egno-tensor-categories p.94
See more: egno-tensor-categories p.93
See more: egno-tensor-categories p.94 -/
noncomputable def sixJSymbol (i₁ i₂ i₃ i₄ j l : SimpleClass C) :
    fusionSpace k C i₁ i₂ j ⊗[k] fusionSpace k C j i₃ i₄ →ₗ[k]
      fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l :=
  DirectSum.component k (SimpleClass C)
      (fun l => fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l) l ∘ₗ
    associatorOnMultiplicities k C i₁ i₂ i₃ i₄ ∘ₗ
      DirectSum.lof k (SimpleClass C)
        (fun j => fusionSpace k C i₁ i₂ j ⊗[k] fusionSpace k C j i₃ i₄) j

end TensorCat
