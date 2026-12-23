/-
The twisted braided duals of a quasitriangular Hopf algebra.
-/
import Canon.RingTheory.HopfAlgebra.Pairing
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Twisted braided duals

Let `H` be a Hopf algebra over a field with universal R-matrix `R` and antipode `S`, and `H°` its
restricted dual, the algebra of matrix coefficients of finite-dimensional modules.  Two copies of
`H` act on `H°` by `(g ⊗ a) ▷ f = (h ↦ f (g h S(a)))`, as in the coadjoint action.  So four copies
act on `H° ⊗ H°`: the positions `1`, `2` on the first factor and `3`, `4` on the second.  For an
integer `n` the `n`-twisted braided dual is the space `H°` with the product
`x · y = m (R₁₃ (R₃₁ R₁₃)ⁿ R₁₄ ▷ (x ⊗ y))`, where `m` is the product of `H°`.

## Main definitions

* `HopfAlgebra.kTwistedBraidedDualMul.act₁₃`, `HopfAlgebra.kTwistedBraidedDualMul.act₁₄`: the
  operators of `H ⊗ H` on `H° ⊗ H°` in the positions `1`, `3` and `1`, `4`.
* `HopfAlgebra.kTwistedBraidedDualMul hR n`: the product of the `n`-twisted braided dual.
-/

universe u v

noncomputable section

namespace HopfAlgebra

open TensorProduct WithConv

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

namespace kTwistedBraidedDualMul

variable (k H)

/-- The left coregular action `(a ⇀ f) h = f (h a)` of `H` on its restricted dual. -/
def coregularLeft : H →ₗ[k] Module.End k (finiteDual k H) where
  toFun a :=
    { toFun := fun f => ⟨toConv (f.1.ofConv ∘ₗ LinearMap.mulRight k a), by
        obtain ⟨X, v, φ, hf⟩ := f.2
        refine ⟨X, X.ρ a v, φ, ofConv_injective (LinearMap.ext fun h => ?_)⟩
        simp [← hf, map_mul]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' a b := LinearMap.ext fun f => Subtype.ext <| ofConv_injective <| LinearMap.ext fun h =>
    (congrArg f.1.ofConv (mul_add h a b)).trans (map_add f.1.ofConv _ _)
  map_smul' c a := LinearMap.ext fun f => Subtype.ext <| ofConv_injective <| LinearMap.ext fun h =>
    (congrArg f.1.ofConv (mul_smul_comm c h a)).trans (map_smul f.1.ofConv c _)

/-- The right coregular action `(f ↼ g) h = f (g h)` of `H` on its restricted dual. -/
def coregularRight : H →ₗ[k] Module.End k (finiteDual k H) where
  toFun g :=
    { toFun := fun f => ⟨toConv (f.1.ofConv ∘ₗ LinearMap.mulLeft k g), by
        obtain ⟨X, v, φ, hf⟩ := f.2
        refine ⟨X, v, φ ∘ₗ X.ρ g, ofConv_injective (LinearMap.ext fun h => ?_)⟩
        simp [← hf, map_mul]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' a b := LinearMap.ext fun f => Subtype.ext <| ofConv_injective <| LinearMap.ext fun h =>
    (congrArg f.1.ofConv (add_mul a b h)).trans (map_add f.1.ofConv _ _)
  map_smul' c a := LinearMap.ext fun f => Subtype.ext <| ofConv_injective <| LinearMap.ext fun h =>
    (congrArg f.1.ofConv (smul_mul_assoc c a h)).trans (map_smul f.1.ofConv c _)

variable {k H}

/-- The operator of an element of `H ⊗ H` in the positions `1`, `3`: for `c ⊗ d` it is
`x ⊗ y ↦ x (c ·) ⊗ y (d ·)`. -/
def act₁₃ : H ⊗[k] H →ₗ[k] Module.End k (finiteDual k H ⊗[k] finiteDual k H) :=
  homTensorHomMap (RingHom.id k) _ _ _ _ ∘ₗ
    TensorProduct.map (coregularRight k H) (coregularRight k H)

/-- The operator of an element of `H ⊗ H` in the positions `1`, `4`: for `a ⊗ b` it is
`x ⊗ y ↦ x (a ·) ⊗ y (· S(b))`. -/
def act₁₄ : H ⊗[k] H →ₗ[k] Module.End k (finiteDual k H ⊗[k] finiteDual k H) :=
  homTensorHomMap (RingHom.id k) _ _ _ _ ∘ₗ
    TensorProduct.map (coregularRight k H) (coregularLeft k H ∘ₗ antipode k)

variable {R : H ⊗[k] H}

/-- The double braiding `R R₂₁` of a universal R-matrix, as an invertible element of `H ⊗ H`. Its
operator in the positions `1`, `3` is the composite `R₃₁ R₁₃`, first `R₁₃` and then `R₃₁`. -/
def doubleBraiding (hR : IsQuasitriangular R) : (H ⊗[k] H)ˣ :=
  hR.isUnit.unit * Units.map (Algebra.TensorProduct.comm k H H).toAlgHom.toMonoidHom hR.isUnit.unit

end kTwistedBraidedDualMul

open kTwistedBraidedDualMul in
/-- The **`n`-twisted braided dual** `H̃ₙ` of a Hopf algebra `H` with universal R-matrix `R`: the
restricted dual `H°` (`finiteDual k H`) with the product
`x · y = m (R₁₃ (R₃₁ R₁₃)ⁿ R₁₄ ▷ (x ⊗ y))`, given as a bilinear map on `H°`.  Here `m` is the
product of `H°`.  The positions `1`, `2` act on `x` and `3`, `4` on `y`, each pair by
`(g ⊗ a) ▷ f = (h ↦ f (g h S(a)))`, as in the coadjoint action of BZBJ §6.1.  Products and powers
are those of operators on `H° ⊗ H°`, and for negative `n` the power is that of the inverse.

See more: standard textbooks
See more: bzbj-integrating-quantum-groups p.48 ; bzbj-integrating-quantum-groups p.42
Convention: positions 2 and 4 act through the antipode, as in the coadjoint action of p.42, where the entry has the bare coregular action; `R₁₄` stands behind the power, not before it. Read so, the product is associative for every `n` (proved). For `n = 0` that order makes no difference. -/
def kTwistedBraidedDualMul {R : H ⊗[k] H} (hR : IsQuasitriangular R) (n : ℤ) :
    finiteDual k H →ₗ[k] finiteDual k H →ₗ[k] finiteDual k H :=
  TensorProduct.curry <| LinearMap.mul' k (finiteDual k H) ∘ₗ
    act₁₃ R ∘ₗ act₁₃ (Units.val (doubleBraiding hR ^ n)) ∘ₗ act₁₄ R

end HopfAlgebra

end
