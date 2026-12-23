/-
Left-invariant derivations of the functions on an affine group.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Translation
import Mathlib.RingTheory.Derivation.Lie

/-!
# Left-invariant derivations

A tangent vector at the unit of an affine group `G` extends to a left-invariant vector field, a
derivation of the algebra of functions on `G`.

## Main definition

* `Published3.invariantDerivation k H`: the left-invariant derivation of a tangent vector.
-/

noncomputable section

open Coalgebra TensorProduct HopfAlgebra WithConv

namespace Published3

variable (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H]

variable {k H} in
/-- The translation by a convolution product `(f * g) a = (f ⊗ g) (Δ a)` is the composite. -/
theorem formTranslateLinear_convMul (f g : WithConv (H →ₗ[k] k)) (a : H) :
    formTranslateLinear k H (f * g) a =
      formTranslateLinear k H f (formTranslateLinear k H g a) := by
  let T : (H →ₗ[k] k) → H ⊗[k] H → H := fun f z => TensorProduct.rid k H (f.lTensor H z)
  let S : H ⊗[k] H ⊗[k] H → H := fun z => TensorProduct.rid k H
    ((LinearMap.mul' k k ∘ₗ TensorProduct.map f.ofConv g.ofConv).lTensor H
      (TensorProduct.assoc k H H H z))
  have key : ∀ z : H ⊗[k] H, S (comul.rTensor H z) = T f.ofConv (comul (T g.ofConv z)) := by
    intro z
    simp only [S, T]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
        map_smul, map_smul]
      induction comul (R := k) x using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv, smul_add]
      | tmul u v => simp [smul_smul, mul_comm]
  change _ = T f.ofConv (comul (T g.ofConv (comul a)))
  rw [← key]
  simp only [S]
  rw [Coalgebra.coassoc_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  rfl

/-- The **left-invariant derivation** of a tangent vector at the unit. Let `H` be the algebra of
functions on the affine group `G`. The tangent vectors of `G` at the unit are the linear forms `ξ`
on `H` that satisfy `ξ (f g) = f(1) ξ(g) + ξ(f) g(1)`, and they form the Lie algebra of `G`. The
derivation of `ξ` is `δ_ξ = (id ⊗ ξ) ∘ Δ`, where `Δ` is the comultiplication, the map `H → H ⊗ H`
that corresponds to the multiplication of `G`. This is a homomorphism of Lie algebras.

See more: clay-harmonic-analysis-trace-formula p.393
Convention: any commutative Hopf algebra over a commutative ring in place of the functions on a linear algebraic group over an algebraically closed field. -/
def invariantDerivation : PointDerivation k H →ₗ⁅k⁆ Derivation k H H where
  toFun ξ := Derivation.mk' (formTranslateLinear k H (toConv (PointDerivation.toForm k H ξ)))
    (formTranslateLinear_toForm_mul ξ)
  map_add' ξ η := Derivation.ext fun a => by simp
  map_smul' c ξ := Derivation.ext fun a => by simp
  map_lie' {ξ η} := Derivation.ext fun a => by
    have h : toConv (PointDerivation.toForm k H ⁅ξ, η⁆) =
        toConv (PointDerivation.toForm k H ξ) * toConv (PointDerivation.toForm k H η) -
          toConv (PointDerivation.toForm k H η) * toConv (PointDerivation.toForm k H ξ) := rfl
    rw [Derivation.commutator_apply]
    change formTranslateLinear k H (toConv (PointDerivation.toForm k H ⁅ξ, η⁆)) a = _
    rw [h, map_sub, LinearMap.sub_apply, formTranslateLinear_convMul, formTranslateLinear_convMul]
    rfl

end Published3
