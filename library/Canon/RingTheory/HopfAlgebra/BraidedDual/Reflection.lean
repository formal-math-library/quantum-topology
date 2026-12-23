import Canon.RingTheory.HopfAlgebra.BraidedDual
import Canon.RepresentationTheory.QuantumGroup.LusztigForm
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open TensorProduct Coalgebra WithConv

universe u v w

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- Majid's braided dual `H̃`: the subalgebra `H° ⊆ H*` spanned by the matrix coefficients of
finite-dimensional `H`-modules (the co-end of locally finite `H`-modules), with the co-end product.
For `x = c_{φ,v}`, `y = c_{ψ,w}` (`c_{φ,v}(z) = φ(z v)`) the co-end multiplication moves `W*` past
`V* ⊗ V` by the braiding, i.e. `R` acts between `V* ⊗ V` (through `Δ`) and `W*`:
`(Δ ⊗ id)(R) = R₁₃ R₂₃`. In the bimodule action `((a ⊗ b) ▷ x)(z) = x(S(a) z b)` (legs `1, 2` on
`x`, `3, 4` on `y`) the product is `x · y = m(R₁₃ R₂₃ ▷ (x ⊗ y))`,
`(x · y)(z) = ∑ x(S(aᵢ) z₍₁₎ aⱼ) y(S(aᵢ' aⱼ') z₍₂₎)` for `R = ∑ aᵢ ⊗ aᵢ'`. (BZBJ's printed
`R₁₃ R₁₄` of Definition 6.12 is, as we read it, in another leg labelling; in this action, as we formalise it, it differs from the co-end
product: evaluation at `1` fails to be multiplicative.) `H°` is closed under the product: each
`x ↦ x(S(a) · b)` preserves matrix coefficients of a module, and `H°` is closed under convolution.
See more: ganev-jordan-safronov, §3.3.1, unnumbered, p. 21.
See more: bzbj-integrating-quantum-groups, §6.1, unnumbered.
Catalogue: qt-def-braided-dual-of-a-quasi-triangular-hopf-algebra-majid. -/
def braidedFiniteDualMul (R : (H ⊗[k] H)ˣ) (x y : finiteDual k H) : finiteDual k H :=
  let act : H ⊗[k] H →ₗ[k] H →ₗ[k] H := sandwich ∘ₗ TensorProduct.map (antipode k) LinearMap.id
  let e₁₃ : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] (H ⊗[k] H) := Algebra.TensorProduct.map
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeLeft
  let e₂₃ : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] (H ⊗[k] H) := Algebra.TensorProduct.map
    Algebra.TensorProduct.includeRight Algebra.TensorProduct.includeLeft
  let T := e₁₃ (R : H ⊗[k] H) * e₂₃ (R : H ⊗[k] H)
  ⟨toConv (LinearMap.mul' k k ∘ₗ TensorProduct.map x.1.ofConv y.1.ofConv ∘ₗ
    homTensorHomMap (RingHom.id k) H H H H (TensorProduct.map act act T) ∘ₗ comul), by
    have hA (f : WithConv (Module.Dual k H)) (hf : f ∈ finiteDual k H) (p : H ⊗[k] H) :
        toConv (f.ofConv ∘ₗ act p) ∈ finiteDual k H := by
      obtain ⟨X, v, φ, rfl⟩ := hf
      induction p using TensorProduct.induction_on with
      | zero => simpa only [map_zero, LinearMap.comp_zero, toConv_zero] using zero_mem _
      | tmul a b =>
        refine ⟨X, X.ρ b v, φ ∘ₗ X.ρ (antipode k a), ofConv_injective (LinearMap.ext fun z => ?_)⟩
        simp only [act, sandwich, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
          LinearMap.applyₗ_apply_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.mulLeftRight_apply, map_mul,
          Module.End.mul_apply]
      | add p p' hp hp' => simpa only [map_add, LinearMap.comp_add, toConv_add] using add_mem hp hp'
    have hB (t : (H ⊗[k] H) ⊗[k] (H ⊗[k] H)) : toConv (LinearMap.mul' k k ∘ₗ
        TensorProduct.map x.1.ofConv y.1.ofConv ∘ₗ
        homTensorHomMap (RingHom.id k) H H H H (TensorProduct.map act act t) ∘ₗ comul) ∈
          finiteDual k H := by
      induction t using TensorProduct.induction_on with
      | zero => simpa only [map_zero, LinearMap.zero_comp, LinearMap.comp_zero, toConv_zero]
          using zero_mem _
      | tmul p p' =>
        have := mul_mem (hA x.1 x.2 p) (hA y.1 y.2 p')
        rw [LinearMap.convMul_def] at this
        simpa only [TensorProduct.map_tmul, homTensorHomMap_apply, ofConv_toConv,
          ← LinearMap.comp_assoc, ← TensorProduct.map_comp] using this
      | add t t' ht ht' => simpa only [map_add, LinearMap.add_comp, LinearMap.comp_add,
          toConv_add] using add_mem ht ht'
    exact hB T⟩

/-- The Rosso homomorphism `H̃ → H`, `f ↦ (f ⊗ id)(R₂₁ R₁₂)` (BZBJ §6.1): `secondLegs (R₂₁ R)`
restricted to the braided dual `H°`, which is the Drinfeld–Reshetikhin map
`drinfeldReshetikhinMap R₂₁` (`(id ⊗ f)(R R₂₁)`). For quasitriangular `R` it sends `ε` to `1`
and (BZBJ) is multiplicative for `braidedFiniteDualMul R`. For `H = U_R^L(𝔤)` it is
`(id ⊗ ev) ∘ Δ`, `Δ : O_R(G) → U_R^L ⊗ O_R(G)` the coaction with `τ_V(h ⊗ v) = h₍₁₎.v ⊗ h₍₂₎`
and `ev` evaluation at `1`.
See more: ganev-jordan-safronov, §3.3.1, unnumbered, p. 22.
See more: bzbj-integrating-quantum-groups, §6.1, unnumbered.
Catalogue: qt-con-rosso-isomorphism-rosso-homomorphism. -/
def rossoHom (R : H ⊗[k] H) : finiteDual k H →ₗ[k] H :=
  secondLegs (TensorProduct.comm k H H R * R) ∘ₗ (WithConv.linearEquiv k _).toLinearMap ∘ₗ
    (finiteDual k H).val.toLinearMap

end HopfAlgebra

namespace QuantumGroup

variable {k : Type u} [Field k] {I : Type} {A : Matrix I I ℤ} {d : I → ℕ} {q : kˣ}
  {O : Type w} [Ring O] [Algebra k O]

/-- The `u_q(𝔤)`-coaction on a `U_q^L`-comodule algebra `O` (for `O = O_q(G)`, `q^ℓ = 1`, `ℓ > 1`
odd): the unique `δ' : O → u_q ⊗ O` with `(incl ⊗ id) ∘ δ' = δ`, when `δ` lands in `u_q ⊗ O`
(`incl ⊗ id` is injective over a field). The hypothesis `hδ` says that every `δ x` lies in the
range of `incl ⊗ id`.
See more: ganev-jordan-safronov, §3.3.2, unnumbered, p. 22.
Catalogue: qt-con-small-quantum-group-coaction-on-the-reflection-equation-alge. -/
def LusztigAt.smallCoaction (δ : O →ₐ[k] LusztigAt k A d q ⊗[k] O)
    (hδ : ∀ x, δ x ∈ (Algebra.TensorProduct.map (LusztigAt.smallQuantumGroup k A d q).val
      (AlgHom.id k O)).range) :
    O →ₐ[k] LusztigAt.smallQuantumGroup k A d q ⊗[k] O :=
  (AlgEquiv.ofInjective (Algebra.TensorProduct.map (LusztigAt.smallQuantumGroup k A d q).val
    (AlgHom.id k O)) (Module.Flat.rTensor_preserves_injective_linearMap (M := O)
      (LusztigAt.smallQuantumGroup k A d q).val.toLinearMap Subtype.val_injective)).symm.toAlgHom
    |>.comp (δ.codRestrict _ hδ)

end QuantumGroup

namespace Algebra

variable {k : Type u} [Field k] {Z : Type v} [CommRing Z] [Algebra k Z] {O : Type w} [Ring O]
  [Algebra k O]

/-- The relations `ι z = ξ*(z) · 1` (`z ∈ Z`) cutting out the fiber of `O` over the point `ξ*`.
See more: ganev-jordan-safronov, §3.3.2, unnumbered, p. 22.
Catalogue: qt-def-fiber-of-the-reflection-equation-algebra-at-a-point. -/
def fiberRel (ι : Z →ₐ[k] O) (χ : Z →ₐ[k] k) (a b : O) : Prop :=
  ∃ z, a = ι z ∧ b = algebraMap k O (χ z)

/-- The fiber `O ⊗_Z k` of `O` over the point `χ : Z → k` of `Spec Z`, `Z → O` central; for
`O = O_q(G)`, `Z = O(G)` embedded by `Fr*` and `χ = ξ*` evaluation at `ξ ∈ G`, this is
`o_q(G; ξ)`. As an algebra: `O` modulo the two-sided ideal generated by `ι z - χ(z)`.
See more: ganev-jordan-safronov, §3.3.2, unnumbered, p. 22.
Catalogue: qt-def-fiber-of-the-reflection-equation-algebra-at-a-point. -/
abbrev FiberAt (ι : Z →ₐ[k] O) (χ : Z →ₐ[k] k) : Type w := RingQuot (fiberRel ι χ)

/-- The comodule-algebra structure of `o_q(G; ξ)`: a coaction `c : O → B ⊗ O` (for `B = u_q(𝔤)`)
trivial on `ι(Z)` descends to `O ⊗_Z k → B ⊗ (O ⊗_Z k)`.
See more: ganev-jordan-safronov, §3.3.2, unnumbered, p. 22.
Catalogue: qt-def-fiber-of-the-reflection-equation-algebra-at-a-point. -/
def FiberAt.coaction {ι : Z →ₐ[k] O} {χ : Z →ₐ[k] k} {B : Type*} [Ring B] [Algebra k B]
    (c : O →ₐ[k] B ⊗[k] O) (hc : ∀ z, c (ι z) = 1 ⊗ₜ ι z) :
    FiberAt ι χ →ₐ[k] B ⊗[k] FiberAt ι χ :=
  RingQuot.liftAlgHom k ⟨(Algebra.TensorProduct.map (AlgHom.id k B)
    (RingQuot.mkAlgHom k (fiberRel ι χ))).comp c, by
    rintro _ _ ⟨z, rfl, rfl⟩
    have h1 := RingQuot.mkAlgHom_rel k (show fiberRel ι χ (ι z) _ from ⟨z, rfl, rfl⟩)
    simp only [AlgHom.coe_comp, Function.comp_apply, hc, Algebra.TensorProduct.map_tmul, h1,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, TensorProduct.tmul_smul,
      Algebra.TensorProduct.one_def]⟩

end Algebra
