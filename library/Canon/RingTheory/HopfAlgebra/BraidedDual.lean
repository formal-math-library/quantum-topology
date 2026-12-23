import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Canon.RingTheory.HopfAlgebra.Reconstruction
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open CategoryTheory TensorProduct Coalgebra WithConv

universe u v w

namespace HopfAlgebra

section Modules
variable (k : Type u) [CommRing k] {H : Type v} [Ring H] [Algebra k H]

/-- An `H`-module `M` is locally finite: each `m` generates a finitely generated `k`-submodule
`H m ≅ H ⧸ Ann(m)`. Over a field: every vector lies in a finite-dimensional submodule.
See more: bzbj-integrating-quantum-groups, §6, unnumbered.
Catalogue: qt-def-category-of-locally-finite-dimensional-representations. -/
def IsLocallyFinite : ObjectProperty (ModuleCat.{w} H) := fun M =>
  ∀ m : M, Module.Finite k (H ⧸ LinearMap.ker (LinearMap.toSpanSingleton H M m))

end Modules

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- BZBJ's coadjoint action `Ad(h)(f) = (x ↦ f(h₍₁₎ x S(h₍₂₎)))`, the transpose of `adjointAction`;
`Ad(gh) = Ad(h) ∘ Ad(g)`, a right action.
See more: bzbj-integrating-quantum-groups, §6.1, unnumbered.
Catalogue: qt-def-coadjoint-action. -/
def dualAdjointAction : H →ₗ[k] Module.Dual k H →ₗ[k] Module.Dual k H :=
  Module.Dual.transpose ∘ₗ adjointAction

variable (k H) in
/-- The ad-locally finite part `U'`: the `x ∈ H` lying in a finite-dimensional subspace stable
under `adjointAction`, i.e. whose adjoint orbit spans a finite-dimensional space.
See more: bzbj-integrating-quantum-groups, §6.1, unnumbered.
Catalogue: qt-def-ad-locally-finite-part. -/
def adLocallyFinitePart : Submodule k H where
  carrier := {x | ∃ W : Submodule k H, Module.Finite k W ∧ x ∈ W ∧
    ∀ h : H, ∀ w ∈ W, adjointAction (k := k) h w ∈ W}
  add_mem' := by
    rintro x y ⟨W, hW, hx, hWs⟩ ⟨W', hW', hy, hW's⟩
    refine ⟨W ⊔ W', inferInstance, Submodule.add_mem_sup hx hy, fun h w hw => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add]
    exact Submodule.add_mem_sup (hWs h a ha) (hW's h b hb)
  zero_mem' := ⟨⊥, inferInstance, Submodule.zero_mem _, fun h w hw => by
    rw [(Submodule.mem_bot k).1 hw, map_zero]; exact Submodule.zero_mem _⟩
  smul_mem' c x := by
    rintro ⟨W, hW, hx, hWs⟩
    exact ⟨W, hW, W.smul_mem c hx, hWs⟩

/-- The generators `(a_V)ᵢⱼ = vⁱ ⊗ vⱼ` of the reflection equation algebra `H̃₀`: the matrix
coefficients `h ↦ vⁱ(h vⱼ)` of `V` in the basis `b`.
See more: bzbj-integrating-quantum-groups, Remark 6.5.
Catalogue: qt-def-reflection-equation-algebra. -/
def FDRep.reflectionEquationMatrix {ι : Type*} (X : FDRep k H) (b : Module.Basis ι k X) :
    Matrix ι ι (Module.Dual k H) := fun i j => X.matrixCoefficient (b j ⊗ₜ b.coord i)

variable (k H) in
/-- The Heisenberg double `H* # H` on `H* ⊗ H`: `(f ⊗ h)(f' ⊗ h') = f (h₍₁₎ ▷ f') ⊗ h₍₂₎ h'`, with
the convolution product on `H*` and `(h ▷ f')(x) = f'(x h)` (left coregular action).
See more: bzbj-integrating-quantum-groups, §6.4, unnumbered.
See more: egno-tensor-categories, Definition 7.10.9.
Catalogue: qt-def-heisenberg-double. -/
def heisenbergDoubleMul : WithConv (Module.Dual k H) ⊗[k] H →ₗ[k]
    WithConv (Module.Dual k H) ⊗[k] H →ₗ[k] WithConv (Module.Dual k H) ⊗[k] H :=
  let act : H →ₗ[k] WithConv (Module.Dual k H) →ₗ[k] WithConv (Module.Dual k H) :=
    (WithConv.linearEquiv k (Module.Dual k H)).symm.conj.toLinearMap ∘ₗ
      Module.Dual.transpose ∘ₗ (LinearMap.mul k H).flip
  TensorProduct.curry <|
    TensorProduct.map (LinearMap.mul' k _ ∘ₗ (TensorProduct.lift act).lTensor _)
      (LinearMap.mul' k H) ∘ₗ (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
    ((TensorProduct.tensorTensorTensorComm k H H _ H).toLinearMap.lTensor _) ∘ₗ
    (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ ((comul : H →ₗ[k] H ⊗[k] H).lTensor _).rTensor _

variable (k H) in
/-- The quantum differential operators `D_q = U' ⋉ H°`, as a subspace of the Heisenberg double
`H* ⊗ H`: the span of `H° ⊗ U'`, where `H° = finiteDual k H` is the restricted dual, made of the
matrix coefficients of the finite-dimensional modules, and `U'` is the ad-locally finite part. For
`H = U_q(𝔤)` this is `D_q(G)`. The page writes a star for the dual; like the braided dual of its
§6.1 it lives on the restricted dual. The subspace contains the unit `ε ⊗ 1` of
`heisenbergDoubleMul` and is closed under that product.
See more: bzbj-integrating-quantum-groups, §6.4, unnumbered.
Catalogue: qt-def-quantum-differential-operators. -/
def quantumDifferentialOperators : Submodule k (WithConv (Module.Dual k H) ⊗[k] H) :=
  LinearMap.range
    (TensorProduct.map (finiteDual k H).val.toLinearMap (adLocallyFinitePart k H).subtype)

end HopfAlgebra
