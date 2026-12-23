import Canon.QuantumGroup.HadicWeightRepTensor
import Canon.QuantumGroup.HadicWeightRep.Sanity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the tensor product of weight representations of the h-adic quantum group

The operators of a tensor product are computed on pure tensors; the trivial representation is a
unit on both sides, through the canonical isomorphisms `ℂ⟦X⟧ ⊗ M ≃ M ≃ M ⊗ ℂ⟦X⟧`; in every tensor
product the tensor of two highest weight vectors and the next vector of the Clebsch–Gordan rule
are killed by `E_i`.  The tensor square of the fundamental representation `V` of the quantum
group of `sl₂` is worked out: the values of `H x`, `E` and `F` on the four basis tensors, its
weights `2`, `0`, `-2`, its rank `4`, the failure of the flip to commute with `E`, and its
Clebsch–Gordan decomposition into the triplet spanned by `v₊ ⊗ v₊`,
`v₋ ⊗ v₊ + q⁻¹ • v₊ ⊗ v₋`, `v₋ ⊗ v₋` and the singlet spanned by the invariant vector
`v₊ ⊗ v₋ - q⁻¹ • v₋ ⊗ v₊`.
-/

namespace QuantumGroup.HadicWeightRep

noncomputable section

open PowerSeries TensorProduct

/-! ### The operators on pure tensors -/

/-- `E_i` acts on a pure tensor through `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem tensorObj_E_tmul {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
    {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
    {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N : HadicWeightRep Λ B α) (i : ι) (v : M.M) (w : N.M) :
    (tensorObj M N).E i (v ⊗ₜ[ℂ⟦X⟧] w) =
      M.E i v ⊗ₜ[ℂ⟦X⟧] N.K (α i) w + v ⊗ₜ[ℂ⟦X⟧] N.E i w :=
  rfl

/-- `F_i` acts on a pure tensor through `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem tensorObj_F_tmul {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
    {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
    {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N : HadicWeightRep Λ B α) (i : ι) (v : M.M) (w : N.M) :
    (tensorObj M N).F i (v ⊗ₜ[ℂ⟦X⟧] w) =
      M.F i v ⊗ₜ[ℂ⟦X⟧] w + M.K (-α i) v ⊗ₜ[ℂ⟦X⟧] N.F i w :=
  rfl

/-- An element `x` of `𝔥` acts on a pure tensor through `Δ x = x ⊗ 1 + 1 ⊗ x`. -/
theorem tensorObj_H_tmul {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
    {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
    {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N : HadicWeightRep Λ B α) (x : 𝔥) (v : M.M) (w : N.M) :
    (tensorObj M N).H x (v ⊗ₜ[ℂ⟦X⟧] w) = M.H x v ⊗ₜ[ℂ⟦X⟧] w + v ⊗ₜ[ℂ⟦X⟧] N.H x w :=
  rfl

/-- `K_μ` is group-like: it acts on a pure tensor through `Δ K_μ = K_μ ⊗ K_μ`. -/
theorem tensorObj_K_tmul {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
    {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
    {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N : HadicWeightRep Λ B α) (μ : Module.Dual ℂ 𝔥) (v : M.M)
    (w : N.M) :
    (tensorObj M N).K μ (v ⊗ₜ[ℂ⟦X⟧] w) = M.K μ v ⊗ₜ[ℂ⟦X⟧] N.K μ w :=
  rfl

/-- Weights add: the tensor of vectors of weights `l` and `m` has weight `l + m`. -/
theorem tensorObj_tmul_mem_weightSpace {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N : HadicWeightRep Λ B α) (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M)
    (hv : v ∈ weightSpace M.H l) (hw : w ∈ weightSpace N.H m) :
    v ⊗ₜ[ℂ⟦X⟧] w ∈ weightSpace (tensorObj M N).H (l + m) :=
  tmul_mem_weightSpace M N hv hw

/-- The rank of a tensor product is the product of the ranks. -/
theorem finrank_tensorObj {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
    {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
    {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] (M N : HadicWeightRep Λ B α) :
    Module.finrank ℂ⟦X⟧ (tensorObj M N).M =
      Module.finrank ℂ⟦X⟧ M.M * Module.finrank ℂ⟦X⟧ N.M :=
  Module.finrank_tensorProduct

/-! ### Coassociativity and functoriality -/

/-- Coassociativity: the associativity isomorphism of the tensor product of modules intertwines
the operators `E i` of `(M ⊗ N) ⊗ P` and of `M ⊗ (N ⊗ P)`. -/
theorem tensorObj_assoc_comp_E {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N P : HadicWeightRep Λ B α) (i : ι) :
    (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap ∘ₗ (tensorObj (tensorObj M N) P).E i =
      (tensorObj M (tensorObj N P)).E i ∘ₗ (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap :=
  assoc_comp_E M N P i

/-- Coassociativity for the operators `F i`. -/
theorem tensorObj_assoc_comp_F {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N P : HadicWeightRep Λ B α) (i : ι) :
    (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap ∘ₗ (tensorObj (tensorObj M N) P).F i =
      (tensorObj M (tensorObj N P)).F i ∘ₗ (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap :=
  assoc_comp_F M N P i

/-- Coassociativity for the operators `H x`. -/
theorem tensorObj_assoc_comp_H {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N P : HadicWeightRep Λ B α) (x : 𝔥) :
    (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap ∘ₗ (tensorObj (tensorObj M N) P).H x =
      (tensorObj M (tensorObj N P)).H x ∘ₗ (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap :=
  assoc_comp_H M N P x

/-- The tensor product of two morphisms of weight representations commutes with the operators
`E i` of the tensor products. -/
theorem tensorObj_map_comp_E {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N M' N' : HadicWeightRep Λ B α) (f : Hom M M') (g : Hom N N') (i : ι) :
    TensorProduct.map f.hom g.hom ∘ₗ (tensorObj M N).E i =
      (tensorObj M' N').E i ∘ₗ TensorProduct.map f.hom g.hom :=
  map_comp_tensorE f g i

/-- The tensor product of two morphisms commutes with the operators `F i`. -/
theorem tensorObj_map_comp_F {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N M' N' : HadicWeightRep Λ B α) (f : Hom M M') (g : Hom N N') (i : ι) :
    TensorProduct.map f.hom g.hom ∘ₗ (tensorObj M N).F i =
      (tensorObj M' N').F i ∘ₗ TensorProduct.map f.hom g.hom :=
  map_comp_tensorF f g i

/-! ### The counit -/

/-- The counit `ε (E_i) = 0`, `ε (K_i) = 1` on the right: if `E i` is zero and `K (α i)` is the
identity on `N`, then `E i` acts on the tensor product of `M` and `N` as `E i ⊗ 1`. -/
theorem tensorObj_E_of_counit_right {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N : HadicWeightRep Λ B α) (i : ι) (hE : N.E i = 0) (hK : N.K (α i) = 1) :
    (tensorObj M N).E i = TensorProduct.map (M.E i) 1 := by
  change tensorE M N i = _
  rw [tensorE, hE, hK, TensorProduct.map_zero_right, add_zero]

/-- The counit `ε (E_i) = 0` on the left: if `E i` is zero on `M`, then `E i` acts on the tensor
product of `M` and `N` as `1 ⊗ E i`. -/
theorem tensorObj_E_of_counit_left {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N : HadicWeightRep Λ B α) (i : ι) (hE : M.E i = 0) :
    (tensorObj M N).E i = TensorProduct.map 1 (N.E i) := by
  change tensorE M N i = _
  rw [tensorE, hE, TensorProduct.map_zero_left, zero_add]

/-- The counit `ε (F_i) = 0`, `ε (K_i⁻¹) = 1` on the left: if `F i` is zero and `K (-α i)` is
the identity on `M`, then `F i` acts on the tensor product of `M` and `N` as `1 ⊗ F i`. -/
theorem tensorObj_F_of_counit_left {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N : HadicWeightRep Λ B α) (i : ι) (hF : M.F i = 0) (hK : M.K (-α i) = 1) :
    (tensorObj M N).F i = TensorProduct.map 1 (N.F i) := by
  change tensorF M N i = _
  rw [tensorF, hF, hK, TensorProduct.map_zero_left, zero_add]

/-- The counit `ε (F_i) = 0` on the right: if `F i` is zero on `N`, then `F i` acts on the tensor
product of `M` and `N` as `F i ⊗ 1`. -/
theorem tensorObj_F_of_counit_right {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
    (M N : HadicWeightRep Λ B α) (i : ι) (hF : N.F i = 0) :
    (tensorObj M N).F i = TensorProduct.map (M.F i) 1 := by
  change tensorF M N i = _
  rw [tensorF, hF, TensorProduct.map_zero_right, add_zero]

/-! ### The trivial representation is a unit -/

section Unit

open CategoryTheory

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- A bijective morphism of weight representations is an isomorphism. -/
theorem isIso_of_bijective {M N : HadicWeightRep Λ B α} (f : M ⟶ N)
    (hf : Function.Bijective f.hom) : IsIso f := by
  have key : ∀ (a : Module.End ℂ⟦X⟧ M.M) (b : Module.End ℂ⟦X⟧ N.M), f.hom ∘ₗ a = b ∘ₗ f.hom →
      (LinearEquiv.ofBijective f.hom hf).symm.toLinearMap ∘ₗ b =
        a ∘ₗ (LinearEquiv.ofBijective f.hom hf).symm.toLinearMap := by
    intro a b h
    refine LinearMap.ext fun w => (LinearEquiv.ofBijective f.hom hf).injective ?_
    have h1 := LinearMap.congr_fun h ((LinearEquiv.ofBijective f.hom hf).symm w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1 ⊢
    rw [LinearEquiv.ofBijective_apply, h1]
    exact congrArg b ((LinearEquiv.ofBijective f.hom hf).apply_symm_apply w).symm
  exact ⟨⟨⟨(LinearEquiv.ofBijective f.hom hf).symm.toLinearMap, fun x => key _ _ (f.comm_H x),
    fun i => key _ _ (f.comm_E i), fun i => key _ _ (f.comm_F i)⟩,
    Hom.ext (LinearMap.ext fun v => (LinearEquiv.ofBijective f.hom hf).symm_apply_apply v),
    Hom.ext (LinearMap.ext fun w => (LinearEquiv.ofBijective f.hom hf).apply_symm_apply w)⟩⟩

/-- The left unit morphism `1 ⊗ M ⟶ M` for the trivial representation `1`: the canonical map
`r ⊗ v ↦ r • v`.  It commutes with the operators because `ε (x) = 0` for `x` in `𝔥`,
`ε (E_i) = ε (F_i) = 0` and `ε (K_i) = 1`. -/
def trivialRepLeftUnitor (M : HadicWeightRep Λ B α) : tensorObj (trivialRep Λ B α) M ⟶ M where
  hom := (TensorProduct.lid ℂ⟦X⟧ M.M).toLinearMap
  comm_H x := lid_comp M (M.H x) 1
  comm_E i := lid_comp M (M.E i) (M.K (α i))
  comm_F i := lid_comp M (M.F i) 1

/-- The right unit morphism `M ⊗ 1 ⟶ M` for the trivial representation `1`: the canonical map
`v ⊗ r ↦ r • v`. -/
def trivialRepRightUnitor (M : HadicWeightRep Λ B α) : tensorObj M (trivialRep Λ B α) ⟶ M where
  hom := (TensorProduct.rid ℂ⟦X⟧ M.M).toLinearMap
  comm_H x := rid_comp M (M.H x) 1
  comm_E i := rid_comp M (M.E i) 1
  comm_F i := rid_comp M (M.F i) (M.K (-α i))

/-- The left unit morphism sends `r ⊗ v` to `r • v`. -/
theorem trivialRepLeftUnitor_tmul (M : HadicWeightRep Λ B α) (r : ℂ⟦X⟧) (v : M.M) :
    (trivialRepLeftUnitor M).hom (r ⊗ₜ[ℂ⟦X⟧] v) = r • v :=
  TensorProduct.lid_tmul v r

/-- The right unit morphism sends `v ⊗ r` to `r • v`. -/
theorem trivialRepRightUnitor_tmul (M : HadicWeightRep Λ B α) (v : M.M) (r : ℂ⟦X⟧) :
    (trivialRepRightUnitor M).hom (v ⊗ₜ[ℂ⟦X⟧] r) = r • v :=
  TensorProduct.rid_tmul v r

/-- The trivial representation is a left unit of the tensor product: `1 ⊗ M ⟶ M` is an
isomorphism of weight representations. -/
theorem isIso_trivialRepLeftUnitor (M : HadicWeightRep Λ B α) :
    IsIso (trivialRepLeftUnitor M) :=
  isIso_of_bijective _ (TensorProduct.lid ℂ⟦X⟧ M.M).bijective

/-- The trivial representation is a right unit of the tensor product: `M ⊗ 1 ⟶ M` is an
isomorphism of weight representations. -/
theorem isIso_trivialRepRightUnitor (M : HadicWeightRep Λ B α) :
    IsIso (trivialRepRightUnitor M) :=
  isIso_of_bijective _ (TensorProduct.rid ℂ⟦X⟧ M.M).bijective

/-- On `1 ⊗ M` the operator `K_μ` acts through the second factor alone. -/
theorem tensorObj_trivialRep_left_K_tmul (M : HadicWeightRep Λ B α) (μ : Module.Dual ℂ 𝔥)
    (r : ℂ⟦X⟧) (v : M.M) :
    (tensorObj (trivialRep Λ B α) M).K μ (r ⊗ₜ[ℂ⟦X⟧] v) = r ⊗ₜ[ℂ⟦X⟧] M.K μ v :=
  rfl

/-- On `1 ⊗ M` the operator `E_i` acts through the second factor alone. -/
theorem tensorObj_trivialRep_left_E_tmul (M : HadicWeightRep Λ B α) (i : ι) (r : ℂ⟦X⟧)
    (v : M.M) :
    (tensorObj (trivialRep Λ B α) M).E i (r ⊗ₜ[ℂ⟦X⟧] v) = r ⊗ₜ[ℂ⟦X⟧] M.E i v := by
  refine (tensorObj_E_tmul (trivialRep Λ B α) M i r v).trans ?_
  change (0 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] M.K (α i) v + r ⊗ₜ[ℂ⟦X⟧] M.E i v = _
  rw [TensorProduct.zero_tmul, zero_add]

/-- On `M ⊗ 1` the operator `F_i` acts through the first factor alone. -/
theorem tensorObj_trivialRep_right_F_tmul (M : HadicWeightRep Λ B α) (i : ι) (v : M.M)
    (r : ℂ⟦X⟧) :
    (tensorObj M (trivialRep Λ B α)).F i (v ⊗ₜ[ℂ⟦X⟧] r) = M.F i v ⊗ₜ[ℂ⟦X⟧] r := by
  refine (tensorObj_F_tmul M (trivialRep Λ B α) i v r).trans ?_
  change M.F i v ⊗ₜ[ℂ⟦X⟧] r + M.K (-α i) v ⊗ₜ[ℂ⟦X⟧] (0 : ℂ⟦X⟧) = _
  rw [TensorProduct.tmul_zero, add_zero]

end Unit

/-! ### Highest weight vectors of a tensor product -/

section HighestWeight

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The top of the Clebsch–Gordan rule, for every datum and all objects: the tensor of two
vectors killed by `E_i` is killed by `E_i`; for weights `l` and `l'` it has weight `l + l'`. -/
theorem tensorObj_E_tmul_eq_zero (M N : HadicWeightRep Λ B α) (i : ι) {v : M.M} {w : N.M}
    (hv : M.E i v = 0) (hw : N.E i w = 0) :
    (tensorObj M N).E i (v ⊗ₜ[ℂ⟦X⟧] w) = (0 : M.M ⊗[ℂ⟦X⟧] N.M) :=
  (tensorObj_E_tmul M N i v w).trans
    (by rw [hv, hw, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero])

/-- In a tensor product over `ℂ⟦X⟧`: if `s • x = c • v` and `s • y = a • w`, then `s` kills
`a • (x ⊗ q • w) - (q * c) • (v ⊗ y)`. -/
theorem smul_tmul_sub_eq_zero {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W]
    [Module ℂ⟦X⟧ W] (s a c q : ℂ⟦X⟧) (x v : V) (y w : W) (h1 : s • x = c • v)
    (h2 : s • y = a • w) :
    s • (a • (x ⊗ₜ[ℂ⟦X⟧] (q • w)) - (q * c) • (v ⊗ₜ[ℂ⟦X⟧] y)) = 0 := by
  have t1 : s • a • (x ⊗ₜ[ℂ⟦X⟧] (q • w)) = (a * q * c) • (v ⊗ₜ[ℂ⟦X⟧] w) := by
    rw [smul_comm s a, TensorProduct.smul_tmul', h1, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', smul_smul, smul_smul]
  have t2 : s • (q * c) • (v ⊗ₜ[ℂ⟦X⟧] y) = (q * c * a) • (v ⊗ₜ[ℂ⟦X⟧] w) := by
    rw [smul_comm s (q * c), ← TensorProduct.tmul_smul, h2, TensorProduct.tmul_smul, smul_smul]
  rw [smul_sub, t1, t2, sub_eq_zero]
  congr 1
  ring

/-- The next term of the Clebsch–Gordan rule, for every datum and all objects: if `v` of weight
`l` and `w` of weight `l'` are killed by `E_i`, then so is the vector

`(q ^ (l', α_i) - q ^ (-(l', α_i))) • (F_i v ⊗ w) -
  (q ^ (l', α_i) * (q ^ (l, α_i) - q ^ (-(l, α_i)))) • (v ⊗ F_i w)`

of weight `l + l' - α_i`.  For the quantum group of `sl₂` and highest weights `m` and `n` it is
`(q - q⁻¹) • ([n] • (F v ⊗ w) - (q ^ n * [m]) • (v ⊗ F w))`, the highest weight vector of the
summand `V_(m+n-2)` of `V_m ⊗ V_n`; the power `q ^ n` comes from `K_i` in
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem tensorObj_E_sub_eq_zero (M N : HadicWeightRep Λ B α) (i : ι) (hB : B (α i) (α i) ≠ 0)
    {l l' : Module.Dual ℂ 𝔥} {v : M.M} {w : N.M} (hv : v ∈ weightSpace M.H l)
    (hw : w ∈ weightSpace N.H l') (hEv : M.E i v = 0) (hEw : N.E i w = 0) :
    (tensorObj M N).E i
        (((hadicPow (pairing B l' (α i)) : ℂ⟦X⟧) - (hadicPow (-pairing B l' (α i)) : ℂ⟦X⟧)) •
            (M.F i v ⊗ₜ[ℂ⟦X⟧] w) -
          ((hadicPow (pairing B l' (α i)) : ℂ⟦X⟧) *
            ((hadicPow (pairing B l (α i)) : ℂ⟦X⟧) - (hadicPow (-pairing B l (α i)) : ℂ⟦X⟧))) •
            (v ⊗ₜ[ℂ⟦X⟧] N.F i w)) = (0 : M.M ⊗[ℂ⟦X⟧] N.M) := by
  have hs : (hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧) ≠
      0 := by
    intro h
    have h1 := hadicPow_coe_injective (sub_eq_zero.mp h)
    exact hB (by linear_combination h1)
  have h1 : tensorE M N i (M.F i v ⊗ₜ[ℂ⟦X⟧] w) =
      M.E i (M.F i v) ⊗ₜ[ℂ⟦X⟧] ((hadicPow (pairing B l' (α i)) : ℂ⟦X⟧) • w) :=
    (tensorObj_E_tmul M N i (M.F i v) w).trans
      (by rw [hEw, TensorProduct.tmul_zero, add_zero, N.K_apply (α i) l' w hw])
  have h2 : tensorE M N i (v ⊗ₜ[ℂ⟦X⟧] N.F i w) = v ⊗ₜ[ℂ⟦X⟧] N.E i (N.F i w) :=
    (tensorObj_E_tmul M N i v (N.F i w)).trans
      (by rw [hEv, TensorProduct.zero_tmul, zero_add])
  change tensorE M N i _ = 0
  refine (smul_eq_zero.mp ?_).resolve_left hs
  rw [map_sub, map_smul, map_smul, h1, h2]
  exact smul_tmul_sub_eq_zero _ _ _ _ _ _ _ _ (E_F_apply_of_E_apply_eq_zero M i hv hEv)
    (E_F_apply_of_E_apply_eq_zero N i hw hEw)

end HighestWeight

/-! ### The tensor square of the fundamental representation of the quantum group of `sl₂` -/

/-- The coefficient of the basis tensor `e_i ⊗ e_j` of the tensor square of `ℂ⟦X⟧²`: the linear
map with `v ⊗ w ↦ v i * w j`. -/
def fundSqCoeff (i j : Fin 2) : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧] ℂ⟦X⟧ :=
  TensorProduct.lift ((LinearMap.mul ℂ⟦X⟧ ℂ⟦X⟧).compl₁₂ (LinearMap.proj i) (LinearMap.proj j))

theorem fundSqCoeff_tmul (i j : Fin 2) (v w : Fin 2 → ℂ⟦X⟧) :
    fundSqCoeff i j (v ⊗ₜ[ℂ⟦X⟧] w) = v i * w j := by
  simp [fundSqCoeff]

theorem coeff_one_hadicPow (c : ℂ) : PowerSeries.coeff 1 (hadicPow c : ℂ⟦X⟧) = c := by
  change PowerSeries.coeff 1 (rescale c (exp ℂ)) = c
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp

private theorem constantCoeff_hadicPow_eq_one (c : ℂ) :
    PowerSeries.constantCoeff (hadicPow c : ℂ⟦X⟧) = 1 := by
  change PowerSeries.constantCoeff (rescale c (exp ℂ)) = 1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  simp

theorem fundVec_up_smul (a : ℂ⟦X⟧) : (![a, 0] : Fin 2 → ℂ⟦X⟧) = a • ![1, 0] := by
  simp

theorem fundVec_down_smul (a : ℂ⟦X⟧) : (![0, a] : Fin 2 → ℂ⟦X⟧) = a • ![0, 1] := by
  simp

theorem fundVec_zero : (![0, 0] : Fin 2 → ℂ⟦X⟧) = 0 := by
  simp

theorem sl2Fund_K_neg_root_apply (v : Fin 2 → ℂ⟦X⟧) :
    sl2Fund.K (-sl2Root ()) v = ![(hadicPow (-1) : ℂ⟦X⟧) * v 0, (hadicPow 1 : ℂ⟦X⟧) * v 1] := by
  have h1 : (-sl2Root ()) 1 / 2 = -1 := by
    rw [LinearMap.neg_apply, sl2Root_apply]
    norm_num
  change fundK (-sl2Root ()) v = _
  rw [fundK_apply, h1, neg_neg]

/-- The action of `E` on a pure tensor of the tensor square `V ⊗ V` of the fundamental
representation: `E (v ⊗ w) = E v ⊗ K w + v ⊗ E w` with `K = diag (q, q⁻¹)`. -/
theorem tensorObj_sl2Fund_E_tmul (v w : Fin 2 → ℂ⟦X⟧) :
    (tensorObj sl2Fund sl2Fund).E () (v ⊗ₜ[ℂ⟦X⟧] w) =
      ((![v 1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧]
          (![(hadicPow 1 : ℂ⟦X⟧) * w 0, (hadicPow (-1) : ℂ⟦X⟧) * w 1] : Fin 2 → ℂ⟦X⟧) +
        v ⊗ₜ[ℂ⟦X⟧] (![w 1, 0] : Fin 2 → ℂ⟦X⟧) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  refine (tensorObj_E_tmul sl2Fund sl2Fund () v w).trans ?_
  rw [sl2Fund_E_apply, sl2Fund_K_root_apply, sl2Fund_E_apply]
  rfl

/-- The action of `F` on a pure tensor of `V ⊗ V`: `F (v ⊗ w) = F v ⊗ w + K⁻¹ v ⊗ F w` with
`K⁻¹ = diag (q⁻¹, q)`. -/
theorem tensorObj_sl2Fund_F_tmul (v w : Fin 2 → ℂ⟦X⟧) :
    (tensorObj sl2Fund sl2Fund).F () (v ⊗ₜ[ℂ⟦X⟧] w) =
      ((![0, v 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] w +
        (![(hadicPow (-1) : ℂ⟦X⟧) * v 0, (hadicPow 1 : ℂ⟦X⟧) * v 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧]
          (![0, w 0] : Fin 2 → ℂ⟦X⟧) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  refine (tensorObj_F_tmul sl2Fund sl2Fund () v w).trans ?_
  rw [sl2Fund_F_apply, sl2Fund_K_neg_root_apply, sl2Fund_F_apply]
  rfl

/-- In `V ⊗ V`: `E (v₋ ⊗ v₊) = q • (v₊ ⊗ v₊)`; the factor `q` comes from `K` in
`Δ E = E ⊗ K + 1 ⊗ E`. -/
theorem tensorObj_sl2Fund_E_down_up :
    (tensorObj sl2Fund sl2Fund).E ()
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) =
      ((hadicPow 1 : ℂ⟦X⟧) •
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_E_tmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero]
  rw [fundVec_up_smul (hadicPow 1 : ℂ⟦X⟧), fundVec_zero, TensorProduct.tmul_zero, add_zero,
    TensorProduct.tmul_smul]

/-- In `V ⊗ V`: `E (v₊ ⊗ v₋) = v₊ ⊗ v₊`, with no power of `q`. -/
theorem tensorObj_sl2Fund_E_up_down :
    (tensorObj sl2Fund sl2Fund).E ()
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_E_tmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero]
  rw [fundVec_zero, TensorProduct.zero_tmul, zero_add]

/-- In `V ⊗ V`: `F (v₊ ⊗ v₋) = v₋ ⊗ v₋`. -/
theorem tensorObj_sl2Fund_F_up_down :
    (tensorObj sl2Fund sl2Fund).F ()
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_F_tmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero]
  rw [fundVec_zero, TensorProduct.tmul_zero, add_zero]

/-- In `V ⊗ V`: `F (v₋ ⊗ v₊) = q • (v₋ ⊗ v₋)`; the factor `q` comes from `K⁻¹` in
`Δ F = F ⊗ 1 + K⁻¹ ⊗ F`. -/
theorem tensorObj_sl2Fund_F_down_up :
    (tensorObj sl2Fund sl2Fund).F ()
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) =
      ((hadicPow 1 : ℂ⟦X⟧) •
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_F_tmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero]
  rw [fundVec_zero, TensorProduct.zero_tmul, zero_add, fundVec_down_smul (hadicPow 1 : ℂ⟦X⟧),
    TensorProduct.smul_tmul']

/-- The highest weight vector `v₊ ⊗ v₊` of `V ⊗ V` is killed by `E`. -/
theorem tensorObj_sl2Fund_E_up_up :
    (tensorObj sl2Fund sl2Fund).E ()
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) =
      (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_E_tmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero]
  rw [fundVec_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

/-- In `V ⊗ V`: `F (v₊ ⊗ v₊) = v₋ ⊗ v₊ + q⁻¹ • (v₊ ⊗ v₋)`. -/
theorem tensorObj_sl2Fund_F_up_up :
    (tensorObj sl2Fund sl2Fund).F ()
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) =
      ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
        (hadicPow (-1) : ℂ⟦X⟧) •
          ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_F_tmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero]
  rw [fundVec_up_smul (hadicPow (-1) : ℂ⟦X⟧), TensorProduct.smul_tmul']

/-- The string of the highest weight vector of `V ⊗ V` ends with the quantum integer
`[2] = q + q⁻¹`: `F (F (v₊ ⊗ v₊)) = (q + q⁻¹) • (v₋ ⊗ v₋)`. -/
theorem tensorObj_sl2Fund_F_F_up_up :
    (tensorObj sl2Fund sl2Fund).F () ((tensorObj sl2Fund sl2Fund).F ()
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) =
      (((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_F_up_up]
  refine (map_add ((tensorObj sl2Fund sl2Fund).F ()) _ _).trans ?_
  refine (congrArg₂ (· + ·) tensorObj_sl2Fund_F_down_up
    ((map_smul ((tensorObj sl2Fund sl2Fund).F ()) _ _).trans
      (congrArg _ tensorObj_sl2Fund_F_up_down))).trans ?_
  exact (add_smul _ _ _).symm

/-- In the tensor square of `ℂ⟦X⟧²`: `z - q⁻¹ • q • z = 0`. -/
theorem fundSq_sub_inv_smul_smul_self (z : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) :
    z - (hadicPow (-1) : ℂ⟦X⟧) • (hadicPow 1 : ℂ⟦X⟧) • z = 0 := by
  rw [smul_smul, ← Units.val_mul, ← hadicPow_add, neg_add_cancel, hadicPow_zero, Units.val_one,
    one_smul, sub_self]

/-- The invariant vector `v₊ ⊗ v₋ - q⁻¹ • (v₋ ⊗ v₊)` of `V ⊗ V` is killed by `E`. -/
theorem tensorObj_sl2Fund_E_invariant :
    (tensorObj sl2Fund sl2Fund).E ()
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧) -
          (hadicPow (-1) : ℂ⟦X⟧) •
            ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) =
      (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  refine (map_sub ((tensorObj sl2Fund sl2Fund).E ()) _ _).trans ?_
  refine (congrArg₂ (· - ·) tensorObj_sl2Fund_E_up_down
    ((map_smul ((tensorObj sl2Fund sl2Fund).E ()) _ _).trans
      (congrArg _ tensorObj_sl2Fund_E_down_up))).trans ?_
  exact fundSq_sub_inv_smul_smul_self _

/-- The invariant vector `v₊ ⊗ v₋ - q⁻¹ • (v₋ ⊗ v₊)` of `V ⊗ V` is killed by `F`. -/
theorem tensorObj_sl2Fund_F_invariant :
    (tensorObj sl2Fund sl2Fund).F ()
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧) -
          (hadicPow (-1) : ℂ⟦X⟧) •
            ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) =
      (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  refine (map_sub ((tensorObj sl2Fund sl2Fund).F ()) _ _).trans ?_
  refine (congrArg₂ (· - ·) tensorObj_sl2Fund_F_up_down
    ((map_smul ((tensorObj sl2Fund sl2Fund).F ()) _ _).trans
      (congrArg _ tensorObj_sl2Fund_F_down_up))).trans ?_
  exact fundSq_sub_inv_smul_smul_self _

/-- The vector `v₊ ⊗ v₋ - q • (v₋ ⊗ v₊)` of `V ⊗ V`, with `q` in the place of `q⁻¹`, is not
killed by `E`: its image is `(1 - q ^ 2) • (v₊ ⊗ v₊)`. -/
theorem tensorObj_sl2Fund_E_ne_zero :
    (tensorObj sl2Fund sl2Fund).E ()
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧) -
          (hadicPow 1 : ℂ⟦X⟧) •
            ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) ≠
      (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  intro h
  have h2 := ((map_sub ((tensorObj sl2Fund sl2Fund).E ()) _ _).trans
    (congrArg₂ (· - ·) tensorObj_sl2Fund_E_up_down
      ((map_smul ((tensorObj sl2Fund sl2Fund).E ()) _ _).trans
        (congrArg _ tensorObj_sl2Fund_E_down_up)))).symm.trans h
  have h3 : fundSqCoeff 0 0 ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) -
      (hadicPow 1 : ℂ⟦X⟧) • (hadicPow 1 : ℂ⟦X⟧) •
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) = fundSqCoeff 0 0 0 :=
    congrArg (fundSqCoeff 0 0) h2
  rw [map_sub, map_smul, map_smul, fundSqCoeff_tmul, map_zero, smul_smul, ← Units.val_mul,
    ← hadicPow_add] at h3
  have h4 := congrArg (PowerSeries.coeff 1) h3
  simp [coeff_one_hadicPow, PowerSeries.coeff_one] at h4

/-- The coproduct is not cocommutative: on `V ⊗ V` the flip `v ⊗ w ↦ w ⊗ v` does not commute
with `E`. -/
theorem tensorObj_sl2Fund_comm_comp_E_ne :
    (TensorProduct.comm ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)).toLinearMap ∘ₗ
        (tensorObj sl2Fund sl2Fund).E () ≠
      (tensorObj sl2Fund sl2Fund).E () ∘ₗ
        (TensorProduct.comm ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)).toLinearMap := by
  intro h
  have h1 := LinearMap.congr_fun h
    ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))
  have h2 : (TensorProduct.comm ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧))
      ((hadicPow 1 : ℂ⟦X⟧) •
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) =
      (![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) :=
    ((congrArg (TensorProduct.comm ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧))
      tensorObj_sl2Fund_E_down_up).symm.trans h1).trans tensorObj_sl2Fund_E_up_down
  have h3 := congrArg (fundSqCoeff 0 0) h2
  rw [map_smul, TensorProduct.comm_tmul, map_smul, fundSqCoeff_tmul] at h3
  have h4 := congrArg (PowerSeries.coeff 1) h3
  simp [coeff_one_hadicPow, PowerSeries.coeff_one] at h4

/-- The tensor square of the fundamental representation has rank `4`. -/
theorem finrank_tensorObj_sl2Fund : Module.finrank ℂ⟦X⟧ (tensorObj sl2Fund sl2Fund).M = 4 := by
  change Module.finrank ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) = 4
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun]

theorem fundSq_tmul_ne_zero (i j : Fin 2) (v w : Fin 2 → ℂ⟦X⟧) (h : v i * w j ≠ 0) :
    v ⊗ₜ[ℂ⟦X⟧] w ≠ 0 := by
  intro h0
  have h1 := congrArg (fundSqCoeff i j) h0
  rw [fundSqCoeff_tmul, map_zero] at h1
  exact h h1

/-- The weights of `V ⊗ V` are the linear forms on the line with value `2`, `0` or `-2` at `1`,
the sums of two of the weights `1`, `-1` of `V`. -/
theorem weightSpace_tensorObj_sl2Fund_ne_bot_iff (l : Module.Dual ℂ ℂ) :
    weightSpace (tensorObj sl2Fund sl2Fund).H l ≠ ⊥ ↔ l 1 = 2 ∨ l 1 = 0 ∨ l 1 = -2 := by
  have hup : (![1, 0] : Fin 2 → ℂ⟦X⟧) ∈ weightSpace sl2Fund.H LinearMap.id :=
    mem_weightSpace_fundH.mpr ⟨Or.inr rfl, Or.inl rfl⟩
  have hdown : (![0, 1] : Fin 2 → ℂ⟦X⟧) ∈ weightSpace sl2Fund.H (-LinearMap.id) :=
    mem_weightSpace_fundH.mpr ⟨Or.inl rfl, Or.inr (by simp)⟩
  constructor
  · intro h
    change weightSpace (tensorH sl2Fund sl2Fund) l ≠ ⊥ at h
    rw [weightSpace_tensorH, tensorWeightSpan, Ne, Submodule.span_eq_bot] at h
    push Not at h
    obtain ⟨z, ⟨l₁, l₂, v, w, hv, hw, rfl, rfl⟩, hz⟩ := h
    have hv0 : v ≠ 0 := by rintro rfl; exact hz (TensorProduct.zero_tmul _ _)
    have hw0 : w ≠ 0 := by rintro rfl; exact hz (TensorProduct.tmul_zero _ _)
    have h1 := (weightSpace_sl2Fund_ne_bot_iff l₁).mp
      fun h => hv0 ((Submodule.mem_bot _).mp (h ▸ hv))
    have h2 := (weightSpace_sl2Fund_ne_bot_iff l₂).mp
      fun h => hw0 ((Submodule.mem_bot _).mp (h ▸ hw))
    rw [LinearMap.add_apply]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · rintro (h | h | h)
    · have hl : l = LinearMap.id + LinearMap.id := LinearMap.ext_ring (by rw [h]; norm_num)
      rw [hl]
      exact (Submodule.ne_bot_iff _).mpr ⟨_, tensorObj_tmul_mem_weightSpace sl2Fund sl2Fund _ _
        _ _ hup hup, fundSq_tmul_ne_zero 0 0 _ _ (by simp)⟩
    · have hl : l = LinearMap.id + -LinearMap.id := LinearMap.ext_ring (by rw [h]; simp)
      rw [hl]
      exact (Submodule.ne_bot_iff _).mpr ⟨_, tensorObj_tmul_mem_weightSpace sl2Fund sl2Fund _ _
        _ _ hup hdown, fundSq_tmul_ne_zero 0 1 _ _ (by simp)⟩
    · have hl : l = -LinearMap.id + -LinearMap.id := LinearMap.ext_ring (by rw [h]; norm_num)
      rw [hl]
      exact (Submodule.ne_bot_iff _).mpr ⟨_, tensorObj_tmul_mem_weightSpace sl2Fund sl2Fund _ _
        _ _ hdown hdown, fundSq_tmul_ne_zero 1 1 _ _ (by simp)⟩

/-- The classical limit: modulo `ħ = X` the coproduct is cocommutative.  In `V ⊗ V` the flip
`v ⊗ w ↦ w ⊗ v` commutes with `E` on every pure tensor up to a multiple of `ħ`. -/
theorem tensorObj_sl2Fund_E_comm_add_smul (v w : Fin 2 → ℂ⟦X⟧) :
    ∃ z : (tensorObj sl2Fund sl2Fund).M,
      (tensorObj sl2Fund sl2Fund).E () (w ⊗ₜ[ℂ⟦X⟧] v) + (X : ℂ⟦X⟧) • z =
        TensorProduct.comm ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)
          ((tensorObj sl2Fund sl2Fund).E () (v ⊗ₜ[ℂ⟦X⟧] w)) := by
  obtain ⟨a, ha⟩ : (X : ℂ⟦X⟧) ∣ (hadicPow 1 : ℂ⟦X⟧) - 1 :=
    PowerSeries.X_dvd_iff.mpr (by rw [map_sub, constantCoeff_hadicPow_eq_one, map_one, sub_self])
  obtain ⟨b, hb⟩ : (X : ℂ⟦X⟧) ∣ (hadicPow (-1) : ℂ⟦X⟧) - 1 :=
    PowerSeries.X_dvd_iff.mpr (by rw [map_sub, constantCoeff_hadicPow_eq_one, map_one, sub_self])
  have hK : ∀ u : Fin 2 → ℂ⟦X⟧,
      (![(hadicPow 1 : ℂ⟦X⟧) * u 0, (hadicPow (-1) : ℂ⟦X⟧) * u 1] : Fin 2 → ℂ⟦X⟧) =
        u + (X : ℂ⟦X⟧) • (![a * u 0, b * u 1] : Fin 2 → ℂ⟦X⟧) := by
    intro u
    funext j
    fin_cases j
    · simp
      linear_combination u 0 * ha
    · simp
      linear_combination u 1 * hb
  have h1 := tensorObj_sl2Fund_E_tmul w v
  have h2 : TensorProduct.comm ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)
      ((tensorObj sl2Fund sl2Fund).E () (v ⊗ₜ[ℂ⟦X⟧] w)) =
      (![(hadicPow 1 : ℂ⟦X⟧) * w 0, (hadicPow (-1) : ℂ⟦X⟧) * w 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧]
          (![v 1, 0] : Fin 2 → ℂ⟦X⟧) +
        (![w 1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] v := by
    rw [tensorObj_sl2Fund_E_tmul, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul]
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧),
      z₀ = (![a * w 0, b * w 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![v 1, 0] : Fin 2 → ℂ⟦X⟧) -
        (![w 1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![a * v 0, b * v 1] : Fin 2 → ℂ⟦X⟧) :=
    ⟨_, rfl⟩
  have h3 : (![w 1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧]
          (![(hadicPow 1 : ℂ⟦X⟧) * v 0, (hadicPow (-1) : ℂ⟦X⟧) * v 1] : Fin 2 → ℂ⟦X⟧) +
        w ⊗ₜ[ℂ⟦X⟧] (![v 1, 0] : Fin 2 → ℂ⟦X⟧) + (X : ℂ⟦X⟧) • z₀ =
      (![(hadicPow 1 : ℂ⟦X⟧) * w 0, (hadicPow (-1) : ℂ⟦X⟧) * w 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧]
          (![v 1, 0] : Fin 2 → ℂ⟦X⟧) +
        (![w 1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] v := by
    rw [hz₀, hK w, hK v, TensorProduct.add_tmul, TensorProduct.tmul_add,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]
    abel
  exact ⟨z₀, ((congrArg (fun t : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) =>
    t + (X : ℂ⟦X⟧) • z₀) h1).trans h3).trans h2.symm⟩

/-! ### The Clebsch–Gordan decomposition of the tensor square -/

/-- In `V ⊗ V`: `E (v₋ ⊗ v₋) = v₋ ⊗ v₊ + q⁻¹ • (v₊ ⊗ v₋)`. -/
theorem tensorObj_sl2Fund_E_down_down :
    (tensorObj sl2Fund sl2Fund).E ()
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
        (hadicPow (-1) : ℂ⟦X⟧) •
          ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_E_tmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero]
  rw [fundVec_down_smul (hadicPow (-1) : ℂ⟦X⟧), TensorProduct.tmul_smul, add_comm]

/-- In `V ⊗ V`: `F (v₋ ⊗ v₋) = 0`. -/
theorem tensorObj_sl2Fund_F_down_down :
    (tensorObj sl2Fund sl2Fund).F ()
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_F_tmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero]
  rw [fundVec_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

/-- In `V ⊗ V`: `E (v₋ ⊗ v₊ + q⁻¹ • (v₊ ⊗ v₋)) = (q + q⁻¹) • (v₊ ⊗ v₊)`. -/
theorem tensorObj_sl2Fund_E_middle :
    (tensorObj sl2Fund sl2Fund).E ()
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
          (hadicPow (-1) : ℂ⟦X⟧) •
            ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧))) =
      (((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  refine (map_add ((tensorObj sl2Fund sl2Fund).E ()) _ _).trans ?_
  refine (congrArg₂ (· + ·) tensorObj_sl2Fund_E_down_up
    ((map_smul ((tensorObj sl2Fund sl2Fund).E ()) _ _).trans
      (congrArg _ tensorObj_sl2Fund_E_up_down))).trans ?_
  exact (add_smul _ _ _).symm

/-- In `V ⊗ V`: `F (v₋ ⊗ v₊ + q⁻¹ • (v₊ ⊗ v₋)) = (q + q⁻¹) • (v₋ ⊗ v₋)`. -/
theorem tensorObj_sl2Fund_F_middle :
    (tensorObj sl2Fund sl2Fund).F ()
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
          (hadicPow (-1) : ℂ⟦X⟧) •
            ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧))) =
      (((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  refine (map_add ((tensorObj sl2Fund sl2Fund).F ()) _ _).trans ?_
  refine (congrArg₂ (· + ·) tensorObj_sl2Fund_F_down_up
    ((map_smul ((tensorObj sl2Fund sl2Fund).F ()) _ _).trans
      (congrArg _ tensorObj_sl2Fund_F_up_down))).trans ?_
  exact (add_smul _ _ _).symm

/-- The triplet in the tensor square `V ⊗ V` of the fundamental representation: the span of
`v₊ ⊗ v₊`, `v₋ ⊗ v₊ + q⁻¹ • (v₊ ⊗ v₋)` and `v₋ ⊗ v₋`. -/
def fundSqTriplet : Submodule ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) :=
  Submodule.span ℂ⟦X⟧
    {(![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧),
      (![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
        (hadicPow (-1) : ℂ⟦X⟧) •
          ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)),
      (![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)}

/-- The singlet in `V ⊗ V`: the span of the vector `v₊ ⊗ v₋ - q⁻¹ • (v₋ ⊗ v₊)`. -/
def fundSqSinglet : Submodule ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) :=
  Submodule.span ℂ⟦X⟧
    {(![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧) -
        (hadicPow (-1) : ℂ⟦X⟧) •
          ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))}

theorem fundSq_map_mem
    (f : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧]
      (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))
    (s : Set ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)))
    (T : Submodule ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)))
    (h : ∀ g ∈ s, f g ∈ T) (z : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))
    (hz : z ∈ Submodule.span ℂ⟦X⟧ s) : f z ∈ T :=
  (Submodule.span_le.mpr (fun g hg => (h g hg : g ∈ T.comap f)) : _ ≤ T.comap f) hz

theorem fundSq_map_add_smul
    (f : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧]
      (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))
    (a : ℂ⟦X⟧) (y x y' x' : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) (hy : f y = y')
    (hx : f x = x') : f (y + a • x) = y' + a • x' := by
  rw [map_add, map_smul, hy, hx]

theorem fundSq_map_sub_smul
    (f : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧]
      (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))
    (a : ℂ⟦X⟧) (x y x' y' : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) (hx : f x = x')
    (hy : f y = y') : f (x - a • y) = x' - a • y' := by
  rw [map_sub, map_smul, hx, hy]

theorem fundSq_mem_of_eq {T : Submodule ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))}
    {z z' : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)} (h : z = z') (hz : z' ∈ T) : z ∈ T :=
  h ▸ hz

/-- The triplet is stable under `E`. -/
theorem tensorObj_sl2Fund_E_mem_fundSqTriplet (z : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))
    (hz : z ∈ fundSqTriplet) : (tensorObj sl2Fund sl2Fund).E () z ∈ fundSqTriplet := by
  refine fundSq_map_mem ((tensorObj sl2Fund sl2Fund).E ()) _ fundSqTriplet ?_ z hz
  rintro g (rfl | rfl | rfl)
  · exact fundSq_mem_of_eq tensorObj_sl2Fund_E_up_up (zero_mem _)
  · exact fundSq_mem_of_eq tensorObj_sl2Fund_E_middle
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  · exact fundSq_mem_of_eq tensorObj_sl2Fund_E_down_down
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

/-- The triplet is stable under `F`. -/
theorem tensorObj_sl2Fund_F_mem_fundSqTriplet (z : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))
    (hz : z ∈ fundSqTriplet) : (tensorObj sl2Fund sl2Fund).F () z ∈ fundSqTriplet := by
  refine fundSq_map_mem ((tensorObj sl2Fund sl2Fund).F ()) _ fundSqTriplet ?_ z hz
  rintro g (rfl | rfl | rfl)
  · exact fundSq_mem_of_eq tensorObj_sl2Fund_F_up_up
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · exact fundSq_mem_of_eq tensorObj_sl2Fund_F_middle
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
  · exact fundSq_mem_of_eq tensorObj_sl2Fund_F_down_down (zero_mem _)

/-- The singlet is killed by `E` and by `F`. -/
theorem tensorObj_sl2Fund_E_F_fundSqSinglet (z : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))
    (hz : z ∈ fundSqSinglet) :
    (tensorObj sl2Fund sl2Fund).E () z = (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) ∧
      (tensorObj sl2Fund sl2Fund).F () z = (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  constructor
  · refine (Submodule.mem_bot ℂ⟦X⟧).mp
      (fundSq_map_mem ((tensorObj sl2Fund sl2Fund).E ()) _ ⊥ ?_ z hz)
    rintro g rfl
    exact (Submodule.mem_bot ℂ⟦X⟧).mpr tensorObj_sl2Fund_E_invariant
  · refine (Submodule.mem_bot ℂ⟦X⟧).mp
      (fundSq_map_mem ((tensorObj sl2Fund sl2Fund).F ()) _ ⊥ ?_ z hz)
    rintro g rfl
    exact (Submodule.mem_bot ℂ⟦X⟧).mpr tensorObj_sl2Fund_F_invariant

/-- The action of `H x` on a pure tensor of `V ⊗ V`: `H x (v ⊗ w) = H x v ⊗ w + v ⊗ H x w` with
`H x = diag (x, -x)`. -/
theorem tensorObj_sl2Fund_H_tmul (x : ℂ) (v w : Fin 2 → ℂ⟦X⟧) :
    (tensorObj sl2Fund sl2Fund).H x (v ⊗ₜ[ℂ⟦X⟧] w) =
      ((![C x * v 0, -(C x * v 1)] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] w +
        v ⊗ₜ[ℂ⟦X⟧] (![C x * w 0, -(C x * w 1)] : Fin 2 → ℂ⟦X⟧) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  refine (tensorObj_H_tmul sl2Fund sl2Fund x v w).trans ?_
  rw [sl2Fund_H_apply, sl2Fund_H_apply]
  rfl

/-- In `V ⊗ V` the tensor `v₊ ⊗ v₊` has weight `2`: `H x (v₊ ⊗ v₊) = (x + x) • (v₊ ⊗ v₊)`. -/
theorem tensorObj_sl2Fund_H_up_up (x : ℂ) :
    (tensorObj sl2Fund sl2Fund).H x
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) =
      ((C x + C x : ℂ⟦X⟧) •
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_H_tmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, neg_zero]
  rw [fundVec_up_smul (C x), ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]

/-- In `V ⊗ V` the tensor `v₋ ⊗ v₋` has weight `-2`. -/
theorem tensorObj_sl2Fund_H_down_down (x : ℂ) :
    (tensorObj sl2Fund sl2Fund).H x
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      ((-C x + -C x : ℂ⟦X⟧) •
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) :
          (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_H_tmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero]
  rw [fundVec_down_smul (-C x), ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]

/-- In `V ⊗ V` the tensor `v₊ ⊗ v₋` has weight `0`. -/
theorem tensorObj_sl2Fund_H_up_down (x : ℂ) :
    (tensorObj sl2Fund sl2Fund).H x
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_H_tmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, neg_zero]
  rw [fundVec_up_smul (C x), fundVec_down_smul (-C x), ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, ← add_smul, add_neg_cancel, zero_smul]

/-- In `V ⊗ V` the tensor `v₋ ⊗ v₊` has weight `0`. -/
theorem tensorObj_sl2Fund_H_down_up (x : ℂ) :
    (tensorObj sl2Fund sl2Fund).H x
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) =
      (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  rw [tensorObj_sl2Fund_H_tmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, neg_zero]
  rw [fundVec_up_smul (C x), fundVec_down_smul (-C x), ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, ← add_smul, neg_add_cancel, zero_smul]

/-- The triplet is stable under the operators `H x`. -/
theorem tensorObj_sl2Fund_H_mem_fundSqTriplet (x : ℂ)
    (z : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) (hz : z ∈ fundSqTriplet) :
    (tensorObj sl2Fund sl2Fund).H x z ∈ fundSqTriplet := by
  refine fundSq_map_mem ((tensorObj sl2Fund sl2Fund).H x) _ fundSqTriplet ?_ z hz
  rintro g (rfl | rfl | rfl)
  · exact fundSq_mem_of_eq (tensorObj_sl2Fund_H_up_up x)
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  · refine fundSq_mem_of_eq (fundSq_map_add_smul ((tensorObj sl2Fund sl2Fund).H x) _ _ _ _ _
      (tensorObj_sl2Fund_H_down_up x) (tensorObj_sl2Fund_H_up_down x)) ?_
    rw [smul_zero, add_zero]
    exact zero_mem _
  · exact fundSq_mem_of_eq (tensorObj_sl2Fund_H_down_down x)
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))

/-- The singlet is killed by the operators `H x`: it has weight `0`. -/
theorem tensorObj_sl2Fund_H_fundSqSinglet (x : ℂ)
    (z : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) (hz : z ∈ fundSqSinglet) :
    (tensorObj sl2Fund sl2Fund).H x z = (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
  refine (Submodule.mem_bot ℂ⟦X⟧).mp
    (fundSq_map_mem ((tensorObj sl2Fund sl2Fund).H x) _ ⊥ ?_ z hz)
  rintro g rfl
  refine (Submodule.mem_bot ℂ⟦X⟧).mpr
    ((fundSq_map_sub_smul ((tensorObj sl2Fund sl2Fund).H x) _ _ _ _ _
      (tensorObj_sl2Fund_H_up_down x) (tensorObj_sl2Fund_H_down_up x)).trans ?_)
  rw [smul_zero, sub_zero]

theorem isUnit_one_add_inv_sq :
    IsUnit (1 + (hadicPow (-1) : ℂ⟦X⟧) * (hadicPow (-1) : ℂ⟦X⟧)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [constantCoeff_hadicPow_eq_one]

theorem fundSq_eq_smul_left (a c : ℂ⟦X⟧) (hc : c * (1 + a * a) = 1)
    (x y : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) :
    x = c • (a • (y + a • x) + (x - a • y)) := by
  have h : a • (y + a • x) + (x - a • y) = (1 + a * a) • x := by
    rw [smul_add, smul_smul, add_smul, one_smul]
    abel
  rw [h, smul_smul, hc, one_smul]

theorem fundSq_eq_smul_right (a c : ℂ⟦X⟧) (hc : c * (1 + a * a) = 1)
    (x y : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) :
    y = c • ((y + a • x) - a • (x - a • y)) := by
  have h : (y + a • x) - a • (x - a • y) = (1 + a * a) • y := by
    rw [smul_sub, smul_smul, add_smul, one_smul]
    abel
  rw [h, smul_smul, hc, one_smul]

theorem disjoint_fundSqTriplet_fundSqSinglet : Disjoint fundSqTriplet fundSqSinglet := by
  rw [Submodule.disjoint_def]
  intro z hT hS
  have hker : fundSqTriplet ≤ LinearMap.ker
      (fundSqCoeff 0 1 - (hadicPow (-1) : ℂ⟦X⟧) • fundSqCoeff 1 0) := by
    refine Submodule.span_le.mpr ?_
    rintro g (rfl | rfl | rfl) <;>
      simp [fundSqCoeff_tmul]
  have h0 := LinearMap.mem_ker.mp (hker hT)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hS
  simp [fundSqCoeff_tmul] at h0
  rcases h0 with rfl | h0
  · exact zero_smul _ _
  · exact absurd h0 isUnit_one_add_inv_sq.ne_zero

theorem codisjoint_fundSqTriplet_fundSqSinglet : Codisjoint fundSqTriplet fundSqSinglet := by
  rw [codisjoint_iff, eq_top_iff]
  intro z hz
  clear hz
  obtain ⟨c, hc⟩ := isUnit_one_add_inv_sq.exists_left_inv
  have h11 : (![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) ∈
      fundSqTriplet ⊔ fundSqSinglet :=
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert _ _))
  have h22 : (![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧) ∈
      fundSqTriplet ⊔ fundSqSinglet :=
    Submodule.mem_sup_left (Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  have hu : (![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
      (hadicPow (-1) : ℂ⟦X⟧) •
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) ∈
      fundSqTriplet ⊔ fundSqSinglet :=
    Submodule.mem_sup_left (Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hs : (![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧) -
      (hadicPow (-1) : ℂ⟦X⟧) •
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) ∈
      fundSqTriplet ⊔ fundSqSinglet :=
    Submodule.mem_sup_right (Submodule.subset_span rfl)
  have h12 : (![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧) ∈
      fundSqTriplet ⊔ fundSqSinglet :=
    fundSq_mem_of_eq (fundSq_eq_smul_left _ c hc _ _)
      (Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ hu) hs))
  have h21 : (![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) ∈
      fundSqTriplet ⊔ fundSqSinglet :=
    fundSq_mem_of_eq (fundSq_eq_smul_right _ c hc _ _)
      (Submodule.smul_mem _ _ (sub_mem hu (Submodule.smul_mem _ _ hs)))
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul v w =>
    have hv : v = v 0 • (![1, 0] : Fin 2 → ℂ⟦X⟧) + v 1 • (![0, 1] : Fin 2 → ℂ⟦X⟧) := by
      funext i
      fin_cases i <;> simp
    have hw : w = w 0 • (![1, 0] : Fin 2 → ℂ⟦X⟧) + w 1 • (![0, 1] : Fin 2 → ℂ⟦X⟧) := by
      funext i
      fin_cases i <;> simp
    rw [hv, hw]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    exact add_mem
      (add_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h11))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h21)))
      (add_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h12))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h22)))
  | add a b ha hb => exact add_mem ha hb

/-- The Clebsch–Gordan decomposition of the tensor square of the fundamental representation `V`
of the quantum group of `sl₂`: `V ⊗ V` is the direct sum of the triplet, which is stable under
the operators `H x`, `E` and `F`, and the singlet, which they kill. -/
theorem tensorObj_sl2Fund_clebschGordan :
    IsCompl fundSqTriplet fundSqSinglet ∧
      (∀ z ∈ fundSqTriplet, (∀ x : ℂ, (tensorObj sl2Fund sl2Fund).H x z ∈ fundSqTriplet) ∧
        (tensorObj sl2Fund sl2Fund).E () z ∈ fundSqTriplet ∧
        (tensorObj sl2Fund sl2Fund).F () z ∈ fundSqTriplet) ∧
      ∀ z ∈ fundSqSinglet,
        (∀ x : ℂ, (tensorObj sl2Fund sl2Fund).H x z =
          (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))) ∧
        (tensorObj sl2Fund sl2Fund).E () z = (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) ∧
        (tensorObj sl2Fund sl2Fund).F () z = (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) :=
  ⟨⟨disjoint_fundSqTriplet_fundSqSinglet, codisjoint_fundSqTriplet_fundSqSinglet⟩,
    fun z hz => ⟨fun x => tensorObj_sl2Fund_H_mem_fundSqTriplet x z hz,
      tensorObj_sl2Fund_E_mem_fundSqTriplet z hz, tensorObj_sl2Fund_F_mem_fundSqTriplet z hz⟩,
    fun z hz => ⟨fun x => tensorObj_sl2Fund_H_fundSqSinglet x z hz,
      tensorObj_sl2Fund_E_F_fundSqSinglet z hz⟩⟩

end

end QuantumGroup.HadicWeightRep
