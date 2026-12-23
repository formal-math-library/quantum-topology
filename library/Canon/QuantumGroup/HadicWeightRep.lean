/-
Weight representations of the h-adic quantum group of a reductive datum.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Analysis.Complex.Basic
import Canon.QuantumGroup.Basic

/-!
# Weight representations of the h-adic quantum group

Let `𝔥` be a complex vector space, in practice the Cartan subalgebra of a reductive Lie algebra
`𝔤`, let `Λ` be a group of linear forms on `𝔥` that contains the simple roots (the allowed weights,
for instance the character lattice of a maximal torus), let `B` be a symmetric bilinear form on the
dual of `𝔥` and let `α i` be linearly independent linear forms on `𝔥` (the simple roots) of non-zero
square length, such that the numbers `a i j = 2 (α i, α j) / (α i, α i)` form a generalized Cartan
matrix (`QuantumGroup.IsCartanForm B α`); that the `α i` lie in `Λ` is the instance
`Fact (∀ i, α i ∈ Λ)`.  The ring of scalars is the ring `ℂ⟦X⟧` of formal power series in `ħ = X`,
and `q ^ c` denotes the series `exp (c ħ)`, so that `q = exp ħ`.

The Drinfeld–Jimbo quantum group `U_ħ(𝔤)` of these data is topologically generated over `ℂ⟦X⟧` by
`𝔥` and elements `E i`, `F i`, with `K_μ = exp (ħ h_μ)` for the element `h_μ` of `𝔥` attached to a
linear form `μ` by the form, `K_i = K_(α i)` and `q_i = q ^ ((α i, α i) / 2)`, subject to

* `[x, E i] = α i x • E i` and `[x, F i] = -α i x • F i` for `x` in `𝔥`, which commute with each
  other;
* `(q_i - q_i⁻¹) • [E i, F j] = δ_ij (K_i - K_i⁻¹)`;
* the quantum Serre relations at `q_i` with exponent `1 - 2 (α i, α j) / (α i, α i)`, in the `E`s
  and in the `F`s.

A weight representation is a module on which `𝔥` acts diagonalisably; on a vector of weight `l`
the element `K_μ` acts as the scalar `q ^ (l, μ)`.  This file defines these representations
directly by the action of the generators.

## Main definitions

* `QuantumGroup.IsCartanForm B α`: the data are a symmetric form and simple roots whose values
  are a symmetrized generalized Cartan matrix.
* `QuantumGroup.HadicWeightRep Λ B α`: the weight representations of finite rank with weights in
  `Λ`; they form a category.
* `QuantumGroup.HadicWeightRep.weightSpace`: the weight spaces of a family of operators.
* `QuantumGroup.HadicWeightRep.forget`: the forgetful functor to modules over `ℂ⟦X⟧`.
-/

open PowerSeries CategoryTheory

noncomputable section

namespace QuantumGroup

/-- The unit `q ^ c = exp (c ħ)` of the ring `ℂ⟦X⟧` of formal power series in `ħ = X`, for a
complex number `c`; its inverse is `q ^ (-c)`, and `q ^ 1 = exp ħ` is `q`. -/
def hadicPow (c : ℂ) : ℂ⟦X⟧ˣ where
  val := rescale c (exp ℂ)
  inv := rescale (-c) (exp ℂ)
  val_inv := by
    rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero_apply, constantCoeff_exp, map_one]
  inv_val := by
    rw [exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero_apply, constantCoeff_exp, map_one]

/-- The bilinear form `B` on the dual of the complex vector space `𝔥` and the family `α` of
linear forms on `𝔥` are a **symmetric form and simple roots with a symmetrized generalized Cartan
matrix**: the form is symmetric, the simple roots are linearly independent and of non-zero
square length `(α i, α i) = B (α i) (α i)`, each of them has a simple coroot `h i` in `𝔥`, the
vector with `(α i, γ) = d i * γ (h i)` for all linear forms `γ`, where `d i = (α i, α i) / 2`, and
for `i ≠ j` the number `a i j = α j (h i)`, which is `2 (α i, α j) / (α i, α i)`, is an integer
`≤ 0`.  Then `a`, with `2` on the diagonal, is the Cartan matrix of the data, and the values
`(α i, α j) = d i * a i j` of the form on the simple roots are its symmetrization.

Convention: wider than the source, whose case it gives back: `B` over ℂ on the dual of `𝔥` (`Λ ⊗ ℂ` there; `Λ` enters in `HadicWeightRep`), not integral, as `q = exp ħ` needs no roots; `(α i, α i) / 2` any non-zero complex; `𝔥`, `ι` arbitrary, the coroots given through the form. 

These are the data on which the quantum group of a connected reductive group `G` depends, extended
to complex scalars: `𝔥` is the Lie algebra of a maximal torus, its dual is spanned by the weight
lattice, `α` is a system of simple roots, and the form takes the symmetrized Cartan matrix as its
values on them.  The source's forms on the weight lattice, with values in `(1/d) ℤ`, extend to such
data, and where they give a braiding the weight representations of these data are the source's
braided category (`Checks.QuantumGroupReps.exists_braided_isEquivalence`).  Every nondegenerate
invariant form on the Lie algebra of a reductive group gives such data
(`LinearAlgebraicGroup.IsMaximalTorus.isCartanForm_dualForm`), and data with the values of a Cartan
matrix of finite type are those of a root datum (`Checks.QuantumGroupReps.exists_hasRootDatum`).

See more: gjs-finiteness-skein-modules p.9 -/
class IsCartanForm {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥) : Prop where
  /-- The form is symmetric. -/
  isSymm : B.IsSymm
  /-- The simple roots are linearly independent. -/
  linearIndependent : LinearIndependent ℂ α
  /-- The simple roots have non-zero square length. -/
  root_self_ne_zero : ∀ i, B (α i) (α i) ≠ 0
  /-- Each simple root has a simple coroot `h` in `𝔥`, with `(α i, γ) = d i * γ h` for all linear
  forms `γ`, where `d i = (α i, α i) / 2`. -/
  exists_coroot : ∀ i, ∃ h : 𝔥, ∀ γ : Module.Dual ℂ 𝔥, B (α i) γ = B (α i) (α i) / 2 * γ h
  /-- The Cartan numbers of two different simple roots are integers `≤ 0`. -/
  cartan_nonpos : ∀ i j, i ≠ j → ∃ m : ℕ, 2 * B (α i) (α j) / B (α i) (α i) = -(m : ℂ)

/-- In finite dimension a linear form of non-zero square length has a coroot: the functional
`γ ↦ 2 (α, γ) / (α, α)` on the dual of `𝔥` is the evaluation at a vector of `𝔥`. -/
theorem exists_coroot_of_finiteDimensional {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]
    [FiniteDimensional ℂ 𝔥] (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    {α : Module.Dual ℂ 𝔥} (hα : B α α ≠ 0) :
    ∃ h : 𝔥, ∀ γ : Module.Dual ℂ 𝔥, B α γ = B α α / 2 * γ h := by
  refine ⟨(Module.evalEquiv ℂ 𝔥).symm ((2 / B α α) • B α), fun γ => ?_⟩
  rw [Module.apply_evalEquiv_symm_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp

/-- All linear forms are allowed weights in the group `⊤`. -/
instance fact_mem_top {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    (α : ι → Module.Dual ℂ 𝔥) : Fact (∀ i, α i ∈ (⊤ : AddSubgroup (Module.Dual ℂ 𝔥))) :=
  ⟨fun _ => AddSubgroup.mem_top _⟩

namespace HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]

/-- The symmetric pairing `(l, m)` of two linear forms given by a bilinear form `B` on the dual
of `𝔥`: the value `B l m` when `B` is symmetric, and the mean of `B l m` and `B m l` in general. -/
def pairing (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (l m : Module.Dual ℂ 𝔥) : ℂ :=
  (B l m + B m l) / 2

/-- The weight space of weight `l` of a family of operators `H x`, `x` in `𝔥`, on a module over
`ℂ⟦X⟧`: the vectors `v` with `H x v = l x • v` for all `x`. -/
def weightSpace {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] (H : 𝔥 → Module.End ℂ⟦X⟧ M)
    (l : Module.Dual ℂ 𝔥) : Submodule ℂ⟦X⟧ M :=
  ⨅ x : 𝔥, LinearMap.ker (H x - C (l x) • (1 : Module.End ℂ⟦X⟧ M))

end HadicWeightRep

open HadicWeightRep in
/-- A **weight representation of finite rank of the h-adic quantum group** `U_ħ(𝔤)`, with weights
in the group `Λ` of linear forms on `𝔥`, for the symmetric bilinear form `B` on the dual of `𝔥`
and the simple roots `α i` in `Λ` (`QuantumGroup.IsCartanForm B α`).

For the data of the source, the weights and simple roots of a connected reductive group `G` and a
form `B` for which `Rep_ħ^fd(G)` has the braiding of `q ^ B`, they are this braided category
(`Checks.QuantumGroupReps.exists_braided_isEquivalence`).  For the form that an invariant form on
the Lie algebra induces, they are also the weight modules of finite rank over the quantum group
`U_ħ(𝔤)` of the Lie algebra and that form
(`QuantumGroup.HadicWeightRep.exists_isEquivalence_of_isReductive`); the theorems of the library use
such forms only, and their coroots are those of `G`
(`QuantumGroup.HadicWeightRep.K_root_apply_of_lieInvariant`).

See more: gjs-finiteness-skein-modules p.33 ; gjs-finiteness-skein-modules p.9 ; egno-tensor-categories p.286
Convention: `Λ` contains the roots, as in a root datum; `q = exp X`, `X` the source's `ħ`, half Etingof's (`q = exp (ħ/2)`); Drinfeld–Jimbo generators, divided powers over `ℂ⟦X⟧`; grading by weights of `𝔥`; `K μ` for forms `μ`, by `B`, for a group Weyl-invariant (source: only its values on simple roots).

The form is invariant under the Weyl group (`QuantumGroup.IsCartanForm.reflection_invariant_iff`):
the simple coroots are the vectors `h i` of `𝔥` with `(α i, γ) = d i * γ (h i)` for all linear forms
`γ`, where `d i = (α i, α i) / 2`.  So a weight is orthogonal to the simple roots exactly when it
vanishes on the simple coroots, as the differential of a character of the group does; for `GL_n` the
determinant is such a weight.  Here `q = exp ħ` and `q_i = q ^ (d i)`.

It is a free module `M` of finite rank over the ring `ℂ⟦X⟧` of formal power series in `ħ = X`,
with operators `H x` depending linearly on `x` in `𝔥`, `E i`, `F i` for each simple root, and
`K μ` for each linear form `μ` on `𝔥`, such that

* `M` is spanned by its weight spaces (the vectors `v` with `H x v = l x • v` for all `x`), so
  that the `H x` commute, and every weight `l` with a nonzero weight space lies in `Λ`;
* `K μ` multiplies the vectors of weight `l` by `q ^ (l, μ)`, so that it is determined by the
  other data, and `K (α i)`, which multiplies them by `q_i ^ (l (h i))`, is the action of `K_i`;
* `[H x, E i] = α i x • E i` and `[H x, F i] = -α i x • F i`;
* `(q_i - q_i⁻¹) • [E i, F j] = δ_ij (K (α i) - K (-α i))`;
* the quantum Serre relations hold for `E i`, `E j` and for `F i`, `F j`, `i ≠ j`, at `q_i` with
  exponent `1 - 2 (α i, α j) / (α i, α i)`.

Only weights that are integral on the `h i` occur
(`QuantumGroup.HadicWeightRep.exists_int_reflect`).  If `Λ` is finitely generated and the form has
the values of the symmetrised Cartan matrix of a reductive group, the elements of `Λ` with this
property, the `α i` and the `h i` are the root datum of such a group, and these are the
representations of its quantum group
(`Checks.QuantumGroupReps.exists_isEquivalence_formalLusztigRep`).

The source gives the values of the form on the simple roots, those of the symmetrised Cartan matrix.
They determine the form if the simple roots span the dual of `𝔥`, as for a semisimple group
(`QuantumGroup.IsCartanForm.eq_of_span_eq_top`).  For every reductive group the braiding of the form
exists exactly if the `h i` are the simple coroots of the group
(`Checks.QuantumGroupReps.exists_braiding_iff_isRootForm`). -/
structure HadicWeightRep {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
    (Λ : AddSubgroup (Module.Dual ℂ 𝔥)) (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    (α : ι → Module.Dual ℂ 𝔥) [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] where
  /-- The underlying module over `ℂ⟦X⟧`. -/
  M : Type
  [addCommGroup : AddCommGroup M]
  [module : Module ℂ⟦X⟧ M]
  [free : Module.Free ℂ⟦X⟧ M]
  [finite : Module.Finite ℂ⟦X⟧ M]
  /-- The action of the elements of `𝔥`. -/
  H : 𝔥 →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ M
  /-- The action of the generators `E i`. -/
  E : ι → Module.End ℂ⟦X⟧ M
  /-- The action of the generators `F i`. -/
  F : ι → Module.End ℂ⟦X⟧ M
  /-- The action of the elements `K_μ = exp (ħ h_μ)`. -/
  K : Module.Dual ℂ 𝔥 → Module.End ℂ⟦X⟧ M
  iSup_weightSpace : ⨆ l, weightSpace H l = ⊤
  mem_of_weightSpace_ne_bot : ∀ l, weightSpace H l ≠ ⊥ → l ∈ Λ
  K_apply : ∀ (μ l : Module.Dual ℂ 𝔥), ∀ v ∈ weightSpace H l,
    K μ v = (hadicPow (pairing B l μ) : ℂ⟦X⟧) • v
  lie_H_E : ∀ x i, H x * E i - E i * H x = C (α i x) • E i
  lie_H_F : ∀ x i, H x * F i - F i * H x = -(C (α i x) • F i)
  lie_E_F : ∀ i j, ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
      (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) • (E i * F j - F j * E i) =
    if i = j then K (α i) - K (-α i) else 0
  serre_E : ∀ i j, i ≠ j → ∀ n : ℕ,
    (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i) →
      qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (E i) (E j) = 0
  serre_F : ∀ i j, i ≠ j → ∀ n : ℕ,
    (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i) →
      qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (F i) (F j) = 0

namespace HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

instance instAddCommGroup (M : HadicWeightRep Λ B α) : AddCommGroup M.M :=
  M.addCommGroup

instance instModule (M : HadicWeightRep Λ B α) : Module ℂ⟦X⟧ M.M :=
  M.module

instance instFree (M : HadicWeightRep Λ B α) : Module.Free ℂ⟦X⟧ M.M :=
  M.free

instance instFinite (M : HadicWeightRep Λ B α) : Module.Finite ℂ⟦X⟧ M.M :=
  M.finite

/-- A **morphism of weight representations** of the h-adic quantum group: a linear map over
`ℂ⟦X⟧` that commutes with the operators `H x`, `E i` and `F i`, and hence with the `K μ`. These are
the linear maps that commute with every element of the quantum group (theorem
`FurtherTheory.exists_hom_eq_iff_forall_quantumAlgebra`).

See more: standard textbooks -/
@[ext]
structure Hom (M N : HadicWeightRep Λ B α) where
  /-- The underlying linear map. -/
  hom : M.M →ₗ[ℂ⟦X⟧] N.M
  comm_H : ∀ x, hom ∘ₗ M.H x = N.H x ∘ₗ hom
  comm_E : ∀ i, hom ∘ₗ M.E i = N.E i ∘ₗ hom
  comm_F : ∀ i, hom ∘ₗ M.F i = N.F i ∘ₗ hom

instance category : Category (HadicWeightRep Λ B α) where
  Hom M N := Hom M N
  id M := ⟨LinearMap.id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom,
    fun x => by rw [LinearMap.comp_assoc, f.comm_H, ← LinearMap.comp_assoc, g.comm_H,
      LinearMap.comp_assoc],
    fun i => by rw [LinearMap.comp_assoc, f.comm_E, ← LinearMap.comp_assoc, g.comm_E,
      LinearMap.comp_assoc],
    fun i => by rw [LinearMap.comp_assoc, f.comm_F, ← LinearMap.comp_assoc, g.comm_F,
      LinearMap.comp_assoc]⟩

/-- The linear maps from `M` to `N` that commute with the operators `H x`, `E i` and `F i`
form a submodule over `ℂ⟦X⟧`. -/
def homSubmodule (M N : HadicWeightRep Λ B α) : Submodule ℂ⟦X⟧ (M.M →ₗ[ℂ⟦X⟧] N.M) where
  carrier := {f | (∀ x, f ∘ₗ M.H x = N.H x ∘ₗ f) ∧ (∀ i, f ∘ₗ M.E i = N.E i ∘ₗ f) ∧
    ∀ i, f ∘ₗ M.F i = N.F i ∘ₗ f}
  add_mem' hf hg :=
    ⟨fun x => by rw [LinearMap.add_comp, LinearMap.comp_add, hf.1, hg.1],
      fun i => by rw [LinearMap.add_comp, LinearMap.comp_add, hf.2.1, hg.2.1],
      fun i => by rw [LinearMap.add_comp, LinearMap.comp_add, hf.2.2, hg.2.2]⟩
  zero_mem' :=
    ⟨fun x => by rw [LinearMap.zero_comp, LinearMap.comp_zero],
      fun i => by rw [LinearMap.zero_comp, LinearMap.comp_zero],
      fun i => by rw [LinearMap.zero_comp, LinearMap.comp_zero]⟩
  smul_mem' s _ hf :=
    ⟨fun x => by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.1],
      fun i => by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.2.1],
      fun i => by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.2.2]⟩

/-- The morphisms from `M` to `N` are the elements of `homSubmodule M N`. -/
def homEquiv (M N : HadicWeightRep Λ B α) : (M ⟶ N) ≃ homSubmodule M N where
  toFun f := ⟨f.hom, f.comm_H, f.comm_E, f.comm_F⟩
  invFun f := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Morphisms of weight representations are added as linear maps. -/
instance homAddCommGroup (M N : HadicWeightRep Λ B α) : AddCommGroup (M ⟶ N) :=
  (homEquiv M N).addCommGroup

/-- Morphisms of weight representations are multiplied by scalars as linear maps. -/
instance homModule (M N : HadicWeightRep Λ B α) : Module ℂ⟦X⟧ (M ⟶ N) :=
  (homEquiv M N).module ℂ⟦X⟧

theorem add_hom {M N : HadicWeightRep Λ B α} (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom :=
  rfl

theorem smul_hom {M N : HadicWeightRep Λ B α} (s : ℂ⟦X⟧) (f : M ⟶ N) :
    (s • f).hom = s • f.hom :=
  rfl

instance preadditive : Preadditive (HadicWeightRep Λ B α) where
  add_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (LinearMap.add_comp _ _ _)

/-- The category of weight representations of the h-adic quantum group is **linear over the
ring** `ℂ⟦X⟧` of formal power series in `ħ = X`: the morphisms between two objects form a module
over `ℂ⟦X⟧`, a morphism being added to another and multiplied by a scalar series as a linear
map over `ℂ⟦X⟧`, and composition is bilinear. It is the only linear structure over `ℂ⟦X⟧` on the
category whose scalars multiply the underlying linear maps
(`FurtherTheory.eq_hadicWeightRep_linear_iff`).

See more: standard textbooks -/
instance linear : Linear ℂ⟦X⟧ (HadicWeightRep Λ B α) where
  smul_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (LinearMap.smul_comp _ _ _)

/-- The forgetful functor from weight representations to modules over `ℂ⟦X⟧`. -/
def forget : HadicWeightRep Λ B α ⥤ ModuleCat ℂ⟦X⟧ where
  obj M := ModuleCat.of ℂ⟦X⟧ M.M
  map f := ModuleCat.ofHom f.hom

section Tensor

open TensorProduct

variable (M N : HadicWeightRep Λ B α)

/-- The action of `x` in `𝔥` on the tensor product of two weight representations, through the
coproduct `Δ x = x ⊗ 1 + 1 ⊗ x`. -/
def tensorH : 𝔥 →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) where
  toFun x := TensorProduct.map (M.H x) 1 + TensorProduct.map 1 (N.H x)
  map_add' x y := by
    rw [map_add, map_add, TensorProduct.map_add_left, TensorProduct.map_add_right]
    abel
  map_smul' c x := by
    rw [map_smulₛₗ, map_smulₛₗ, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
      smul_add]

/-- The value of `tensorH` at `x` in `𝔥`. -/
theorem tensorH_apply (x : 𝔥) :
    tensorH M N x = TensorProduct.map (M.H x) 1 + TensorProduct.map 1 (N.H x) :=
  rfl

/-- The action of `E i` on the tensor product of two weight representations, through the
coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
def tensorE (i : ι) : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  TensorProduct.map (M.E i) (N.K (α i)) + TensorProduct.map 1 (N.E i)

/-- The action of `F i` on the tensor product of two weight representations, through the
coproduct `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
def tensorF (i : ι) : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  TensorProduct.map (M.F i) 1 + TensorProduct.map (M.K (-α i)) (N.F i)

/-- The action of `K_μ` on the tensor product of two weight representations, through the
coproduct `Δ K_μ = K_μ ⊗ K_μ`. -/
def tensorK (μ : Module.Dual ℂ 𝔥) : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  TensorProduct.map (M.K μ) (N.K μ)

end Tensor

end HadicWeightRep

end QuantumGroup
