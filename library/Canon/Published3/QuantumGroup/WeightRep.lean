/-
Weight representations of a quantum group over a commutative ring, and their category.
-/
import Canon.QuantumGroup.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Weight representations of a quantum group

Fix a root datum: a Cartan datum `C` on `I`, an abelian group `X` of weights, simple roots
`α i : X` and simple coroots `h i : X →+ ℤ` with `h i (α j) = a i j` (the hypothesis `D`).  A
weight representation of the quantum group of this root datum, over a commutative ring `k` at a
unit `q`, is a `k`-module that is the direct sum of weight spaces, with operators `E_i` and `F_i`
that raise and lower the weight by `α_i` and satisfy the relations of the quantum group.

## Main definitions

* `Published3.QuantumGroup.WeightRep D k q`: the weight representations.
* `Published3.QuantumGroup.WeightRep.K M μ`: the action of the group-like element `K_μ` of a
  coweight `μ`.
* `Published3.QuantumGroup.WeightRep.category`: the category of weight representations; it is
  `k`-linear.
* `Published3.QuantumGroup.WeightRep.tensorE M N`, `Published3.QuantumGroup.WeightRep.tensorF M N`:
  the operators of the generators on a tensor product of two weight representations.
-/

universe u

open CategoryTheory

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}

/-- A **weight representation** of the quantum group of a root datum, over a commutative ring `k`
at a unit `q` of `k`.  The root datum has the weights `X`, the simple roots `α i` and the simple
coroots `h i`, with `⟨h i, α j⟩ = a i j`; put `q_i = q ^ d i`.  A weight representation is a
`k`-module `V` with submodules `V_x = weight x`, the weight spaces, one for each weight `x`, of
which `V` is the direct sum, and with linear maps `E_i` and `F_i` from `V` to `V`, such that

* `E_i` maps `V_x` to `V_(x + α i)` and `F_i` maps `V_x` to `V_(x - α i)`;
* `E_i F_i - F_i E_i` multiplies the vectors of weight `x` by the quantum integer `[⟨h i, x⟩]` at
  `q_i`, and `E_i F_j = F_j E_i` for `i ≠ j`;
* the `E_i` satisfy the quantum Serre relations
  `∑_l (-1)^l [1 - a i j choose l]_(q_i) E_i^(1 - a i j - l) E_j E_i^l = 0` for `i ≠ j`, and so do
  the `F_i`.

The group-like element `K_μ` of a coweight `μ : X →+ ℤ` acts on `V_x` as the scalar `q ^ ⟨μ, x⟩`:
see `WeightRep.K`.

See more: rouquier-2-kac-moody p.33
See more: rouquier-2-kac-moody p.34
See more: khovanov-lauda-iii p.9
Convention: any commutative ring `k` and unit `q` instead of `ℚ(v)`; weights in any abelian group, without perfect pairing or injective `i ↦ α i`, `i ↦ h i`; a functor `λ ↦ V(λ)` on the source's `′U_v(𝔤)` is written as the graded module `⊕ V(λ)`; the commutator is the quantum integer, as in Lusztig's algebra. -/
structure WeightRep (D : ∀ i j, h i (α j) = C.cartan i j) (k : Type u) [CommRing k] (q : kˣ) where
  /-- The underlying `k`-module. -/
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  /-- The weight space of a weight. -/
  weight : X → Submodule k V
  /-- The weight spaces are independent. -/
  iSupIndep_weight : iSupIndep weight
  /-- The weight spaces span the module. -/
  iSup_weight : ⨆ x, weight x = ⊤
  /-- The action of the generators `E_i`. -/
  E : I → Module.End k V
  /-- The action of the generators `F_i`. -/
  F : I → Module.End k V
  /-- `E_i` raises the weight by `α i`. -/
  E_mem : ∀ i x, ∀ v ∈ weight x, E i v ∈ weight (x + α i)
  /-- `F_i` lowers the weight by `α i`. -/
  F_mem : ∀ i x, ∀ v ∈ weight x, F i v ∈ weight (x - α i)
  /-- `E_i F_i - F_i E_i` acts on the vectors of weight `x` as the quantum integer `[⟨h i, x⟩]`. -/
  lie_self : ∀ i x, ∀ v ∈ weight x, E i (F i v) - F i (E i v) = qInt (q ^ C.d i) (h i x) • v
  /-- `E_i` and `F_j` commute for `i ≠ j`. -/
  lie_of_ne : ∀ i j, i ≠ j → E i * F j = F j * E i
  /-- The quantum Serre relations of the `E_i`. -/
  serre_E : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (E i) (E j) = 0
  /-- The quantum Serre relations of the `F_i`. -/
  serre_F : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (F i) (F j) = 0

namespace WeightRep

variable {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

instance instAddCommGroup (M : WeightRep D k q) : AddCommGroup M.V :=
  M.addCommGroup

instance instModule (M : WeightRep D k q) : Module k M.V :=
  M.module

/-- Two linear maps from a weight representation that agree on every weight space are equal. -/
theorem linearMap_ext (M : WeightRep D k q) {N : Type*} [AddCommGroup N] [Module k N]
    {f g : M.V →ₗ[k] N} (hfg : ∀ x, ∀ v ∈ M.weight x, f v = g v) : f = g := by
  have hle : (⨆ x, M.weight x) ≤ LinearMap.eqLocus f g := iSup_le fun x v hv => hfg x v hv
  rw [M.iSup_weight] at hle
  exact LinearMap.ext fun v => hle Submodule.mem_top

/-- A weight representation is the direct sum of its weight spaces. -/
theorem isInternal (M : WeightRep D k q) [DecidableEq X] : DirectSum.IsInternal M.weight :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top M.iSupIndep_weight M.iSup_weight

open Classical in
/-- The action of the group-like element `K_μ` of a coweight `μ`, an additive map `X → ℤ`, on a
weight representation: the linear map that multiplies the vectors of weight `x` by `q ^ ⟨μ, x⟩`.
The element `K_i` is the one of the coweight `d i • h i`: it multiplies the vectors of weight `x`
by `q_i ^ ⟨h i, x⟩`, where `q_i = q ^ d i`, and its inverse `K_i⁻¹` is the one of `-(d i • h i)`.

See more: khovanov-lauda-iii p.8 -/
def K (M : WeightRep D k q) (μ : X →+ ℤ) : Module.End k M.V :=
  DirectSum.toModule k X M.V (fun x => ((q ^ μ x : kˣ) : k) • (M.weight x).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.weight) M.isInternal).symm.toLinearMap

/-- The element `K_μ` multiplies the vectors of weight `x` by `q ^ ⟨μ, x⟩`. -/
theorem K_apply (M : WeightRep D k q) (μ : X →+ ℤ) {x : X} {v : M.V} (hv : v ∈ M.weight x) :
    M.K μ v = ((q ^ μ x : kˣ) : k) • v := by
  classical
  have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.weight) M.isInternal).symm v =
      DirectSum.lof k X (fun x => M.weight x) x ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of M.weight x ⟨v, hv⟩).symm
  rw [K, LinearMap.comp_apply, LinearEquiv.coe_coe, e, DirectSum.toModule_lof,
    LinearMap.smul_apply, Submodule.subtype_apply]

/-- The morphisms of weight representations from `M` to `N`, as a submodule of the linear maps:
the `k`-linear maps that commute with the `E_i` and the `F_i` and send each weight space into the
weight space of the same weight. -/
def homSubmodule (M N : WeightRep D k q) : Submodule k (M.V →ₗ[k] N.V) where
  carrier := {f | (∀ i, f ∘ₗ M.E i = N.E i ∘ₗ f) ∧ (∀ i, f ∘ₗ M.F i = N.F i ∘ₗ f) ∧
    ∀ x, ∀ v ∈ M.weight x, f v ∈ N.weight x}
  add_mem' hf hg :=
    ⟨fun i => by rw [LinearMap.add_comp, LinearMap.comp_add, hf.1, hg.1],
      fun i => by rw [LinearMap.add_comp, LinearMap.comp_add, hf.2.1, hg.2.1],
      fun x v hv => (N.weight x).add_mem (hf.2.2 x v hv) (hg.2.2 x v hv)⟩
  zero_mem' :=
    ⟨fun i => by rw [LinearMap.zero_comp, LinearMap.comp_zero],
      fun i => by rw [LinearMap.zero_comp, LinearMap.comp_zero],
      fun x _ _ => (N.weight x).zero_mem⟩
  smul_mem' c _ hf :=
    ⟨fun i => by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.1],
      fun i => by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.2.1],
      fun x v hv => (N.weight x).smul_mem c (hf.2.2 x v hv)⟩

/-- The **category of weight representations** of the quantum group of a root datum, over a
commutative ring `k` at a unit `q`.  A morphism from `M` to `N` is a `k`-linear map that commutes
with the operators `E_i` and `F_i` and sends the weight space of each weight into the weight space
of the same weight, so that it commutes with the elements `K_μ` as well; morphisms are composed as
maps.

See more: rouquier-2-kac-moody p.34
Convention: the natural transformations between two functors on the source's category, as maps between the graded modules. -/
@[instance_reducible]
def category : Category.{u} (WeightRep D k q) where
  Hom M N := homSubmodule M N
  id M := ⟨LinearMap.id, fun _ => rfl, fun _ => rfl, fun _ _ hv => hv⟩
  comp f g := ⟨g.1 ∘ₗ f.1,
    fun i => by
      rw [LinearMap.comp_assoc, f.2.1, ← LinearMap.comp_assoc, g.2.1, LinearMap.comp_assoc],
    fun i => by
      rw [LinearMap.comp_assoc, f.2.2.1, ← LinearMap.comp_assoc, g.2.2.1, LinearMap.comp_assoc],
    fun x v hv => g.2.2.2 x _ (f.2.2.2 x v hv)⟩

instance instCategory : Category.{u} (WeightRep D k q) :=
  category

/-- Two morphisms with the same underlying linear map are equal. -/
theorem hom_ext {M N : WeightRep D k q} {f g : M ⟶ N} (hfg : f.1 = g.1) : f = g :=
  Subtype.ext hfg

/-- The linear map under a composite is the composite of the linear maps. -/
theorem comp_val {M N P : WeightRep D k q} (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).1 = g.1 ∘ₗ f.1 :=
  rfl

/-- The linear map under the identity morphism is the identity. -/
theorem id_val (M : WeightRep D k q) : (𝟙 M : M ⟶ M).1 = LinearMap.id :=
  rfl

instance preadditive : Preadditive (WeightRep D k q) where
  homGroup M N := inferInstanceAs (AddCommGroup (homSubmodule M N))
  add_comp _ _ _ f f' g := Subtype.ext (LinearMap.comp_add f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (LinearMap.add_comp f.1 g'.1 g.1)

instance linear : Linear k (WeightRep D k q) where
  homModule M N := inferInstanceAs (Module k (homSubmodule M N))
  smul_comp _ _ _ r f g := Subtype.ext (LinearMap.comp_smul g.1 r f.1)
  comp_smul _ _ _ f r g := Subtype.ext (LinearMap.smul_comp r g.1 f.1)

/-- The forgetful functor from weight representations to `k`-modules. -/
def forget : WeightRep D k q ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k M.V
  map f := ModuleCat.ofHom f.1

section Tensor

open TensorProduct

variable (M N : WeightRep D k q) (i : I)

/-- The action of the generator `E_i` on the tensor product of two weight representations, through
the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, where `K_i` is the element `K_μ` of the coweight
`μ = d i • h i`: on vectors `v` of weight `x` and `w` of weight `y` it is
`v ⊗ w ↦ q_i ^ ⟨h i, y⟩ E_i v ⊗ w + v ⊗ E_i w`.

See more: egno-tensor-categories p.120 -/
def tensorE : Module.End k (M.V ⊗[k] N.V) :=
  TensorProduct.map (M.E i) (N.K (C.d i • h i)) + TensorProduct.map 1 (N.E i)

/-- The action of the generator `F_i` on the tensor product of two weight representations, through
the coproduct `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, where `K_i⁻¹` is the element `K_μ` of the coweight
`μ = -(d i • h i)`: on vectors `v` of weight `x` and `w` of weight `y` it is
`v ⊗ w ↦ F_i v ⊗ w + q_i ^ (-⟨h i, x⟩) v ⊗ F_i w`.

See more: egno-tensor-categories p.120 -/
def tensorF : Module.End k (M.V ⊗[k] N.V) :=
  TensorProduct.map (M.F i) 1 + TensorProduct.map (M.K (-(C.d i • h i))) (N.F i)

end Tensor

end WeightRep

end Published3.QuantumGroup

end
