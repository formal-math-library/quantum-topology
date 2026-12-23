import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower

universe u v w w' x
open TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]

set_option hygiene false in local notation "𝔘" => UniversalEnvelopingAlgebra K L

/-- A `𝔘(𝔤)`-bimodule is *Harish-Chandra* if it is finitely generated (as a left module) and the
adjoint action `x ↦ (m ↦ x • m - m • x)` of `𝔤` is locally finite.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.4, unnumbered (p. 6).
Catalogue: rt-def-harish-chandra-bimodule. -/
def IsHarishChandraBimodule (M : Type w) [AddCommGroup M] [Module K M] [Module 𝔘 M]
    [Module 𝔘ᵐᵒᵖ M] : Prop :=
  Module.Finite 𝔘 M ∧ ∀ m : M, ∃ V : Submodule K M, m ∈ V ∧ FiniteDimensional K V ∧
    ∀ x : L, ∀ v ∈ V, ι K x • v - MulOpposite.op (ι K x) • v ∈ V

variable (A : Type w) (B : Type w') [AddCommGroup A] [Module K A] [Module 𝔘 A] [Module 𝔘ᵐᵒᵖ A]
  [IsScalarTower K 𝔘 A] [AddCommGroup B] [Module K B] [Module 𝔘 B]

/-- The balancing relations `(a • r) ⊗ b - a ⊗ (r • b)` spanning the kernel of
`A ⊗_K B → A ⊗_𝔘 B`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.4, unnumbered (p. 6).
Catalogue: rt-con-tensor-product-harish-chandra-bimodules. -/
def balancingSubmodule [IsScalarTower K 𝔘ᵐᵒᵖ A] [SMulCommClass 𝔘 𝔘ᵐᵒᵖ A] [Module 𝔘ᵐᵒᵖ B]
    [IsScalarTower K 𝔘 B] [IsScalarTower K 𝔘ᵐᵒᵖ B] [SMulCommClass 𝔘 𝔘ᵐᵒᵖ B] :
    Submodule 𝔘 (A ⊗[K] B) :=
  Submodule.span 𝔘
    {t | ∃ (a : A) (r : 𝔘) (b : B), t = (MulOpposite.op r • a) ⊗ₜ[K] b - a ⊗ₜ[K] (r • b)}

/-- *Convolution* `A ∗ B = A ⊗_𝔘 B` of bimodules (underived), both actions on `A` and on `B`
`K`-linear: a left `𝔘`-module through `A` and a right `𝔘`-module through `B`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.4, unnumbered (p. 6).
Catalogue: rt-con-tensor-product-harish-chandra-bimodules. -/
abbrev Convolution [IsScalarTower K 𝔘ᵐᵒᵖ A] [SMulCommClass 𝔘 𝔘ᵐᵒᵖ A] [Module 𝔘ᵐᵒᵖ B]
    [IsScalarTower K 𝔘 B] [IsScalarTower K 𝔘ᵐᵒᵖ B] [SMulCommClass 𝔘 𝔘ᵐᵒᵖ B] : Type _ :=
  (A ⊗[K] B) ⧸ balancingSubmodule K L A B

variable [IsScalarTower K 𝔘ᵐᵒᵖ A] [SMulCommClass 𝔘 𝔘ᵐᵒᵖ A] [Module 𝔘ᵐᵒᵖ B]
  [IsScalarTower K 𝔘 B] [IsScalarTower K 𝔘ᵐᵒᵖ B] [SMulCommClass 𝔘 𝔘ᵐᵒᵖ B]

/-- The right `𝔘`-module `A ∗ B`, `(a ⊗ b) • r = a ⊗ (b • r)`: `lTensor` of the right action on
`B`, descended to the quotient by `Submodule.mapQ`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.4, unnumbered (p. 6).
Catalogue: rt-con-tensor-product-harish-chandra-bimodules. -/
instance : Module 𝔘ᵐᵒᵖ (Convolution K L A B) :=
  Module.compHom _
    { toFun := fun r => Submodule.mapQ (balancingSubmodule K L A B) (balancingSubmodule K L A B)
        (AlgebraTensorModule.lTensor 𝔘 A (DistribSMul.toLinearMap K B r)) <| by
          rw [balancingSubmodule, Submodule.span_le]
          rintro _ ⟨a, s, b, rfl⟩
          refine Submodule.subset_span ⟨a, s, r • b, ?_⟩
          simp only [map_sub, AlgebraTensorModule.lTensor_tmul,
            DistribSMul.toLinearMap_apply, smul_comm s r b]
      map_one' := by
        refine Submodule.linearMap_qext _ (AlgebraTensorModule.ext fun a b => ?_)
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
          Submodule.mapQ_apply, AlgebraTensorModule.lTensor_tmul,
          DistribSMul.toLinearMap_apply, one_smul, Module.End.one_apply]
      map_mul' := fun r s => by
        refine Submodule.linearMap_qext _ (AlgebraTensorModule.ext fun a b => ?_)
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
          Submodule.mapQ_apply, AlgebraTensorModule.lTensor_tmul,
          DistribSMul.toLinearMap_apply, mul_smul, Module.End.mul_apply]
      map_zero' := by
        refine Submodule.linearMap_qext _ (AlgebraTensorModule.ext fun a b => ?_)
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
          Submodule.mapQ_apply, AlgebraTensorModule.lTensor_tmul,
          DistribSMul.toLinearMap_apply, zero_smul, tmul_zero,
          Submodule.Quotient.mk_zero, LinearMap.zero_apply]
      map_add' := fun r s => by
        refine Submodule.linearMap_qext _ (AlgebraTensorModule.ext fun a b => ?_)
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
          Submodule.mapQ_apply, AlgebraTensorModule.lTensor_tmul,
          DistribSMul.toLinearMap_apply, add_smul, tmul_add,
          Submodule.Quotient.mk_add, LinearMap.add_apply] }

/-- The right `𝔘`-action on `A ∗ B` is `K`-compatible, `(c • r) • x = c • (r • x)`, so `A ∗ B` is
again an admissible input of `Convolution` and iterated convolutions `(A ∗ B) ∗ C` are defined.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.4, unnumbered (p. 6).
Catalogue: rt-con-tensor-product-harish-chandra-bimodules. -/
instance : IsScalarTower K 𝔘ᵐᵒᵖ (Convolution K L A B) := by
  refine ⟨fun c r x => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [Submodule.Quotient.mk_zero, smul_zero]
    | tmul a b =>
      change Submodule.Quotient.mk (a ⊗ₜ[K] ((c • r) • b)) = c • Submodule.Quotient.mk _
      rw [smul_assoc, tmul_smul]
      rfl
    | add x y hx hy =>
      simp only [Submodule.Quotient.mk_add, smul_add] at hx hy ⊢
      rw [hx, hy]

/-- The left and right actions on `A ∗ B` commute: `A ∗ B` is a `𝔘`-bimodule.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.4, unnumbered (p. 6).
Catalogue: rt-con-tensor-product-harish-chandra-bimodules. -/
instance : SMulCommClass 𝔘 𝔘ᵐᵒᵖ (Convolution K L A B) :=
  ⟨fun u _ x => Eq.symm (LinearMap.map_smul _ u x)⟩

/-- The *generalized central character summand* `Γ_χ(M)`: the vectors on which every central
`z ∈ Z(𝔘)` acts with generalized eigenvalue `χ z`; the summand `Γ_λ̂` is `χ = χ_λ`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §3.1, unnumbered (p. 8).
Catalogue: rt-con-stabilizer-w-functor. -/
def genCentralCharSpace (χ : Subalgebra.center K 𝔘 →ₐ[K] K) (M : Type w) [AddCommGroup M]
    [Module K M] [Module 𝔘 M] [IsScalarTower K 𝔘 M] : Submodule K M :=
  ⨅ z : Subalgebra.center K 𝔘,
    Module.End.maxGenEigenspace (DistribSMul.toLinearMap K M (z : 𝔘)) (χ z)

/-- The right-hand form of `genCentralCharSpace`: the vectors of a right `𝔘`-module (a
`𝔘ᵐᵒᵖ`-module with `K`-linear action) on which every central `z ∈ Z(𝔘)` acts from the right,
`m ↦ m · z` (the action of `MulOpposite.op z`), with generalized eigenvalue `χ z`.

The source has no symbol for this space. It considers right modules over the completion of the
enveloping algebra at the ideal generated by the maximal ideal `Z_λ` of the centre (p. 6;
pp. 5–6). Read here: on a right module over the completion at `Z_λ` the central `z` acts from
the right with generalized eigenvalue `χ_λ z`, the same character as on the left. The weight
`-λ-2ρ` of the page belongs to the right action rewritten as a left action through
`U_λ̂^opp ≃ U_{-λ-2ρ}^`; this space is stated for the right action itself, so it carries `χ` and
not the character of `-λ-2ρ`. The completed algebra is not formalised: ⸢generalized eigenvalue⸣
(`z - χ z` locally nilpotent) is this library's reading of the source's completion condition,
as in `genCentralCharSpace`; the source does not settle it explicitly.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.3, unnumbered (p. 6).
Catalogue: rt-con-irreducible-harish-chandra-bimodule-v-w-attached-weyl-group-. -/
def genCentralCharSpaceRight (χ : Subalgebra.center K 𝔘 →ₐ[K] K) (M : Type w) [AddCommGroup M]
    [Module K M] [Module 𝔘ᵐᵒᵖ M] [IsScalarTower K 𝔘ᵐᵒᵖ M] : Submodule K M :=
  ⨅ z : Subalgebra.center K 𝔘,
    Module.End.maxGenEigenspace (DistribSMul.toLinearMap K M (MulOpposite.op (z : 𝔘))) (χ z)

/-- The *opposition* (principal anti-)isomorphism `𝔘 → 𝔘ᵐᵒᵖ`, `ι x ↦ op (-ι x)`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §4.3, unnumbered (p. 16).
Catalogue: rt-con-bgg-duality. -/
def principalAntiautomorphism : 𝔘 →ₐ[K] 𝔘ᵐᵒᵖ :=
  lift K
    { toFun := fun y => MulOpposite.op (-ι K y)
      map_add' := fun y z => by simp only [map_add, neg_add, MulOpposite.op_add]
      map_smul' := fun c y => by
        simp only [map_smul, ι_apply, MulOpposite.op_neg, MulOpposite.op_smul, RingHom.id_apply,
          smul_neg]
      map_lie' := fun {y z} => by
        apply MulOpposite.unop_injective
        simp only [LieHom.map_lie, ι_apply, LieRing.of_associative_ring_bracket, neg_sub,
          MulOpposite.op_sub, MulOpposite.op_mul, MulOpposite.unop_sub, MulOpposite.unop_mul,
          MulOpposite.unop_op, MulOpposite.op_neg, mul_neg, neg_mul, neg_neg] }

open CategoryTheory in
/-- The *BGG dual* in degree `i`: the `i`-th cohomology `Ext^i_𝔘(M, 𝔘)` of `RHom_𝔘(M, 𝔘)`, for
`M` in the universe of `𝔘`. It is a right `𝔘`-module through right multiplication on `𝔘`, made a
left module through the opposition isomorphism.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §4.3, unnumbered (p. 16).
Catalogue: rt-con-bgg-duality. -/
abbrev BGGDual (i : ℕ) (M : Type (max u v)) [AddCommGroup M] [Module 𝔘 M] : Type (max u v) :=
  Abelian.Ext (ModuleCat.of 𝔘 M) (ModuleCat.of 𝔘 𝔘) i

variable (i : ℕ) (M : Type (max u v)) [AddCommGroup M] [Module 𝔘 M]

open CategoryTheory Abelian in
/-- The right `𝔘`-module `Ext^i_𝔘(M, 𝔘)`: `e • r` postcomposes `e` with `Ext.mk₀` of the
right multiplication `x ↦ x * r`, an endomorphism of the left module `𝔘`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §4.3, unnumbered (p. 16). Catalogue: rt-con-bgg-duality. -/
noncomputable local instance BGGDual.moduleMulOpposite : Module 𝔘ᵐᵒᵖ (BGGDual K L i M) where
  smul r e := e.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.toSpanSingleton 𝔘 𝔘 r.unop)))
    (add_zero i)
  one_smul e := by
    have h : ModuleCat.ofHom (LinearMap.toSpanSingleton 𝔘 𝔘 (1 : 𝔘ᵐᵒᵖ).unop) =
        𝟙 (ModuleCat.of 𝔘 𝔘) := by
      ext
      simp only [MulOpposite.unop_one, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply,
        smul_eq_mul, mul_one, ModuleCat.hom_id, LinearMap.id_coe, id_eq]
    change e.comp _ _ = e
    rw [h, Ext.comp_mk₀_id]
  mul_smul r s e := by
    have h : ModuleCat.ofHom (LinearMap.toSpanSingleton 𝔘 𝔘 (r * s).unop) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton 𝔘 𝔘 s.unop) ≫
          ModuleCat.ofHom (LinearMap.toSpanSingleton 𝔘 𝔘 r.unop) := by
      ext
      simp only [MulOpposite.unop_mul, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply,
        smul_eq_mul, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, mul_assoc]
    change e.comp _ _ = (e.comp _ _).comp _ _
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h]
  smul_zero r := Ext.zero_comp _ _ _ _ _
  smul_add r e f := Ext.add_comp _ _ _ _
  add_smul r s e := by
    have h : ModuleCat.ofHom (LinearMap.toSpanSingleton 𝔘 𝔘 (r + s).unop) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton 𝔘 𝔘 r.unop) +
          ModuleCat.ofHom (LinearMap.toSpanSingleton 𝔘 𝔘 s.unop) := by
      ext
      simp only [MulOpposite.unop_add, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply,
        smul_eq_mul, mul_add, ModuleCat.hom_add, LinearMap.add_apply]
    change e.comp _ _ = e.comp _ _ + e.comp _ _
    rw [h, Ext.mk₀_add, Ext.comp_add]
  zero_smul e := by
    have h : ModuleCat.ofHom (LinearMap.toSpanSingleton 𝔘 𝔘 (0 : 𝔘ᵐᵒᵖ).unop) = 0 := by
      ext
      simp only [MulOpposite.unop_zero, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply,
        smul_eq_mul, mul_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
    change e.comp _ _ = 0
    rw [h, Ext.mk₀_zero, Ext.comp_zero]

/-- The left `𝔘`-module `Ext^i_𝔘(M, 𝔘)` via `principalAntiautomorphism`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §4.3, unnumbered (p. 16). Catalogue: rt-con-bgg-duality. -/
noncomputable local instance BGGDual.module : Module 𝔘 (BGGDual K L i M) :=
  Module.compHom _ (principalAntiautomorphism K L).toRingHom

/-- The order filtration `𝔘_n = (K + ι 𝔤)^n` of `𝔘(𝔤)`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §4.3, unnumbered (p. 17).
Catalogue: rt-def-associated-variety. -/
def orderFiltration (n : ℕ) : Submodule K 𝔘 := (1 ⊔ LinearMap.range (ι K (L := L)).toLinearMap) ^ n

/-- The *associated variety* `V(M) ⊆ 𝔤*`: the union over finite `s ⊆ M` generating a nonzero
submodule of the zero sets of the annihilator of `gr M` for the good filtration `𝔘_n • s`; a
homogeneous `Σ cᵢ xᵢ^(e+1)` of `S(𝔤)` annihilates `gr M` iff its lift lowers the filtration by one.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §4.3, unnumbered (recalled, cf. [16]) (p. 17). Over a field of
characteristic zero, where the powers `x^(e+1)` span the degree-`(e+1)` part of `S(𝔤)`.
Catalogue: rt-def-associated-variety. -/
def associatedVariety [CharZero K] (M : Type w) [AddCommGroup M] [Module 𝔘 M] [Module K M]
    [IsScalarTower K 𝔘 M] : Set (Module.Dual K L) :=
  {ξ | ∃ s : Finset M, (∃ m ∈ s, m ≠ 0) ∧ ∀ (e k : ℕ) (y : Fin k → L) (c : Fin k → K),
    (∀ n, ∀ m ∈ Submodule.span K (Set.image2 (· • ·) (orderFiltration K L n : Set 𝔘) (s : Set M)),
      (∑ i, c i • ι K (y i) ^ (e + 1)) • m ∈
        Submodule.span K (Set.image2 (· • ·) (orderFiltration K L (n + e) : Set 𝔘) (s : Set M))) →
    ∑ i, c i * ξ (y i) ^ (e + 1) = 0}

/-- A family `(V_i)` of *irreducible Harish-Chandra bimodules* with generalized central character
`χ` on both sides (for `V_w^λ`, `i = w ∈ W_ζ` and `χ = χ_λ`): bimodules with their laws, both
actions `K`-linear, Harish-Chandra, in `Γ_χ` for the left action (`genCentralCharSpace`) and for
the right action (`genCentralCharSpaceRight`), nonzero, without proper nonzero sub-bimodules.
Nothing ties `V_i` to `w`, `λ` or `IC_w`.

In the source, `V_w^λ` is an irreducible Harish-Chandra bimodule (p. 14), an object of the
category of p. 6: bimodules over the completion of `U` at the ideal generated by the maximal
ideal `Z_λ` of the centre `Z(U)` (pp. 5–6).

How the structure differs from the source:
* The source's `𝔤` is the Lie algebra of an almost simple complex algebraic group and `λ` a
  dominant regular rational weight (p. 5). Here `K` is any field, `L` any Lie algebra over it and
  `χ` any character of the centre.
* ⸢Bimodule over U_λ̂⸣ is read as: both actions are `K`-linear (`tower`, `towerRight`) and every
  central `z` acts with generalized eigenvalue `χ z` from the left (`hasCentralChar`) and from the
  right (`hasCentralCharRight`). The completed algebra is not formalised; ⸢generalized eigenvalue⸣
  is this library's reading of the source's completion condition, which the source does not
  settle explicitly.
* The page's second weight `-λ-2ρ` is that of the right action rewritten as a left action through
  `U_λ̂^opp ≃ U_{-λ-2ρ}^` (p. 6). Here the right action is the `𝔘ᵐᵒᵖ`-module structure itself, on
  which `z` acts through `MulOpposite.op z`; the character asked of it is the same `χ`.
* The source's `V_w^λ` is an isomorphism class, fixed by `V_w^λ ≃ RΓ(IC_w)`; the structure is a
  family of bimodules indexed by any type `I`, and that isomorphism is not formalised.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §4.1, unnumbered (p. 14).
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.3, unnumbered (p. 6).
Catalogue: rt-con-irreducible-harish-chandra-bimodule-v-w-attached-weyl-group-. -/
structure IrreducibleHarishChandraFamily (χ : Subalgebra.center K 𝔘 →ₐ[K] K) (I : Type x) where
  /-- The bimodule `V_i`. -/
  V : I → Type w
  /-- The additive group of `V_i`. -/
  [addCommGroup : ∀ i, AddCommGroup (V i)]
  /-- The `K`-vector space `V_i`. -/
  [module : ∀ i, Module K (V i)]
  /-- The left `𝔘`-action on `V_i`. -/
  [moduleLeft : ∀ i, Module 𝔘 (V i)]
  /-- The right `𝔘`-action on `V_i`, as a `𝔘ᵐᵒᵖ`-module. -/
  [moduleRight : ∀ i, Module 𝔘ᵐᵒᵖ (V i)]
  /-- The left action is `K`-linear. -/
  [tower : ∀ i, IsScalarTower K 𝔘 (V i)]
  /-- The right action is `K`-linear. -/
  [towerRight : ∀ i, IsScalarTower K 𝔘ᵐᵒᵖ (V i)]
  /-- The left and right actions commute. -/
  [commutes : ∀ i, SMulCommClass 𝔘 𝔘ᵐᵒᵖ (V i)]
  /-- Each `V_i` is a Harish-Chandra bimodule. -/
  isHarishChandra : ∀ i, IsHarishChandraBimodule K L (V i)
  /-- The centre acts on each `V_i` from the left with generalized central character `χ`. -/
  hasCentralChar : ∀ i, genCentralCharSpace K L χ (V i) = ⊤
  /-- The centre acts on each `V_i` from the right with generalized central character `χ`. -/
  hasCentralCharRight : ∀ i, genCentralCharSpaceRight K L χ (V i) = ⊤
  /-- Each `V_i` is nonzero. -/
  nontrivial : ∀ i, Nontrivial (V i)
  /-- Each `V_i` has no sub-bimodule other than `0` and `V_i`. -/
  simple : ∀ i (N : Submodule K (V i)), (∀ r : 𝔘, ∀ m ∈ N, r • m ∈ N) →
    (∀ r : 𝔘ᵐᵒᵖ, ∀ m ∈ N, r • m ∈ N) → N = ⊥ ∨ N = ⊤

attribute [instance] IrreducibleHarishChandraFamily.addCommGroup
  IrreducibleHarishChandraFamily.module IrreducibleHarishChandraFamily.moduleLeft
  IrreducibleHarishChandraFamily.moduleRight IrreducibleHarishChandraFamily.tower
  IrreducibleHarishChandraFamily.towerRight IrreducibleHarishChandraFamily.commutes

end UniversalEnvelopingAlgebra

/-- The *stabilizer `W_ζ` of the coset `μ + Λ`* in `V ⧸ Λ` (for `Λ` stable under `W`):
`{w | w • μ - μ ∈ Λ}`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §3.1, unnumbered (p. 8).
Catalogue: rt-con-stabilizer-w-functor. -/
def MulAction.cosetStabilizer (W : Type u) [Group W] {V : Type v} [AddCommGroup V]
    [DistribMulAction W V] (Λ : AddSubgroup V) (hΛ : ∀ w : W, ∀ v ∈ Λ, w • v ∈ Λ) (μ : V) :
    Subgroup W where
  carrier := {w | w • μ - μ ∈ Λ}
  one_mem' := by simp only [Set.mem_ofPred_eq, one_smul, sub_self, AddSubgroup.zero_mem]
  mul_mem' {a b} ha hb := by
    have := Λ.add_mem (hΛ a _ hb) ha
    rwa [smul_sub, ← mul_smul, sub_add_sub_cancel] at this
  inv_mem' {a} ha := by
    have := Λ.neg_mem (hΛ a⁻¹ _ ha)
    rwa [smul_sub, inv_smul_smul, neg_sub] at this

namespace LieModule
variable {K : Type u} [Field K] {H : Type v} [LieRing H] [LieAlgebra K H]
  (M : Type w) [AddCommGroup M] [Module K M]

/-- `Γ_{-λ-2ρ}`: the summand of (global sections) `M` on which `𝔥` (`ℂ[𝔱*]`) acts with
generalized eigenvalue `-λ - 2ρ`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §4.2, unnumbered (p. 15).
Catalogue: rt-con-generalized-eigenvalue-summand-global-sections. -/
def genWeightSpaceRhoShift [LieRing.IsNilpotent H] [LieRingModule H M] [LieModule K H M]
    (ρ μ : Module.Dual K H) : LieSubmodule K H M :=
  genWeightSpace M ⇑(-μ - 2 • ρ)

/-- `Γ^{μ̂,ν̂}`: the summand on which `𝔥 × 𝔥` (`ℂ[𝔱*] ⊗ ℂ[𝔱*]`) acts with generalized
eigenvalue `(μ, ν)`.

See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.3, unnumbered (p. 6).
Catalogue: rt-con-generalized-eigenvalue-summand-functor-localization-equivale. -/
def biGenWeightSpace [LieRing.IsNilpotent (H × H)] [LieRingModule (H × H) M]
    [LieModule K (H × H) M] (μ ν : Module.Dual K H) : LieSubmodule K (H × H) M :=
  genWeightSpace M fun p => μ p.1 + ν p.2
end LieModule
