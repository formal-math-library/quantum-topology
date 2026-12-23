import Canon.Other.Proofs.QuantumGroup.RootDatum
import Canon.Other.Proofs.QuantumGroup.Serre
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Weight representations of a root datum at a parameter

For a root datum with lattice `X` and a unit `q` of a commutative ring `S`, a weight
representation is a free `S`-module of finite rank graded by `X`, with operators `E i` and `F i`
that shift the weight by the simple roots and satisfy the relations of the quantum group on
vectors of a given weight, where `K i` is the scalar `q_i ^ ⟨h_i, μ⟩`. At `q = 1` these are the
representations of the Lie algebra of the root datum with integral weights; at a generic `q` they
are the modules of type 1 of the quantum group.

## Main definitions

* `Canon.WeightRepresentation R q`: a weight representation.
* `Canon.WeightRepresentation.K`: the action of `K i`.
-/

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X]

/-- A weight representation of the root datum `R` at the unit `q` of `S`: a free `S`-module of
finite rank which is the direct sum of weight spaces indexed by the lattice, with operators
`E i`, `F i` carrying weight `μ` to `μ ± α_i`, whose commutator on weight `μ` is
`δ_ij [⟨h_i, μ⟩]` at `q_i = q ^ d i`, and which satisfy the quantum Serre relations.


-/
structure WeightRepresentation (R : RootDatum D X) {S : Type u} [CommRing S] (q : Sˣ) where
  /-- The underlying module. -/
  space : Type u
  [addCommGroup : AddCommGroup space]
  [module : Module S space]
  [free : Module.Free S space]
  [finite : Module.Finite S space]
  /-- The weight spaces. -/
  weightSpace : X → Submodule S space
  weightSpace_indep : iSupIndep weightSpace
  iSup_weightSpace : ⨆ μ, weightSpace μ = ⊤
  /-- The raising operators. -/
  E : I → Module.End S space
  /-- The lowering operators. -/
  F : I → Module.End S space
  E_mem : ∀ i μ, ∀ v ∈ weightSpace μ, E i v ∈ weightSpace (μ + R.root i)
  F_mem : ∀ i μ, ∀ v ∈ weightSpace μ, F i v ∈ weightSpace (μ - R.root i)
  E_F_self : ∀ i μ, ∀ v ∈ weightSpace μ,
    E i (F i v) - F i (E i v) = qInt (q ^ D.d i) (R.coroot i μ) • v
  E_F_ne : ∀ i j, i ≠ j → E i * F j = F j * E i
  serre_E : ∀ i j, i ≠ j → D.quantumSerre q E i j = 0
  serre_F : ∀ i j, i ≠ j → D.quantumSerre q F i j = 0

namespace WeightRepresentation

variable {R : RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ}

instance (V : WeightRepresentation R q) : AddCommGroup V.space := V.addCommGroup

instance (V : WeightRepresentation R q) : Module S V.space := V.module

instance (V : WeightRepresentation R q) : Module.Free S V.space := V.free

instance (V : WeightRepresentation R q) : Module.Finite S V.space := V.finite

section Operators

variable (V : WeightRepresentation R q) {M : Type*} [AddCommGroup M] [Module S M]

/-- Linear maps that agree on weight vectors are equal. -/
theorem ext_weight {f g : V.space →ₗ[S] M}
    (h : ∀ μ, ∀ v ∈ V.weightSpace μ, f v = g v) : f = g := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ μ, V.weightSpace μ := V.iSup_weightSpace.symm ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem μ x hx => exact h μ x hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]

theorem exists_weightLift (f : ∀ μ, V.weightSpace μ →ₗ[S] M) :
    ∃ g : V.space →ₗ[S] M, ∀ μ (v : V.weightSpace μ), g v = f μ v := by
  classical
  have h : DirectSum.IsInternal V.weightSpace :=
    DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _ |>.2
      ⟨V.weightSpace_indep, V.iSup_weightSpace⟩
  refine ⟨(DirectSum.toModule S X M f).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V.weightSpace) h).symm.toLinearMap,
    fun μ v => ?_⟩
  have : (LinearEquiv.ofBijective (DirectSum.coeLinearMap V.weightSpace) h).symm v =
      DirectSum.lof S X (fun ν => V.weightSpace ν) μ v :=
    (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of _ _ v).symm
  simp [this]

/-- The map that is `f μ` on the weight space of `μ`. -/
def weightLift (f : ∀ μ, V.weightSpace μ →ₗ[S] M) : V.space →ₗ[S] M :=
  (V.exists_weightLift f).choose

theorem weightLift_apply (f : ∀ μ, V.weightSpace μ →ₗ[S] M) {μ : X} {v : V.space}
    (hv : v ∈ V.weightSpace μ) : V.weightLift f v = f μ ⟨v, hv⟩ :=
  (V.exists_weightLift f).choose_spec μ ⟨v, hv⟩

/-- The operator which is the scalar `c μ` on the weight space of `μ`. -/
def weightScalar (c : X → S) : Module.End S V.space :=
  V.weightLift fun μ => c μ • (V.weightSpace μ).subtype

theorem weightScalar_apply (c : X → S) {μ : X} {v : V.space} (hv : v ∈ V.weightSpace μ) :
    V.weightScalar c v = c μ • v := by
  rw [weightScalar, V.weightLift_apply _ hv]
  rfl

variable (R q) in
/-- The scalar `q_i ^ ⟨h_i, μ⟩` by which `K i` acts on the weight `μ`. -/
def KValue (i : I) (μ : X) : Sˣ := (q ^ D.d i) ^ R.coroot i μ

theorem KValue_add (i : I) (μ ν : X) : KValue R q i (μ + ν) = KValue R q i μ * KValue R q i ν := by
  rw [KValue, map_add, zpow_add]
  rfl

theorem KValue_root (i j : I) : KValue R q i (R.root j) = (q ^ D.d i) ^ D.a i j := by
  rw [KValue, R.coroot_root]

theorem KValue_symm (i j : I) : (q ^ D.d i) ^ D.a i j = (q ^ D.d j) ^ D.a j i := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, D.symmetrizable i j]

theorem KValue_neg (i : I) (μ : X) : KValue R q i (-μ) = (KValue R q i μ)⁻¹ := by
  rw [KValue, map_neg, zpow_neg]
  rfl

theorem KValue_zero (i : I) : KValue R q i 0 = 1 := by simp [KValue]

/-- The action of `K i`. -/
def K (i : I) : Module.End S V.space := V.weightScalar fun μ => (KValue R q i μ : S)

/-- The action of `K i⁻¹`. -/
def Kinv (i : I) : Module.End S V.space :=
  V.weightScalar fun μ => (((KValue R q i μ)⁻¹ : Sˣ) : S)

theorem K_apply (i : I) {μ : X} {v : V.space} (hv : v ∈ V.weightSpace μ) :
    V.K i v = (KValue R q i μ : S) • v :=
  V.weightScalar_apply _ hv

theorem Kinv_apply (i : I) {μ : X} {v : V.space} (hv : v ∈ V.weightSpace μ) :
    V.Kinv i v = (((KValue R q i μ)⁻¹ : Sˣ) : S) • v :=
  V.weightScalar_apply _ hv

theorem K_mul_E (i j : I) :
    V.K i * V.E j = (((q ^ D.d i) ^ D.a i j : Sˣ) : S) • (V.E j * V.K i) :=
  V.ext_weight fun μ v hv => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, V.K_apply i hv, map_smul,
      V.K_apply i (V.E_mem j μ v hv), smul_smul, KValue_add, KValue_root, Units.val_mul, mul_comm]

theorem Kinv_mul_F (i j : I) :
    V.Kinv i * V.F j = (((q ^ D.d i) ^ D.a i j : Sˣ) : S) • (V.F j * V.Kinv i) :=
  V.ext_weight fun μ v hv => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, V.Kinv_apply i hv, map_smul,
      V.Kinv_apply i (V.F_mem j μ v hv), smul_smul]
    rw [sub_eq_add_neg, KValue_add, ← Units.val_mul, mul_inv_rev, KValue, map_neg, R.coroot_root,
      zpow_neg, inv_inv]

theorem K_comm (i j : I) : V.K i * V.K j = V.K j * V.K i :=
  V.ext_weight fun μ v hv => by
    simp [Module.End.mul_apply, V.K_apply i hv, V.K_apply j hv, smul_smul, mul_comm]

theorem Kinv_comm (i j : I) : V.Kinv i * V.Kinv j = V.Kinv j * V.Kinv i :=
  V.ext_weight fun μ v hv => by
    simp [Module.End.mul_apply, V.Kinv_apply i hv, V.Kinv_apply j hv, smul_smul, mul_comm]

end Operators

end WeightRepresentation

end Canon

end
