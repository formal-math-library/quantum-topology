/-
Tests for the positive, negative and Cartan parts of a quantum group.
-/
import Mathlib
import Canon.Lemmas.QuantumGroup.CartanDatum
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.Sl2WeylParts
import Canon.QuantumGroup.Triangular

/-!
# Tests for `Uq.negPart`, `Uq.cartanPart`, `Uq.posPart`

* Each part contains its generators and is the least subalgebra that does.
* The Cartan part is commutative and is the linear span of the `K μ`; the three parts together
  generate the quantum group.
* In every rank, the sign characters show that `K μ` is in neither the positive nor the negative
  part when some additive function is odd on `μ`; for the root lattice this covers every `K_i`.
* In every rank, for every field and every `q`: the `K μ` are a basis of the Cartan part, two
  different parts meet in the scalars only, and `K μ` is in the positive or in the negative part
  only for `μ = 0`.
* In rank one, the Weyl module of dimension three separates the three parts: no `F i` and no
  `K μ` with `q ^ (α | μ) ≠ 1` is in the positive part, and likewise for the other two.
* Quantum `𝔰𝔩₂` over `ℚ(v)` with torus the weight lattice.
-/

namespace QuantumGroup

namespace Uq

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- Every `E i` lies in the positive part. -/
theorem E_mem_posPart (i : I) : E k q R i ∈ posPart k q R :=
  Algebra.subset_adjoin ⟨i, rfl⟩

/-- Every `F i` lies in the negative part. -/
theorem F_mem_negPart (i : I) : F k q R i ∈ negPart k q R :=
  Algebra.subset_adjoin ⟨i, rfl⟩

/-- Every `K μ` lies in the Cartan part. -/
theorem K_mem_cartanPart (μ : Λ) : K k q R μ ∈ cartanPart k q R :=
  Algebra.subset_adjoin ⟨μ, rfl⟩

/-- The positive part is the least subalgebra containing every `E i`. -/
theorem posPart_le_iff (S : Subalgebra k (Uq k q R)) :
    posPart k q R ≤ S ↔ ∀ i, E k q R i ∈ S :=
  Algebra.adjoin_le_iff.trans Set.range_subset_iff

/-- The negative part is the least subalgebra containing every `F i`. -/
theorem negPart_le_iff (S : Subalgebra k (Uq k q R)) :
    negPart k q R ≤ S ↔ ∀ i, F k q R i ∈ S :=
  Algebra.adjoin_le_iff.trans Set.range_subset_iff

/-- The Cartan part is the least subalgebra containing every `K μ`. -/
theorem cartanPart_le_iff (S : Subalgebra k (Uq k q R)) :
    cartanPart k q R ≤ S ↔ ∀ μ, K k q R μ ∈ S :=
  Algebra.adjoin_le_iff.trans Set.range_subset_iff

/-- The Cartan part is the linear span of the `K μ`: these are closed under products. -/
theorem cartanPart_toSubmodule :
    Subalgebra.toSubmodule (cartanPart k q R) = Submodule.span k (Set.range (K k q R)) := by
  have hcl : (Submonoid.closure (Set.range (K k q R)) : Set (Uq k q R)) =
      Set.range (K k q R) :=
    congrArg SetLike.coe (Submonoid.closure_eq
      { carrier := Set.range (K k q R)
        one_mem' := ⟨0, K_zero⟩
        mul_mem' := by
          rintro _ _ ⟨μ, rfl⟩ ⟨ν, rfl⟩
          exact ⟨μ + ν, (K_mul_K μ ν).symm⟩ })
  rw [cartanPart, Algebra.adjoin_eq_span, hcl]

/-- The Cartan part is commutative. -/
theorem mul_comm_of_mem_cartanPart {x y : Uq k q R} (hx : x ∈ cartanPart k q R)
    (hy : y ∈ cartanPart k q R) : x * y = y * x := by
  have hc := Algebra.isMulCommutative_adjoin k (s := Set.range (K k q R)) (by
    rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩
    exact K_comm μ ν)
  exact congrArg Subtype.val
    (hc.is_comm.comm (⟨x, hx⟩ : Algebra.adjoin k (Set.range (K k q R))) ⟨y, hy⟩)

/-- The three parts together generate the quantum group. -/
theorem negPart_sup_cartanPart_sup_posPart :
    negPart k q R ⊔ cartanPart k q R ⊔ posPart k q R = ⊤ := by
  rw [negPart, cartanPart, posPart, ← Algebra.adjoin_union, ← Algebra.adjoin_union,
    ← adjoin_generators (k := k) (q := q) (R := R)]
  congr 1
  ext x
  simp only [Set.mem_union]
  tauto

/-- In every rank and at every `q`: if some additive function on the lattice is odd on `μ`, then
`K μ` is not in the positive part (the characteristic being different from two). -/
theorem K_notMem_posPart_of_odd (h2 : (2 : k) ≠ 0) (s : Λ →+ ℤ) (μ : Λ) (hs : Odd (s μ)) :
    K k q R μ ∉ posPart k q R := by
  intro hmem
  have hle : posPart k q R ≤ (signHom q R s).equalizer (trivialHom q R) :=
    AlgHom.adjoin_le_equalizer _ _ (by rintro _ ⟨i, rfl⟩; simp)
  have h1 : signHom q R s (K k q R μ) = trivialHom q R (K k q R μ) := hle hmem
  rw [signHom_K, trivialHom_K, hs.neg_one_zpow] at h1
  apply h2
  have h3 : (-1 : k) = 1 := by simpa using h1
  linear_combination -h3

/-- In every rank and at every `q`: if some additive function on the lattice is odd on `μ`, then
`K μ` is not in the negative part (the characteristic being different from two). -/
theorem K_notMem_negPart_of_odd (h2 : (2 : k) ≠ 0) (s : Λ →+ ℤ) (μ : Λ) (hs : Odd (s μ)) :
    K k q R μ ∉ negPart k q R := by
  intro hmem
  have hle : negPart k q R ≤ (signHom q R s).equalizer (trivialHom q R) :=
    AlgHom.adjoin_le_equalizer _ _ (by rintro _ ⟨i, rfl⟩; simp)
  have h1 : signHom q R s (K k q R μ) = trivialHom q R (K k q R μ) := hle hmem
  rw [signHom_K, trivialHom_K, hs.neg_one_zpow] at h1
  apply h2
  have h3 : (-1 : k) = 1 := by simpa using h1
  linear_combination -h3

/-- For the root lattice, in every rank and at every `q`, no `K_i` is in the positive part or in
the negative part (the characteristic being different from two). -/
theorem K_single_notMem_posPart_rootLattice (h2 : (2 : k) ≠ 0) (C : CartanDatum I) (i : I) :
    K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ∉ posPart k q (RootDatum.rootLattice C) ∧
    K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ∉
      negPart k q (RootDatum.rootLattice C) := by
  have hs : Odd (Finsupp.applyAddHom (M := ℤ) i (Finsupp.single i 1)) := by simp
  exact ⟨K_notMem_posPart_of_odd k q _ h2 _ _ hs, K_notMem_negPart_of_odd k q _ h2 _ _ hs⟩

/-- In every rank, for every field and every `q`, the `K μ` are a basis of the Cartan part: it
is the group algebra of the lattice `Λ`. -/
theorem exists_basis_cartanPart :
    ∃ b : Module.Basis Λ k (cartanPart k q R), ∀ μ, (b μ : Uq k q R) = K k q R μ := by
  refine ⟨(Module.Basis.span (linearIndependent_K k q R)).map
    (LinearEquiv.ofEq _ _ (cartanPart_toSubmodule k q R).symm), fun μ => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]

/-- In every rank, for every field and every `q`, the negative and the Cartan part meet in the
scalars only. -/
theorem negPart_inf_cartanPart : negPart k q R ⊓ cartanPart k q R = ⊥ :=
  (adjoin_inf_adjoin_eq_bot k q R).1

/-- In every rank, for every field and every `q`, the negative and the positive part meet in the
scalars only. -/
theorem negPart_inf_posPart : negPart k q R ⊓ posPart k q R = ⊥ :=
  (adjoin_inf_adjoin_eq_bot k q R).2.1

/-- In every rank, for every field and every `q`, the Cartan and the positive part meet in the
scalars only. -/
theorem cartanPart_inf_posPart : cartanPart k q R ⊓ posPart k q R = ⊥ :=
  (adjoin_inf_adjoin_eq_bot k q R).2.2

/-- In every rank, for every field and every `q`: `K μ` is in the positive part only for
`μ = 0`, where it is the unit. -/
theorem K_mem_posPart_iff (μ : Λ) : K k q R μ ∈ posPart k q R ↔ μ = 0 := by
  refine ⟨fun h => by_contra fun hμ => K_notMem_adjoin_E k q R hμ h, ?_⟩
  rintro rfl
  rw [K_zero]
  exact one_mem _

/-- In every rank, for every field and every `q`: `K μ` is in the negative part only for
`μ = 0`, where it is the unit. -/
theorem K_mem_negPart_iff (μ : Λ) : K k q R μ ∈ negPart k q R ↔ μ = 0 := by
  refine ⟨fun h => by_contra fun hμ => K_notMem_adjoin_F k q R hμ h, ?_⟩
  rintro rfl
  rw [K_zero]
  exact one_mem _

end General

section RankOne

variable {I : Type*} [Unique I] {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- In rank one with `q_i ^ 2 ≠ 1`, no `F i` is in the positive part. -/
theorem F_notMem_posPart (hq : (q ^ C.d default) ^ 2 ≠ 1) (i : I) : F k q R i ∉ posPart k q R :=
  Sl2Weyl.F_notMem_adjoin_E q R (Sl2Weyl.val_sub_val_inv_ne_zero_of_sq_ne_one _ hq) i

/-- In rank one with `q_i ^ 2 ≠ 1`, the element `K μ` is not in the positive part as soon as
`q ^ (α | μ) ≠ 1`. -/
theorem K_notMem_posPart (hq : (q ^ C.d default) ^ 2 ≠ 1) (μ : Λ)
    (hμ : q ^ R.pairing default μ ≠ 1) : K k q R μ ∉ posPart k q R :=
  Sl2Weyl.K_notMem_adjoin_E q R (Sl2Weyl.val_sub_val_inv_ne_zero_of_sq_ne_one _ hq) μ hμ

/-- In rank one with `q_i ^ 2 ≠ 1`, no `E i` is in the negative part. -/
theorem E_notMem_negPart (hq : (q ^ C.d default) ^ 2 ≠ 1) (i : I) : E k q R i ∉ negPart k q R :=
  Sl2Weyl.E_notMem_adjoin_F q R (Sl2Weyl.val_sub_val_inv_ne_zero_of_sq_ne_one _ hq) i

/-- In rank one with `q_i ^ 2 ≠ 1`, the element `K μ` is not in the negative part as soon as
`q ^ (α | μ) ≠ 1`. -/
theorem K_notMem_negPart (hq : (q ^ C.d default) ^ 2 ≠ 1) (μ : Λ)
    (hμ : q ^ R.pairing default μ ≠ 1) : K k q R μ ∉ negPart k q R :=
  Sl2Weyl.K_notMem_adjoin_F q R (Sl2Weyl.val_sub_val_inv_ne_zero_of_sq_ne_one _ hq) μ hμ

/-- In rank one with `q_i ^ 2 ≠ 1`, no `E i` is in the Cartan part. -/
theorem E_notMem_cartanPart (hq : (q ^ C.d default) ^ 2 ≠ 1) (i : I) :
    E k q R i ∉ cartanPart k q R :=
  Sl2Weyl.E_notMem_adjoin_K q R (Sl2Weyl.val_sub_val_inv_ne_zero_of_sq_ne_one _ hq) i

/-- In rank one with `q_i ^ 2 ≠ 1`, no `F i` is in the Cartan part. -/
theorem F_notMem_cartanPart (hq : (q ^ C.d default) ^ 2 ≠ 1) (i : I) :
    F k q R i ∉ cartanPart k q R :=
  Sl2Weyl.F_notMem_adjoin_K q R (Sl2Weyl.val_sub_val_inv_ne_zero_of_sq_ne_one _ hq) i

end RankOne

section Example

/-- Over `ℚ(v)`, in type `A₁`, the square of `v ^ d` is not `1`. -/
theorem ratFuncX_pow_d_sq_ne_one :
    ((Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) ^
      (CartanDatum.typeA 1).d default) ^ 2 ≠ 1 := by
  intro h
  have h1 : (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) ^ (2 : ℤ) = 1 := by
    rw [← h]
    simp [CartanDatum.typeA, CartanDatum.ofSymm]
  exact absurd (ratFuncX_zpow_eq_one 2 h1) (by norm_num)

/-- Quantum `𝔰𝔩₂` over `ℚ(v)` with torus the weight lattice: the element `K ω` of the
fundamental weight `ω`, which is in the Cartan part, is in neither the positive nor the negative
part. -/
theorem parts_sl2 :
    K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LatticeDatum.weightLattice (CartanDatum.typeA 1)) (fun _ => 1) ∉
      posPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LatticeDatum.weightLattice (CartanDatum.typeA 1)) ∧
    K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LatticeDatum.weightLattice (CartanDatum.typeA 1)) (fun _ => 1) ∉
      negPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LatticeDatum.weightLattice (CartanDatum.typeA 1)) := by
  have hμ : (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) ^
      (LatticeDatum.weightLattice (CartanDatum.typeA 1)).pairing default (fun _ => 1) ≠ 1 := by
    intro h
    have h1 : (LatticeDatum.weightLattice (CartanDatum.typeA 1)).pairing default (fun _ => 1) = 0 :=
      ratFuncX_zpow_eq_one _ h
    simp [LatticeDatum.weightLattice, CartanDatum.typeA, CartanDatum.ofSymm] at h1
  exact ⟨K_notMem_posPart _ _ ratFuncX_pow_d_sq_ne_one _ hμ,
    K_notMem_negPart _ _ ratFuncX_pow_d_sq_ne_one _ hμ⟩

/-- Quantum `𝔰𝔩₂` over `ℚ(v)` with torus the weight lattice: the generators `E` and `F` lie in
exactly one part each: `E` in neither the negative nor the Cartan part, `F` in neither the
positive nor the Cartan part. -/
theorem parts_sl2_generators :
    E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LatticeDatum.weightLattice (CartanDatum.typeA 1)) 0 ∉
      negPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LatticeDatum.weightLattice (CartanDatum.typeA 1)) ∧
    E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LatticeDatum.weightLattice (CartanDatum.typeA 1)) 0 ∉
      cartanPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LatticeDatum.weightLattice (CartanDatum.typeA 1)) ∧
    F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LatticeDatum.weightLattice (CartanDatum.typeA 1)) 0 ∉
      posPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LatticeDatum.weightLattice (CartanDatum.typeA 1)) ∧
    F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LatticeDatum.weightLattice (CartanDatum.typeA 1)) 0 ∉
      cartanPart (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (LatticeDatum.weightLattice (CartanDatum.typeA 1)) :=
  ⟨E_notMem_negPart _ _ ratFuncX_pow_d_sq_ne_one 0,
    E_notMem_cartanPart _ _ ratFuncX_pow_d_sq_ne_one 0,
    F_notMem_posPart _ _ ratFuncX_pow_d_sq_ne_one 0,
    F_notMem_cartanPart _ _ ratFuncX_pow_d_sq_ne_one 0⟩

end Example

end Uq

end QuantumGroup
