import Canon.RepresentationTheory.QuantumGroup.HabiroLe.GradingGroup
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

open scoped commutatorElement
open Set QuantumGroup QuantumGroup.GradingGroup

noncomputable section

namespace QuantumGroup.GradingGroupSanity

/-- The group algebra `ℚ[S₃]`, graded by `g ↦ ℚ g`, is an `S₃`-graded algebra. -/
theorem groupGradedAlgebra_groupAlgebra :
    Nonempty (GroupGradedAlgebra fun g : Equiv.Perm (Fin 3) =>
      AddMonoidAlgebra.grade ℚ (Additive.ofMul g)) :=
  ⟨inferInstanceAs (GradedAlgebra (AddMonoidAlgebra.grade ℚ :
    Additive (Equiv.Perm (Fin 3)) →
      Submodule ℚ (AddMonoidAlgebra ℚ (Additive (Equiv.Perm (Fin 3))))))⟩

/-- The constant family `g ↦ ℚ` (which satisfies `1 ∈ 𝒜 1`, `𝒜 g 𝒜 h ⊆ 𝒜 (gh)`) is not a
`ℤ/2`-grading of `ℚ`: the sum is not direct. -/
theorem isEmpty_groupGradedAlgebra_top :
    IsEmpty (GroupGradedAlgebra fun _ : Multiplicative (ZMod 2) => (⊤ : Submodule ℚ ℚ)) := by
  refine ⟨fun h => ?_⟩
  have hi := (DirectSum.Decomposition.isInternal
    (fun _ : Additive (Multiplicative (ZMod 2)) => (⊤ : Submodule ℚ ℚ))).submodule_iSupIndep
  have hd := hi.pairwiseDisjoint (show Additive.ofMul (Multiplicative.ofAdd (0 : ZMod 2)) ≠
    Additive.ofMul (Multiplicative.ofAdd 1) by decide)
  simp [Function.onFun] at hd

variable {ι : Type*} (A : Matrix ι ι ℤ)

/-- A map on generators satisfying the defining relations kills every relator. -/
theorem lift_relations {H : Type*} [Group H] (f : Generator ι → H) (h1 : f .v ^ 2 = 1)
    (h2 : ∀ x, f .v * f x = f x * f .v) (h3 : ∀ i, f (.K i) ^ 2 = 1)
    (h4 : ∀ i j, f (.K i) * f (.K j) = f (.K j) * f (.K i))
    (h5 : ∀ i j, ⁅f (.K i), f (.e j)⁆ = f .v ^ A i j)
    (h6 : ∀ i j, ⁅f (.e i), f (.e j)⁆ = f .v ^ A i j) :
    ∀ r ∈ relations A, FreeGroup.lift f r = 1 := by
  rintro r (((((rfl | ⟨x, rfl⟩) | ⟨i, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) <;>
    simp [map_commutatorElement, FreeGroup.lift_apply_of, commutatorElement_eq_one_iff_mul_comm,
      h1, h2, h3, h4, h5, h6]

theorem mk_relation_eq_one {r : FreeGroup (Generator ι)} (hr : r ∈ relations A) :
    PresentedGroup.mk (relations A) r = 1 :=
  (QuotientGroup.eq_one_iff (N := Subgroup.normalClosure (relations A)) r).2
    (Subgroup.subset_normalClosure hr)

theorem vDot_sq : vDot A ^ 2 = 1 := by
  have := mk_relation_eq_one A (mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
    mem_union_left _ <| mem_union_left _ <| mem_singleton (FreeGroup.of (.v : Generator ι) ^ 2))
  rwa [map_pow] at this

theorem kDot_sq (i : ι) : kDot A i ^ 2 = 1 := by
  have := mk_relation_eq_one A (mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
    mem_union_right _ (mem_range_self (f := fun i => FreeGroup.of (Generator.K i) ^ 2) i))
  rwa [map_pow] at this

theorem commutator_kDot_eDot (i j : ι) : ⁅kDot A i, eDot A j⁆ = vDot A ^ A i j := by
  have := mk_relation_eq_one A (mem_union_left _ <| mem_union_right _ ⟨(i, j), rfl⟩)
  rwa [map_mul, map_zpow, map_commutatorElement, zpow_neg, mul_inv_eq_one] at this

theorem vDot_commute (g : GradingGroup A) : Commute (vDot A) g := by
  have key : ∀ x, Commute (vDot A) (PresentedGroup.of x) := fun x => by
    have := mk_relation_eq_one A (mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
      mem_union_left _ <| mem_union_right _ ⟨x, rfl⟩)
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_commute] at this
  have hg : g ∈ Subgroup.closure (range (PresentedGroup.of (rels := relations A))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; exact key y
  | one => exact Commute.one_right _
  | mul x y _ _ hx hy => exact hx.mul_right hy
  | inv x _ hx => exact hx.inv_right

/-- The Gram matrix `(2)` of type `A₁`. -/
def A1 : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 2

/-- The Gram matrix `((2, -1), (-1, 2))` of type `A₂`. -/
def A2 : Matrix (Fin 2) (Fin 2) ℤ := fun i j => if i = j then 2 else -1

/-- The character of `G(A₁)` with `v̇ ↦ 1 ∈ ℤ/2`, `K̇, ė ↦ 0`. -/
def chiV : GradingGroup A1 →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun x => match x with | .v => .ofAdd 1 | _ => 1) <|
    lift_relations A1 _ (by decide) (fun _ => mul_comm _ _) (by decide) (fun _ _ => mul_comm _ _)
      (by decide) (by decide)

/-- The character of `G(A₁)` with `K̇ ↦ 1 ∈ ℤ/2`, `v̇, ė ↦ 0`. -/
def chiK : GradingGroup A1 →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun x => match x with | .K _ => .ofAdd 1 | _ => 1) <|
    lift_relations A1 _ (by decide) (fun _ => mul_comm _ _) (by decide) (fun _ _ => mul_comm _ _)
      (by decide) (by decide)

theorem chiV_vDot : chiV (vDot A1) = .ofAdd 1 := PresentedGroup.toGroup.of _
theorem chiV_kDot (i : Fin 1) : chiV (kDot A1 i) = 1 := PresentedGroup.toGroup.of _
theorem chiV_eDot (i : Fin 1) : chiV (eDot A1 i) = 1 := PresentedGroup.toGroup.of _
theorem chiK_vDot : chiK (vDot A1) = 1 := PresentedGroup.toGroup.of _
theorem chiK_kDot (i : Fin 1) : chiK (kDot A1 i) = .ofAdd 1 := PresentedGroup.toGroup.of _
theorem chiK_eDot (i : Fin 1) : chiK (eDot A1 i) = 1 := PresentedGroup.toGroup.of _

/-- The involution `x ↦ Mx` of `𝔽₂⁴` (bits of `Fin 16`) for the central element `c = 1`. -/
def hz : Equiv.Perm (Fin 16) := Function.Involutive.toPerm
  ![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 13, 12, 15, 14] (by unfold Function.Involutive; decide)
/-- The Heisenberg element `a = (1, 0)`. -/
def hK0 : Equiv.Perm (Fin 16) := Function.Involutive.toPerm
  ![0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 15, 14] (by unfold Function.Involutive; decide)
/-- The Heisenberg element `a = (0, 1)`. -/
def hK1 : Equiv.Perm (Fin 16) := Function.Involutive.toPerm
  ![0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11, 13, 12, 15, 14] (by unfold Function.Involutive; decide)
/-- The Heisenberg element `a = (1, 0)`, `b = (0, 1)`. -/
def he0 : Equiv.Perm (Fin 16) := Function.Involutive.toPerm
  ![0, 1, 3, 2, 4, 5, 7, 6, 12, 13, 15, 14, 8, 9, 11, 10] (by unfold Function.Involutive; decide)
/-- The Heisenberg element `b = (1, 0)`. -/
def he1 : Equiv.Perm (Fin 16) := Function.Involutive.toPerm
  ![0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 14, 15, 12, 13] (by unfold Function.Involutive; decide)

/-- The representation of `G(A₂)` on `𝔽₂⁴` through the Heisenberg group. -/
def rho : GradingGroup A2 →* Equiv.Perm (Fin 16) :=
  PresentedGroup.toGroup
    (f := fun x => match x with | .v => hz | .K i => ![hK0, hK1] i | .e i => ![he0, he1] i) <|
    lift_relations A2 _ (by decide) (by rintro (_ | i | i) <;> (try fin_cases i) <;> decide)
      (by decide) (by decide) (by decide) (by decide)

theorem rho_kDot (i : Fin 2) : rho (kDot A2 i) = ![hK0, hK1] i := PresentedGroup.toGroup.of _
theorem rho_eDot (i : Fin 2) : rho (eDot A2 i) = ![he0, he1] i := PresentedGroup.toGroup.of _

/-- In type `A₁`, `v̇ ≠ 1`. -/
theorem vDot_ne_one_A1 : vDot A1 ≠ 1 := by
  intro h
  have := congrArg chiV h
  rw [chiV_vDot, map_one chiV] at this
  exact absurd this (by decide)

/-- In type `A₂`, `K̇_{α₁} ė_{α₂} ≠ ė_{α₂} K̇_{α₁}` (they differ by `v̇^{(α₁, α₂)} = v̇`). -/
theorem kDot_mul_eDot_ne_A2 : kDot A2 0 * eDot A2 1 ≠ eDot A2 1 * kDot A2 0 := by
  intro h
  have := congrArg rho h
  rw [map_mul, map_mul, rho_kDot, rho_eDot] at this
  exact absurd this (by decide)

/-- In type `A₁`, `K̇_α` and `ė_α` commute (`(α, α) = 2` is even). -/
theorem commute_kDot_eDot_A1 : Commute (kDot A1 0) (eDot A1 0) := by
  have h := commutator_kDot_eDot A1 0 0
  rw [show A1 0 0 = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, vDot_sq] at h
  exact commutatorElement_eq_one_iff_commute.1 h

theorem evenSubgroup_le_ker_chiK : evenSubgroup A1 ≤ chiK.ker := by
  rw [evenSubgroup, Subgroup.closure_le]
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact chiK_vDot
  · exact chiK_eDot i

/-- In type `A₁`, `K̇_α ∉ G^ev`. -/
theorem kDot_not_mem_evenSubgroup_A1 : kDot A1 0 ∉ evenSubgroup A1 := by
  intro h
  have := (MonoidHom.mem_ker).1 (evenSubgroup_le_ker_chiK h)
  rw [chiK_kDot] at this
  exact absurd this (by decide)

/-- `v̇ ∈ G^ev` (type `A₁`). -/
theorem vDot_mem_evenSubgroup_A1 : vDot A1 ∈ evenSubgroup A1 :=
  Subgroup.subset_closure (mem_insert _ _)

/-- In type `A₁` the `ė_α` alone do not generate `v̇`, so `v̇` is needed among the generators of
`G^ev`. -/
theorem vDot_not_mem_closure_eDot_A1 : vDot A1 ∉ Subgroup.closure (range (eDot A1)) := by
  intro h
  have hle : Subgroup.closure (range (eDot A1)) ≤ chiV.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact chiV_eDot i
  have := (MonoidHom.mem_ker).1 (hle h)
  rw [chiV_vDot] at this
  exact absurd this (by decide)

/-- `N = ⟨v̇⟩` is central. -/
theorem centralSubgroup_le_center : centralSubgroup A ≤ Subgroup.center (GradingGroup A) := by
  rw [centralSubgroup, Subgroup.zpowers_le, Subgroup.mem_center_iff]
  exact fun g => (vDot_commute A g).eq.symm

/-- In type `A₁`, `N` has order two. -/
theorem card_centralSubgroup_A1 : Nat.card (centralSubgroup A1) = 2 := by
  rw [centralSubgroup, Nat.card_zpowers]
  exact orderOf_eq_prime (vDot_sq A1) vDot_ne_one_A1

/-- `|ė_γ| = γ` for every `γ ∈ Y`. -/
theorem weight_eDotRoot {κ Y : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup Y]
    (B : Matrix κ κ ℤ) (b : Module.Basis κ ℤ Y) (γ : Y) :
    weight B b (eDotRoot B b γ) = Multiplicative.ofAdd γ := by
  rw [eDotRoot, map_list_prod, List.map_map, ((Finset.sort_perm_toList ..).map _).prod_eq,
    Finset.prod_map_toList]
  conv_rhs => rw [← b.sum_repr γ]
  rw [ofAdd_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply, map_zpow, ofAdd_zsmul]
  exact congrArg (· ^ b.repr γ i) (PresentedGroup.toGroup.of _)

/-- `|K̇_α| = 0` and `|v̇| = 0`. -/
theorem weight_kDot_vDot (α : ι → ℤ) (i : ι) :
    weight A α (kDot A i) = 1 ∧ weight A α (vDot A) = 1 :=
  ⟨PresentedGroup.toGroup.of _, PresentedGroup.toGroup.of _⟩

/-- In type `A₂`, `ė_{α₁ + α₂} = ė_{α₁} ė_{α₂}` (the fixed order). -/
theorem eDotRoot_A2 : eDotRoot A2 Finsupp.basisSingleOne (Finsupp.single 0 1 + Finsupp.single 1 1)
    = eDot A2 0 * eDot A2 1 := by
  rw [eDotRoot, Fin.sort_univ, show List.finRange 2 = [0, 1] from rfl]
  simp

/-- In type `A₂`, `ė_{α₁} ė_{α₂} ≠ ė_{α₂} ė_{α₁}`, so `ė_γ` depends on the order. -/
theorem eDot_mul_eDot_ne_A2 : eDot A2 0 * eDot A2 1 ≠ eDot A2 1 * eDot A2 0 := by
  intro h
  have := congrArg rho h
  rw [map_mul, map_mul, rho_eDot, rho_eDot] at this
  exact absurd this (by decide)

/-- In type `A₁`, `K̇_{2α} = K̇_α² = 1`. -/
theorem kDotRoot_two_A1 : kDotRoot A1 Finsupp.basisSingleOne (Finsupp.single 0 2) = 1 := by
  rw [kDotRoot, Fin.sort_univ, show List.finRange 1 = [0] from rfl]
  simp [kDot_sq]

/-- `v̇x ⊗ y = x ⊗ v̇y`. -/
theorem tmul_vDot_mul (x y : GradingGroup A) :
    tmul A (vDot A * x) y = tmul A x (vDot A * y) := by
  rw [tmul, tmul, QuotientGroup.eq]
  have hx : (vDot A * x)⁻¹ * x = (vDot A)⁻¹ := by rw [(vDot_commute A x).eq]; group
  have hy : y⁻¹ * (vDot A * y) = vDot A := by rw [(vDot_commute A y).eq]; group
  have : ((vDot A * x, y)⁻¹ * (x, vDot A * y) : GradingGroup A × GradingGroup A) =
      (vDot A, (vDot A)⁻¹)⁻¹ :=
    Prod.ext (by simp only [Prod.fst_mul, Prod.fst_inv, hx])
      (by simp only [Prod.snd_mul, Prod.snd_inv, hy, inv_inv])
  rw [this]
  exact inv_mem (Subgroup.subset_normalClosure (mem_singleton _))

/-- The character `x ⊗ y ↦ χ_v(x) χ_v(y)` of `G(A₁) ⊗_N G(A₁)`. -/
def psiV : Tensor A1 →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift _ (chiV.coprod chiV) <| Subgroup.normalClosure_le_normal <| by
    rintro _ rfl
    simp [MonoidHom.mem_ker]

/-- The character `x ⊗ y ↦ χ_K(x)` of `G(A₁) ⊗_N G(A₁)`. -/
def psiK : Tensor A1 →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift _ (chiK.coprod 1) <| Subgroup.normalClosure_le_normal <| by
    rintro _ rfl
    simp [MonoidHom.mem_ker, chiK_vDot]

/-- In type `A₁`, `v̇ ⊗ 1 ≠ 1` in `G ⊗_N G`. -/
theorem tmul_vDot_one_ne_one_A1 : tmul A1 (vDot A1) 1 ≠ 1 := by
  intro h
  have := congrArg psiV h
  rw [psiV, tmul, QuotientGroup.lift_mk, map_one, MonoidHom.coprod_apply, map_one, mul_one,
    chiV_vDot] at this
  exact absurd this (by decide)

/-- In type `A₁`, `K̇_α ⊗ 1 ∉ G^ev ⊗ G`. -/
theorem tmul_kDot_not_mem_tensorSubgroup_A1 :
    tmul A1 (kDot A1 0) 1 ∉ tensorSubgroup A1 (evenSubgroup A1) ⊤ := by
  rintro ⟨⟨g, h⟩, ⟨hg, -⟩, he⟩
  have := congrArg psiK he
  have hg' : chiK g = 1 := (MonoidHom.mem_ker).1 (evenSubgroup_le_ker_chiK hg)
  rw [QuotientGroup.mk'_apply, psiK, tmul, QuotientGroup.lift_mk, QuotientGroup.lift_mk,
    MonoidHom.coprod_apply, MonoidHom.coprod_apply, hg', chiK_kDot] at this
  simp only [MonoidHom.one_apply, mul_one] at this
  exact absurd this (by decide)

/-- `G^{⊗0} = N`: `ι_0` is bijective. -/
theorem tensorPowerEmbedding_zero_bijective : Function.Bijective (tensorPowerEmbedding A 0) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro n hn
    rw [tensorPowerEmbedding, MonoidHom.comp_apply, QuotientGroup.mk'_apply] at hn
    have hle : Subgroup.normalClosure {p : centralSubgroup A × (Fin 0 → GradingGroup A) |
        ∃ i, (p.1 : GradingGroup A) = vDot A ∧ p.2 = Pi.mulSingle i (vDot A)⁻¹} ≤ ⊥ :=
      Subgroup.normalClosure_le_normal (by rintro _ ⟨i, -⟩; exact i.elim0)
    exact congrArg Prod.fst (Subgroup.mem_bot.1 (hle ((QuotientGroup.eq_one_iff _).1 hn)))
  · intro q
    obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective _ q
    exact ⟨p.1, congrArg (QuotientGroup.mk' _) (Prod.ext rfl (funext fun i => i.elim0))⟩

/-- `ι_n(v̇) = v̇ ⊗ 1 ⊗ ⋯ ⊗ 1`, and likewise `v̇` in any other tensor slot. -/
theorem tensorPowerEmbedding_vDot {n : ℕ} (i : Fin n) :
    tensorPowerEmbedding A n ⟨vDot A, Subgroup.mem_zpowers _⟩ =
      (QuotientGroup.mk (1, Pi.mulSingle i (vDot A)) : TensorPower A n) := by
  rw [tensorPowerEmbedding, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  have : ((MonoidHom.inl _ _ ⟨vDot A, Subgroup.mem_zpowers _⟩)⁻¹ * (1, Pi.mulSingle i (vDot A)) :
      centralSubgroup A × (Fin n → GradingGroup A)) =
      ((⟨vDot A, Subgroup.mem_zpowers _⟩ : centralSubgroup A), Pi.mulSingle i (vDot A)⁻¹)⁻¹ :=
    Prod.ext (by simp) (by simp [Pi.mulSingle_inv])
  rw [this]
  exact inv_mem (Subgroup.subset_normalClosure ⟨i, rfl, rfl⟩)

/-- The character `(s, x₁, x₂) ↦ χ_v(s) χ_v(x₁) χ_v(x₂)` of `G(A₁)^{⊗2}`. -/
def psi2 : TensorPower A1 2 →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift _ ((chiV.comp (centralSubgroup A1).subtype).coprod
      (chiV.comp (Pi.evalMonoidHom _ 0) * chiV.comp (Pi.evalMonoidHom _ 1))) <|
    Subgroup.normalClosure_le_normal <| by
      rintro ⟨s, x⟩ ⟨i, hs, rfl⟩
      dsimp only at hs
      fin_cases i <;> simp [MonoidHom.mem_ker, hs]

/-- In type `A₁`, `ι_2(v̇) ≠ 1`. -/
theorem tensorPowerEmbedding_two_ne_one_A1 :
    tensorPowerEmbedding A1 2 ⟨vDot A1, Subgroup.mem_zpowers _⟩ ≠ 1 := by
  intro h
  have := congrArg psi2 h
  rw [tensorPowerEmbedding, MonoidHom.comp_apply, QuotientGroup.mk'_apply, psi2,
    QuotientGroup.lift_mk, map_one] at this
  simp only [MonoidHom.coprod_apply, MonoidHom.comp_apply, MonoidHom.inl_apply,
    Subgroup.coe_subtype, map_one, mul_one, chiV_vDot] at this
  exact absurd this (by decide)

/-- `(G^ev)^{⊗0} = N = G^{⊗0}`. -/
theorem evenTensorPower_zero : evenTensorPower A 0 = ⊤ := by
  rw [eq_top_iff]
  rintro q -
  obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective _ q
  exact Subgroup.mem_map_of_mem _ ⟨Subgroup.mem_top _, fun i => i.elim0⟩

/-- Agreement of Mathlib's `SetLike.IsHomogeneousElem` with the source's definition: for a
`G`-grading `𝒜` of `M`, an element `x` is `G`-homogeneous iff `x ∈ [M]_g` for some `g ∈ G`.
Catalogue: qt-def-homogeneous-element-of-a-graded-algebra. -/
theorem isHomogeneousElem_iff_exists_mem {G R M : Type*} [Group G] [DecidableEq G]
    [CommSemiring R] [Semiring M] [Algebra R M] (𝒜 : G → Submodule R M)
    [GroupGradedAlgebra 𝒜] (x : M) :
    SetLike.IsHomogeneousElem 𝒜 x ↔ ∃ g : G, x ∈ 𝒜 g :=
  Iff.rfl

/-- Agreement for `G^ev`-homogeneity: `SetLike.IsHomogeneousElem` of the family restricted to
`G^ev` holds iff `x ∈ [M]_g` for some `g ∈ G^ev`.
Catalogue: qt-def-homogeneous-element-of-a-graded-algebra. -/
theorem isHomogeneousElem_evenSubgroup_iff {R M : Type*} [CommSemiring R] [Semiring M]
    [Algebra R M] (𝒜 : GradingGroup A → Submodule R M) (x : M) :
    SetLike.IsHomogeneousElem (fun g : evenSubgroup A => 𝒜 g) x ↔
      ∃ g ∈ evenSubgroup A, x ∈ 𝒜 g :=
  ⟨fun ⟨g, hg⟩ => ⟨g, g.2, hg⟩, fun ⟨g, hg, hx⟩ => ⟨⟨g, hg⟩, hx⟩⟩

/-- In `ℚ[S₃]` graded by `g ↦ ℚ g`, the basis element `(0 1)` is homogeneous, while
`1 + (0 1)` is not (it has components in two degrees).
Catalogue: qt-def-homogeneous-element-of-a-graded-algebra. -/
theorem isHomogeneousElem_groupAlgebra :
    SetLike.IsHomogeneousElem
        (fun g : Equiv.Perm (Fin 3) => AddMonoidAlgebra.grade ℚ (Additive.ofMul g))
        (AddMonoidAlgebra.single (Additive.ofMul (Equiv.swap 0 1 : Equiv.Perm (Fin 3)))
          (1 : ℚ)) ∧
      ¬ SetLike.IsHomogeneousElem
        (fun g : Equiv.Perm (Fin 3) => AddMonoidAlgebra.grade ℚ (Additive.ofMul g))
        (AddMonoidAlgebra.single (Additive.ofMul (1 : Equiv.Perm (Fin 3))) (1 : ℚ) +
          AddMonoidAlgebra.single (Additive.ofMul (Equiv.swap 0 1 : Equiv.Perm (Fin 3))) 1) := by
  refine ⟨⟨Equiv.swap 0 1, AddMonoidAlgebra.single_mem_grade _ _⟩, ?_⟩
  rintro ⟨g, hg⟩
  rw [AddMonoidAlgebra.mem_grade_iff] at hg
  have hne : Additive.ofMul (1 : Equiv.Perm (Fin 3)) ≠ Additive.ofMul (Equiv.swap 0 1) := by
    decide
  have h1 := hg (show Additive.ofMul (1 : Equiv.Perm (Fin 3)) ∈ _ from
    Finsupp.mem_support_iff.2 (by
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
    norm_num))
  have h2 := hg (show Additive.ofMul (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∈ _ from
    Finsupp.mem_support_iff.2 (by
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]
    norm_num))
  exact hne ((Finset.mem_singleton.1 h1).trans (Finset.mem_singleton.1 h2).symm)

end QuantumGroup.GradingGroupSanity

end
