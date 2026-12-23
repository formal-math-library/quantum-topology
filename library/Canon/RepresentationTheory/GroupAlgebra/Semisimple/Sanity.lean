import Canon.GroupTheory.DimensionSubgroup
import Canon.RepresentationTheory.GroupAlgebra.Semisimple
import Mathlib.RingTheory.Ideal.IsAugmentation
import Mathlib.RingTheory.SimpleModule.Basic

open scoped MonoidAlgebra
open MonoidAlgebra Finset Representation

namespace GroupAlgebraSemisimpleSanity

/-- A division ring `D` is a semisimple ring, and every `D`-module is semisimple.
Catalogue: rt-def-semisimple-ring. -/
theorem divisionRing_isSemisimple (D M : Type*) [DivisionRing D] [AddCommGroup M] [Module D M] :
    IsSemisimpleRing D ∧ IsSemisimpleModule D M :=
  ⟨inferInstance, inferInstance⟩

section Augmentation

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

/-- The augmentation ideal is an augmentation ideal in Mathlib's sense: a complement of the
scalars `R · 1` in `R[G]`.
Catalogue: rt-def-augmentation-ideal. -/
theorem augmentationIdeal_isAugmentation : (augmentationIdeal R G).IsAugmentation R := by
  set ε := MonoidAlgebra.lift R R G 1
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hxI
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    have h0 : ε (algebraMap R R[G] r) = 0 := RingHom.mem_ker.1 hxI
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h0
    simp only [h0, coe_algebraMap, Algebra.algebraMap_self, RingHom.coe_id, Function.comp_apply,
      id_eq, single_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [show x = algebraMap R R[G] (ε x) + (x - algebraMap R R[G] (ε x)) by abel]
    refine Submodule.add_mem_sup (Submodule.mem_one.2 ⟨_, rfl⟩) ?_
    change _ ∈ RingHom.ker ε
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]

/-- Each `g - 1` lies in the augmentation ideal.
Catalogue: rt-def-augmentation-ideal. -/
theorem of_sub_one_mem_augmentationIdeal (g : G) : of R G g - 1 ∈ augmentationIdeal R G := by
  rw [RingHom.mem_ker]
  simp only [of_apply, map_sub, lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one, map_one,
    sub_self]

/-- Non-instance: over a nonzero ring the unit `1 ∈ R[G]` is not in the augmentation ideal.
Catalogue: rt-def-augmentation-ideal. -/
theorem one_not_mem_augmentationIdeal [Nontrivial R] : (1 : R[G]) ∉ augmentationIdeal R G := by
  rw [RingHom.mem_ker]
  simp only [map_one, one_ne_zero, not_false_eq_true]

/-- Degenerate case: for the trivial group the augmentation ideal is zero, `IG = 0`.
Catalogue: rt-def-augmentation-ideal. -/
theorem augmentationIdeal_unit : augmentationIdeal R Unit = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hx1 : x = single () (x.coeff ()) := by
    ext
    simp only [PUnit.default_eq_unit, coeff_single, Finsupp.single_eq_same]
  rw [RingHom.mem_ker, hx1] at hx
  rw [Ideal.mem_bot, hx1]
  simp only [lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one, single_eq_zero] at hx ⊢
  exact hx

end Augmentation

section TwoSided

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

/-- The stabiliser of `1 ∈ RG` under `(g₁, g₂) · x = g₁ x g₂⁻¹` is the diagonal.
Catalogue: rt-con-rg-r-g-g-module. -/
theorem twoSidedRegular_one_eq_one_iff [Nontrivial R] (g₁ g₂ : G) :
    twoSidedRegular R G (g₁, g₂) 1 = 1 ↔ g₁ = g₂ := by
  simp only [twoSidedRegular, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.mulLeftRight_apply,
    mul_one]
  rw [← map_mul, ← map_one (of R G), (of_injective (R := R)).eq_iff, mul_inv_eq_one]

/-- Agreement: `G × 1` acts through Mathlib's left regular representation.
Catalogue: rt-con-rg-r-g-g-module. -/
theorem twoSidedRegular_left (g : G) :
    twoSidedRegular R G (g, 1) = Representation.leftRegular R G g := by
  ext x
  simp only [twoSidedRegular, of_apply, MonoidHom.coe_mk, OneHom.coe_mk, inv_one,
    LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearMap.mulLeftRight_apply,
    single_mul_single, mul_one, coeff_single, ofMulAction_single, smul_eq_mul]

/-- `1 × G` acts by right multiplication by inverses: `(1, g) · x = x g⁻¹`.
Catalogue: rt-con-rg-r-g-g-module. -/
theorem twoSidedRegular_right (g x : G) (r : R) :
    twoSidedRegular R G (1, g) (single x r) = single (x * g⁻¹) r := by
  simp only [twoSidedRegular, of_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.mulLeftRight_apply, single_mul_single, one_mul, mul_one]

/-- Degenerate case excluded by `[Nontrivial R]`: over the zero ring every
`(g₁, g₂)` fixes `1 ∈ RG`.
Catalogue: rt-con-rg-r-g-g-module. -/
theorem twoSidedRegular_one_of_subsingleton [Subsingleton R] (g₁ g₂ : G) :
    twoSidedRegular R G (g₁, g₂) 1 = 1 :=
  Subsingleton.elim _ _

end TwoSided

section Broue

variable (K : Type*) [Field K] [CharZero K] {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The character of the `(G, H)`-bimodule `K[G]`, `H` acting on the right through `φ`:
`(g, h) ↦ #{x ∈ G | g x φ(h) = x}`. -/
def regBimoduleChar {H : Type*} [Group H] (φ : H →* G) : G × H → K :=
  fun p => ((univ.filter fun x : G => p.1 * x * φ p.2 = x).card : K)

/-- Agreement: for the bimodule `K[G]` over `H → G`, `R_μ` is ordinary restriction of class
functions, `R_μ(α) = α ∘ φ`.
Catalogue: rt-con-generalized-induction-restriction. -/
theorem bimoduleRes_regBimoduleChar {H : Type*} [Group H] [Fintype H] (φ : H →* G) (α : G → K)
    (hα : ∀ g x : G, α (x * g * x⁻¹) = α g) :
    bimoduleRes K (regBimoduleChar K φ) α = α ∘ φ := by
  funext h
  have e : ∀ g x : G, (g⁻¹ * x * φ h = x) ↔ g = x * φ h * x⁻¹ := fun g x => by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, eq_comm]
  simp only [bimoduleRes, regBimoduleChar, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, ite_mul,
    one_mul, zero_mul, e]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq', hα, sum_const, card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) _

/-- Restriction to the trivial group is evaluation at `1`: `R_μ(α)(1) = α(1)` for every `α`.
Catalogue: rt-con-generalized-induction-restriction. -/
theorem bimoduleRes_trivial (α : G → K) :
    bimoduleRes K (regBimoduleChar K (1 : Unit →* G)) α () = α 1 := by
  simp only [bimoduleRes, regBimoduleChar, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.one_apply,
    mul_one, mul_eq_right, inv_eq_one, filter_const, apply_ite card, card_univ, card_empty,
    Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, Fintype.sum_ite_eq']
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) _

/-- Agreement: for `H = G` and the bimodule `K[G]`, `I_μ` is the identity on class functions.
Catalogue: rt-con-generalized-induction-restriction. -/
theorem bimoduleInd_regBimoduleChar_id (β : G → K) (hβ : ∀ g x : G, β (x * g * x⁻¹) = β g) :
    bimoduleInd K (regBimoduleChar K (MonoidHom.id G)) β = β := by
  funext g
  have e : ∀ h x : G, (g * x * h⁻¹ = x) ↔ h = x⁻¹ * g * x := fun h x => by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm]
  have hβ' : ∀ x : G, β (x⁻¹ * g * x) = β g := fun x => by simpa only [inv_inv] using hβ g x⁻¹
  simp only [bimoduleInd, regBimoduleChar, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.id_apply,
    card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, ite_mul,
    one_mul, zero_mul, e]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq', hβ', sum_const, card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) _

/-- Inducing the trivial character from the trivial group gives the regular character,
`I_μ(1)(g) = |G|` if `g = 1` and `0` otherwise.
Catalogue: rt-con-generalized-induction-restriction. -/
theorem bimoduleInd_trivial_one (g : G) :
    bimoduleInd K (regBimoduleChar K (1 : Unit →* G)) (fun _ => 1) g =
      if g = 1 then (Fintype.card G : K) else 0 := by
  simp only [bimoduleInd, regBimoduleChar, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.one_apply,
    mul_one, mul_eq_right, filter_const, apply_ite card, card_univ, card_empty, Nat.cast_ite,
    Nat.cast_zero, Fintype.card_unit, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique]

omit [DecidableEq G] in
/-- `I_μ` and `R_μ` are mutually adjoint for `⟨α, α'⟩ = (1/|G|) Σ_g α(g) α'(g⁻¹)`, for every `μ`.
Catalogue: rt-con-generalized-induction-restriction. -/
theorem bimoduleInd_bimoduleRes_adjoint {H : Type*} [Group H] [Fintype H] (μ : G × H → K)
    (α : G → K) (β : H → K) :
    (Fintype.card G : K)⁻¹ * ∑ g, bimoduleInd K μ β g * α g⁻¹ =
      (Fintype.card H : K)⁻¹ * ∑ h, β h * bimoduleRes K μ α h⁻¹ := by
  have hR : ∀ h : H, ∑ g, μ (g⁻¹, h⁻¹) * α g = ∑ g, μ (g, h⁻¹) * α g⁻¹ := fun h =>
    Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp only [Equiv.inv_apply, inv_inv]
  simp only [bimoduleInd, bimoduleRes, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hR, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Broue

end GroupAlgebraSemisimpleSanity
