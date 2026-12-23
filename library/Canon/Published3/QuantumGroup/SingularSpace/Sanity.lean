/-
Tests for the spaces of singular vectors.
-/
import Canon.Lemmas.QuantumGroup.RestrictedLeftIdeal
import Canon.Lemmas.QuantumGroup.RestrictedVerma
import Canon.Lemmas.QuantumGroup.RestrictedWeightIndependence
import Canon.Lemmas.Tilting.RankOneProjection
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Canon.Published3.QuantumGroup.SingularSpace
import Canon.Published3.QuantumGroup.WeylVector

/-!
# Tests for the spaces of singular vectors

* The singular vectors of weight `x` are the images of the generator of the Verma module `M(x)`
  under the homomorphisms of modules.
* In rank one, at a unit `ζ` with `ζ ^ 2 = -1`: the Weyl module of highest weight `2` has a singular
  vector of weight `0`, and so is not simple.  The vector of weight `-1` in the Weyl module of
  highest weight `3` is killed by `E` but it is not singular.
-/

namespace Published3.QuantumGroup.SingularSpaceSanity

open _root_.QuantumGroup

section General

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
variable {V : Type*} [AddCommGroup V] [Module B V]
  [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]
  [IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- The singular vectors of weight `x` are the images of the highest weight vector of the Verma
module `M(x)`, each under one homomorphism. -/
theorem mem_singularSpace_iff_existsUnique (x : I → ℤ) (v : V) :
    v ∈ singularSpace (Algebra.lsmul B B V :
        RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) x ↔
      ∃! f : RestrictedUq.VermaModule C B ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] V,
        f (RestrictedUq.VermaModule.vector C B ζ x) = v := by
  simp only [singularSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · rintro ⟨hv, hE⟩
    have h := RestrictedUq.VermaModule.lift_vector v (fun i r hr => hE i r (Nat.pos_of_ne_zero hr))
      (RestrictedUq.K_apply_of_mem_weightSpace hv)
      (RestrictedUq.kBinomial_apply_of_mem_weightSpace hv)
    exact ⟨_, h, fun g hg => RestrictedUq.VermaModule.hom_ext (hg.trans h.symm)⟩
  · rintro ⟨f, rfl, -⟩
    refine ⟨RestrictedUq.mem_weightSpace_of_smul_eq (fun μ => ?_) fun i t => ?_, fun i r hr => ?_⟩
    · rw [← map_smul, RestrictedUq.VermaModule.K_smul_vector, LinearMap.map_smul_of_tower]
    · rw [← map_smul, RestrictedUq.VermaModule.kBinomial_smul_vector, LinearMap.map_smul_of_tower,
        add_zero]
    · change RestrictedUq.E (RootDatum.rootLattice C) B ζ i r • f _ = 0
      rw [← map_smul, RestrictedUq.VermaModule.E_smul_vector C B ζ x i
        (Nat.one_le_iff_ne_zero.1 hr), map_zero]

/-- The highest weight vector of a Weyl module is singular. -/
theorem weylVector_mem_singularSpace (C : CartanDatum I) (x : I → ℤ) :
    weylVector C B ζ x ∈ singularSpace (Tilting.WeylModule.action C B ζ x) x := by
  simp only [singularSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨Tilting.WeylModule.highestWeightVector_mem_weightSpace C B ζ x, fun i r hr =>
    Tilting.WeylModule.E_smul_highestWeightVector C B ζ x i (Nat.one_le_iff_ne_zero.1 hr)⟩

/-- The only singular vector of two different weights is `0`. -/
theorem disjoint_singularSpace {W : Type*} [AddCommGroup W] [Module B W]
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W) {x y : I → ℤ}
    (h : x ≠ y) : Disjoint (singularSpace ρ x) (singularSpace ρ y) :=
  ((RestrictedUq.weightSpace_iSupIndep ρ).pairwiseDisjoint h).mono inf_le_left inf_le_left

end General

section RankOne

variable {B : Type*} [CommRing B] {ζ : Bˣ}

/-- The vector `F^(j) v` of the Weyl module of highest weight `n` of quantum `sl₂` at `ζ`, where `v`
is the highest weight vector. -/
noncomputable def lowered (ζ : Bˣ) (n j : ℕ) :
    Tilting.WeylModule (CartanDatum.typeA 1) B ζ fun _ => (n : ℤ) :=
  RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 j •
    weylVector (CartanDatum.typeA 1) B ζ fun _ => (n : ℤ)

/-- The space of the singular vectors of weight `m` in the Weyl module of highest weight `n` of
quantum `sl₂` at `ζ`. -/
noncomputable abbrev weylSingular (ζ : Bˣ) (n : ℕ) (m : ℤ) :
    Submodule B (Tilting.WeylModule (CartanDatum.typeA 1) B ζ fun _ => (n : ℤ)) :=
  singularSpace (Tilting.WeylModule.action (CartanDatum.typeA 1) B ζ fun _ => (n : ℤ)) fun _ => m

/-- The coordinates of the vector `F^(j) v`. -/
theorem rankOneCoord_lowered {n j : ℕ} (hj : j < n + 1) :
    Tilting.WeylModule.rankOneCoord (CartanDatum.typeA 1) B ζ (fun _ => (n : ℤ)) n rfl
      (lowered ζ n j) = Pi.single (⟨j, hj⟩ : Fin (n + 1)) 1 := by
  rw [lowered, weylVector, Tilting.WeylModule.rankOneCoord_F_smul,
    Tilting.WeylModule.rankOneCoord_highestWeightVector, Sl2Weyl.FDiv_mulVec_single_zero]

/-- In quantum `sl₂`, `E^(r) F^(j) v = [n - j + r choose r] F^(j - r) v` for the highest weight
vector `v` of the Weyl module of highest weight `n`; so `E^(r)` kills `F^(j) v` if and only if this
coefficient is zero or `j < r`. -/
theorem E_smul_lowered_eq_zero_iff {n j : ℕ} (hj : j ≤ n) (i : Fin 1) (r : ℕ) :
    RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ i r • lowered ζ n j = 0 ↔
      (r ≤ j → qBinomial ζ (n - j + r) r = 0) := by
  have hd : ζ ^ (CartanDatum.typeA 1).d default = ζ := pow_one ζ
  rw [← (Tilting.WeylModule.rankOneCoord (CartanDatum.typeA 1) B ζ (fun _ => (n : ℤ)) n
    rfl).map_eq_zero_iff, Tilting.WeylModule.rankOneCoord_E_smul,
    rankOneCoord_lowered (Nat.lt_succ_of_le hj), hd, Sl2Weyl.EDiv_mulVec_single, funext_iff]
  constructor
  · intro h hr
    have h1 := h ⟨j - r, by omega⟩
    rw [if_pos (Nat.sub_add_cancel hr)] at h1
    rwa [show n - j + r = n - (j - r) by omega]
  · intro h l
    split_ifs with hl
    · simp only at hl
      rw [show n - (l : ℕ) = n - j + r by omega]
      exact h (by omega)
    · rfl

/-- The vector `F^(j) v` in the Weyl module of highest weight `n` of quantum `sl₂`, of weight
`m = n - 2 j`, is singular if and only if `[n - j + r choose r] = 0` for `1 ≤ r ≤ j`. -/
theorem lowered_mem_weylSingular_iff {n j : ℕ} (hj : j ≤ n) {m : ℤ} (hm : m = n - 2 * j) :
    lowered ζ n j ∈ weylSingular ζ n m ↔
      ∀ r, 1 ≤ r → r ≤ j → qBinomial ζ (n - j + r) r = 0 := by
  subst hm
  have hw : lowered ζ n j ∈ RestrictedUq.weightSpace (Tilting.WeylModule.action
      (CartanDatum.typeA 1) B ζ fun _ => (n : ℤ)) fun _ => (n : ℤ) - 2 * j := by
    rw [Tilting.WeylModule.mem_weightSpace_iff_rankOneCoord _ B ζ _ n rfl]
    intro l
    rw [rankOneCoord_lowered (Nat.lt_succ_of_le hj), Pi.single_apply]
    split_ifs with hl
    · simp [hl]
    · simp
  simp only [weylSingular, singularSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, ← Tilting.WeylModule.smul_eq_action, E_smul_lowered_eq_zero_iff hj]
  exact ⟨fun h r hr => h.2 0 r hr, fun h => ⟨hw, fun _ r hr => h r hr⟩⟩

/-- At a unit `ζ` with `ζ ^ 2 = -1` the quantum integer `[2]` is zero. -/
theorem qInt_two_eq_zero (hζ : (ζ : B) ^ 2 = -1) : qInt ζ 2 = 0 := by
  refine ζ.mul_right_eq_zero.1 ?_
  rw [qInt_two, mul_add, Units.mul_inv, ← sq, hζ, neg_add_cancel]

/-- At a unit `ζ` with `ζ ^ 2 = -1` the Weyl module of highest weight `2` of quantum `sl₂` has the
singular vector `F v` of weight `0`. -/
theorem lowered_mem_weylSingular (hζ : (ζ : B) ^ 2 = -1) : lowered ζ 2 1 ∈ weylSingular ζ 2 0 := by
  refine (lowered_mem_weylSingular_iff one_le_two (by norm_num)).2 fun r h1 h2 => ?_
  obtain rfl := le_antisymm h2 h1
  exact (qBinomial_one_right ζ 2).trans (qInt_two_eq_zero hζ)

/-- At a unit `ζ` with `ζ ^ 2 = -1` the vector `F^(2) v` in the Weyl module of highest weight `3` of
quantum `sl₂`, of weight `-1`, is killed by `E` but it is not singular. -/
theorem lowered_notMem_weylSingular [Nontrivial B] (hζ : (ζ : B) ^ 2 = -1) :
    RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 1 • lowered ζ 3 2 = 0 ∧
      lowered ζ 3 2 ∉ weylSingular ζ 3 (-1) := by
  have h2 : qInt ζ 2 = 0 := qInt_two_eq_zero hζ
  have h3 : qBinomial ζ 2 1 = 0 := (qBinomial_one_right ζ 2).trans h2
  refine ⟨(E_smul_lowered_eq_zero_iff (by norm_num) 0 1).2 fun _ => h3, fun h => ?_⟩
  have h1 := (lowered_mem_weylSingular_iff (by norm_num) (by norm_num)).1 h 2 one_le_two le_rfl
  rw [show 3 - 2 + 2 = 2 + 1 from rfl, qBinomial_succ_succ ζ 2 1, h3, mul_zero, add_zero,
    qBinomial_self, mul_one] at h1
  exact Units.ne_zero _ h1

end RankOne

end Published3.QuantumGroup.SingularSpaceSanity
