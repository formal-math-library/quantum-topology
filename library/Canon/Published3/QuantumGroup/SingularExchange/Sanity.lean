import Canon.Lemmas.BraidRep.GenericVerma.Submodules
import Canon.Lemmas.BraidRep.GenericVerma.WeightTwo
import Canon.Lemmas.Links3.QuantumGroup.SlTwoModule
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.YangBaxter.GenericVermaPower
import Canon.Lemmas.YangBaxter.SmallPowers
import Canon.Published3.QuantumGroup.HighestWeightSpace
import Canon.Published3.QuantumGroup.SingularExchange
import Mathlib

/-!
# Tests for the braid group on singular vectors

* For an integral weight the singular vectors are the highest weight space.
* The value of a generator at a pure tensor.
* The braid group acts on the highest weight spaces of the tensor powers of the generic Verma module
  of quantum `𝔰𝔩₂` by its braiding. On the space one step below the top of the tensor square the
  generator is the multiplication by `-s⁻²`.
-/

namespace Published3.QuantumGroup.SingularExchangeTest

open _root_.QuantumGroup SlTwoModule
open _root_.YangBaxter (pairEquiv pairEquiv_tmul)
open scoped TensorProduct

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {R : LatticeDatum C Λ} {L Z : Type*} [AddCommGroup L] [Module k L] [AddCommGroup Z] [Module k Z]
  {π : Uq k q R →ₐ[k] Module.End k L} {σ : Uq k q R →ₐ[k] Module.End k Z}

/-- Membership in the space of singular vectors. -/
theorem mem_singularVectors {χ : Λ → k} {v : L} : v ∈ singularVectors π χ ↔
    (∀ i, π (Uq.E k q R i) v = 0) ∧ ∀ μ, π (Uq.K k q R μ) v = χ μ • v := by
  simp [singularVectors]

/-- For an integral weight the singular vectors are the highest weight space. -/
theorem mem_singularVectors_iff_highestWeightSpace {wt : Λ →+ ℤ} {v : L} :
    v ∈ singularVectors π (fun μ => ((q ^ wt μ : kˣ) : k)) ↔
      RepModule.of π v ∈ highestWeightSpace q R (RepModule π) wt := by
  rw [mem_singularVectors, highestWeightSpace, Submodule.mem_inf, Submodule.mem_iInf, and_comm]
  rfl

variable {c : (Z ⊗[k] Z) ≃ₗ[k] (Z ⊗[k] Z)}
  (hc : Hopf.IsRepHom (Hopf.tensorRep σ σ) (Hopf.tensorRep σ σ) c.toLinearMap)
  (hYB : (TensorProduct.assoc k Z Z Z).conj (c.toLinearMap.rTensor Z) * c.toLinearMap.lTensor Z *
      (TensorProduct.assoc k Z Z Z).conj (c.toLinearMap.rTensor Z) =
    c.toLinearMap.lTensor Z * (TensorProduct.assoc k Z Z Z).conj (c.toLinearMap.rTensor Z) *
      c.toLinearMap.lTensor Z) {χ : Λ → k} {N : ℕ}

/-- A generator on a singular vector. -/
theorem singularExchange_σ (i : Fin (N - 1))
    (v : singularVectors (Hopf.tensorRep π (Hopf.tensorPowerRep σ N)) χ) :
    (singularExchange π σ hc hYB χ N (Braid.BraidGroup.σ i) v).1 =
      (TensorPower.adjacentOperator k Z N i c.toLinearMap).lTensor L v.1 := by
  rw [singularExchange, MonoidHom.comp_apply, Braid.BraidGroup.lift_σ]
  rfl

/-- The value at a pure tensor: `c` acts on the entries `i` and `i + 1`. -/
theorem singularExchange_tprod (i : Fin (N - 1)) {a b : Fin N} (hab : a ≠ b) (ha : (a : ℕ) = i)
    (hb : (b : ℕ) = i + 1) (l : L) (f : Fin N → Z)
    (hv : l ⊗ₜ PiTensorProduct.tprod k f ∈
      singularVectors (Hopf.tensorRep π (Hopf.tensorPowerRep σ N)) χ) :
    (singularExchange π σ hc hYB χ N (Braid.BraidGroup.σ i) ⟨_, hv⟩).1 =
      l ⊗ₜ TensorPower.insertTwo hab f (c (f a ⊗ₜ f b)) :=
  (singularExchange_σ hc hYB i _).trans
    (congrArg (l ⊗ₜ ·) (TensorPower.adjacentOperator_tprod i hab ha hb c.toLinearMap f))

end General

section Verma

variable {k : Type*} [Field k] {q s : kˣ}

/-- The second tensor power is the tensor square, as a module. -/
theorem isRepHom_pairEquiv {Z : Type*} [AddCommGroup Z] [Module k Z]
    (σ : U q →ₐ[k] Module.End k Z) :
    Hopf.IsRepHom (Hopf.tensorRep σ σ) (Hopf.tensorPowerRep σ 2) (pairEquiv k Z).toLinearMap := by
  have h0 (v : Z) :
      (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => Z) 0).symm v =
        Hopf.lastFactorEquiv k Z 0 (PiTensorProduct.tprod k Fin.elim0 ⊗ₜ v) := by
    rw [PiTensorProduct.subsingletonEquiv_symm_apply', Hopf.lastFactorEquiv_tmul]
    congr 1
  have h1 : Hopf.IsRepHom σ (Hopf.tensorPowerRep σ 1) (PiTensorProduct.subsingletonEquiv
      (R := k) (s := fun _ : Fin 1 => Z) 0).symm.toLinearMap := by
    refine fun a => LinearMap.ext fun v => ?_
    have h2 := (Hopf.isRepHom_lastFactorEquiv σ 0).apply a (PiTensorProduct.tprod k Fin.elim0 ⊗ₜ v)
    rw [Hopf.tensorRep_tensorPowerRep_zero_left] at h2
    exact (h0 _).trans (h2.trans (congrArg _ (h0 v).symm))
  exact (Hopf.isRepHom_lastFactorEquiv σ 1).comp (h1.tensor (Hopf.IsRepHom.id σ))

/-- On the tensor square the operator on the two factors is the given one. -/
theorem adjacentOperator_pairEquiv {Z : Type*} [AddCommGroup Z] [Module k Z]
    (X : Module.End k (Z ⊗[k] Z)) (z : Z ⊗[k] Z) :
    TensorPower.adjacentOperator k Z 2 0 X (pairEquiv k Z z) = pairEquiv k Z (X z) := by
  have h (v w : Z) (y : Z ⊗[k] Z) :
      TensorPower.insertTwo (zero_ne_one (α := Fin 2)) ![v, w] y = pairEquiv k _ y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | tmul x y =>
      rw [TensorPower.insertTwo_tmul, pairEquiv_tmul]
      congr 1
      ext i
      fin_cases i <;> rfl
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w =>
    rw [pairEquiv_tmul, TensorPower.adjacentOperator_tprod 0 (zero_ne_one (α := Fin 2)) rfl rfl]
    exact h v w _

variable (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (hs : ∀ j : ℕ, GenericVerma.lowerCoeff q s j ≠ 0)

/-- The braiding of the generic Verma module, as an automorphism of the tensor square. -/
noncomputable def vermaBraiding : ((ℕ →₀ k) ⊗[k] (ℕ →₀ k)) ≃ₗ[k] ((ℕ →₀ k) ⊗[k] (ℕ →₀ k)) :=
  LinearEquiv.ofBijective (GenericVerma.braiding q s) <| by
    obtain ⟨γ, hγ₀, -, hB⟩ := GenericVerma.braiding_vermaBasis hs hq
    exact YangBaxter.bijective_genericVerma hγ₀ (GenericVerma.vermaBasis hs) _ hB

/-- It commutes with the quantum group. -/
theorem isRepHom_vermaBraiding :
    Hopf.IsRepHom (Hopf.tensorRep (GenericVerma.rep q s) (GenericVerma.rep q s))
      (Hopf.tensorRep (GenericVerma.rep q s) (GenericVerma.rep q s))
      (vermaBraiding hq hs).toLinearMap := fun u => LinearMap.ext fun z =>
    (pairEquiv k _).injective <| by
  have h (z) : GenericVerma.powRep q s 2 u (pairEquiv k _ z) =
      pairEquiv k _ (Hopf.tensorRep (GenericVerma.rep q s) (GenericVerma.rep q s) u z) :=
    ((isRepHom_pairEquiv (GenericVerma.rep q s)).apply u z).symm
  have h1 := LinearMap.congr_fun
    (GenericVerma.adjacentOperator_commute_powRep hq hs (n := 2) 0 u).eq (pairEquiv k _ z)
  rw [Module.End.mul_apply, Module.End.mul_apply, adjacentOperator_pairEquiv, h, h,
    adjacentOperator_pairEquiv] at h1
  exact h1

/-- It solves the Yang–Baxter equation. -/
theorem yangBaxter_vermaBraiding :
    (TensorProduct.assoc k _ _ _).conj ((vermaBraiding hq hs).toLinearMap.rTensor (ℕ →₀ k)) *
        (vermaBraiding hq hs).toLinearMap.lTensor (ℕ →₀ k) *
        (TensorProduct.assoc k _ _ _).conj ((vermaBraiding hq hs).toLinearMap.rTensor (ℕ →₀ k)) =
      (vermaBraiding hq hs).toLinearMap.lTensor (ℕ →₀ k) *
        (TensorProduct.assoc k _ _ _).conj ((vermaBraiding hq hs).toLinearMap.rTensor (ℕ →₀ k)) *
        (vermaBraiding hq hs).toLinearMap.lTensor (ℕ →₀ k) := by
  obtain ⟨γ, hγ₀, hγ, hB⟩ := GenericVerma.braiding_vermaBasis hs hq
  exact YangBaxter.yangBaxter_genericVerma hγ₀ hγ hq (GenericVerma.vermaBasis hs) _ hB

/-- The weight of quantum `𝔰𝔩₂` for which `K` acts by `t`. -/
def character (t : kˣ) (μ : Fin 1 →₀ ℤ) : k := ((t ^ μ 0 : kˣ) : k)

/-- It suffices to know the action of `K`. -/
theorem mem_singularVectors_character {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : U q →ₐ[k] Module.End k V} {t : kˣ} {v : V} : v ∈ singularVectors ρ (character t) ↔
      ρ (Uq.E k q _ 0) v = 0 ∧ ρ (Uq.K k q _ (Finsupp.single 0 1)) v = (t : k) • v := by
  rw [mem_singularVectors]
  refine and_congr ⟨fun h => h 0, fun h i => Subsingleton.elim i 0 ▸ h⟩
    ⟨fun h => (h _).trans (by simp [character]), fun h μ => ?_⟩
  have h1 (m : ℤ) : ρ (Uq.K k q _ (Finsupp.single 0 m)) v = ((t ^ m : kˣ) : k) • v := by
    have h2 (m : ℤ) : ρ (Uq.K k q _ (Finsupp.single 0 (m + 1))) v =
        (t : k) • ρ (Uq.K k q _ (Finsupp.single 0 m)) v := by
      rw [Finsupp.single_add, ← Uq.K_mul_K, map_mul, Module.End.mul_apply, h, map_smul]
    induction m using Int.induction_on with
    | zero => simp [Uq.K_zero]
    | succ m ih => rw [h2, ih, smul_smul, ← Units.val_mul, mul_comm, ← zpow_add_one]
    | pred m ih =>
      have h3 := h2 (-(m : ℤ) - 1)
      rw [sub_add_cancel, ih] at h3
      rw [zpow_sub_one, mul_comm, Units.val_mul, mul_smul, h3, smul_smul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_smul]
  have h4 : μ = Finsupp.single 0 (μ 0) := Finsupp.ext fun i => by
    rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  rw [h4, h1, character, Finsupp.single_eq_same]

include hq in
/-- The singular vectors are the highest weight space `W_{n, l}` of Jackson and Kerler. -/
theorem one_tmul_mem_iff {n l : ℕ} {x : ⨂[k]^n (ℕ →₀ k)} : (1 : k) ⊗ₜ[k] x ∈ singularVectors
      (Hopf.tensorRep (Hopf.trivialRep k (U q)) (Hopf.tensorPowerRep (GenericVerma.rep q s) n))
      (character (s ^ n * q⁻¹ ^ (2 * l))) ↔ x ∈ GenericVerma.highestBaseChange q s n l := by
  have h (u : U q) : Hopf.tensorRep (Hopf.trivialRep k (U q))
      (Hopf.tensorPowerRep (GenericVerma.rep q s) n) u ((1 : k) ⊗ₜ[k] x) =
        (TensorProduct.lid k _).symm (GenericVerma.powRep q s n u x) :=
    ((Hopf.isRepHom_lid (Hopf.tensorPowerRep (GenericVerma.rep q s) n)).symm.apply u x).symm
  rw [GenericVerma.highestBaseChange_eq, Submodule.mem_inf,
    GenericVerma.mem_level_iff_K (s := s) hq, LinearMap.mem_ker, and_comm]
  refine (mem_singularVectors_character (t := s ^ n * q⁻¹ ^ (2 * l))).trans (and_congr ?_ ?_)
  · rw [h, LinearEquiv.map_eq_zero_iff]
  · rw [h, ← TensorProduct.lid_symm_apply, ← map_smul, EmbeddingLike.apply_eq_iff_eq, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- The vector `s v₀ ⊗ v₁ - v₁ ⊗ v₀` of the tensor square. -/
noncomputable def lineVector (s : kˣ) : (ℕ →₀ k) ⊗[k] (ℕ →₀ k) :=
  (s : k) • (Finsupp.single 0 1 ⊗ₜ Finsupp.single 1 1) - Finsupp.single 1 1 ⊗ₜ Finsupp.single 0 1

/-- It is not zero. -/
theorem lineVector_ne_zero : lineVector s ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun (congrArg ((Finsupp.basisSingleOne (R := k)).tensorProduct
    Finsupp.basisSingleOne).repr h) (1, 0)
  simp [lineVector, Module.Basis.tensorProduct_repr_tmul_apply] at h1

/-- It is a highest weight vector one step below the top. -/
theorem lineVector_mem : pairEquiv k _ (lineVector s) ∈ GenericVerma.highestBaseChange q s 2 1 := by
  have h0 (a b : ℕ) (h : a + b = 1) :
      pairEquiv k (ℕ →₀ k) (Finsupp.single a 1 ⊗ₜ Finsupp.single b 1) ∈ GenericVerma.level k 2 1 :=
    Submodule.subset_span ⟨![a, b], by simpa using h, (congrArg (PiTensorProduct.tprod k)
      (funext fun i => by fin_cases i <;> rfl)).trans (pairEquiv_tmul _ _).symm⟩
  rw [GenericVerma.highestBaseChange_eq]
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [lineVector, sub_eq_add_neg, ← neg_one_smul k (_ ⊗ₜ _), map_add, map_smul, map_smul]
    exact add_mem (Submodule.smul_mem _ _ (h0 0 1 rfl)) (Submodule.smul_mem _ _ (h0 1 0 rfl))
  · refine ((isRepHom_pairEquiv (GenericVerma.rep q s)).apply _ _).symm.trans ?_
    have h (v w : ℕ →₀ k) : Hopf.tensorRep (GenericVerma.rep q s) (GenericVerma.rep q s)
        (Uq.E k q _ 0) (v ⊗ₜ w) = GenericVerma.rep q s (Uq.E k q _ 0) v ⊗ₜ
          GenericVerma.rep q s (Uq.K k q _ (Finsupp.single 0 1)) w +
            v ⊗ₜ GenericVerma.rep q s (Uq.E k q _ 0) w := by
      rw [GenericVerma.tensorRep_eq, Uq.comul_E]
      simp
      rfl
    have h1 := GenericVerma.rep_K_single (q := q) (s := s) 0
    rw [lineVector, map_sub, map_smul, h, h, GenericVerma.rep_E_single_zero,
      GenericVerma.rep_E_single_succ, h1, Nat.mul_zero, pow_zero, mul_one, TensorProduct.tmul_smul]
    simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero, sub_self,
      map_zero]

include hq in
/-- The braiding multiplies it by `-s⁻²`. -/
theorem braiding_lineVector : GenericVerma.braiding q s (lineVector s) =
    (-((s⁻¹ : kˣ) : k) ^ 2) • lineVector s := by
  have h1 : GenericVerma.braiding q s (Finsupp.single 0 1 ⊗ₜ Finsupp.single 1 1) =
      (s : k)⁻¹ • (Finsupp.single 1 1 ⊗ₜ Finsupp.single 0 1) := by
    simp [GenericVerma.braiding_single hq]
  have h2 : GenericVerma.braiding q s (Finsupp.single 1 1 ⊗ₜ Finsupp.single 0 1) =
      (s : k)⁻¹ • (Finsupp.single 0 1 ⊗ₜ Finsupp.single 1 1) +
        ((s : k)⁻¹ * (s - (s : k)⁻¹)) • (Finsupp.single 1 1 ⊗ₜ Finsupp.single 0 1) := by
    simp [GenericVerma.braiding_single hq, Finset.sum_range_succ]
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  rw [lineVector, map_sub, map_smul, h1, h2, Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp
  ring

variable (n l : ℕ)

/-- The braid group on the highest weight space `W_{n, l}` of Jackson and Kerler. -/
noncomputable def highestExchange : Representation k (Braid.BraidGroup n) (singularVectors
    (Hopf.tensorRep (Hopf.trivialRep k (U q)) (Hopf.tensorPowerRep (GenericVerma.rep q s) n))
    (character (s ^ n * q⁻¹ ^ (2 * l)))) :=
  singularExchange _ _ (isRepHom_vermaBraiding hq hs) (yangBaxter_vermaBraiding hq hs) _ n

/-- A generator acts by the braiding of two neighbouring factors. -/
theorem highestExchange_σ (i : Fin (n - 1)) {x : ⨂[k]^n (ℕ →₀ k)}
    (hx : x ∈ GenericVerma.highestBaseChange q s n l) :
    (highestExchange hq hs n l (Braid.BraidGroup.σ i) ⟨_, (one_tmul_mem_iff hq).2 hx⟩).1 =
      1 ⊗ₜ TensorPower.adjacentOperator k (ℕ →₀ k) n i (GenericVerma.braiding q s) x :=
  singularExchange_σ _ _ i _

/-- For two strands the generator is the multiplication by `-s⁻²` one step below the top. -/
theorem highestExchange_two : highestExchange hq hs 2 1 (Braid.BraidGroup.σ 0)
      ⟨_, (one_tmul_mem_iff hq).2 lineVector_mem⟩ =
    (-((s⁻¹ : kˣ) : k) ^ 2) • ⟨_, (one_tmul_mem_iff hq).2 lineVector_mem⟩ := by
  refine Subtype.ext ((highestExchange_σ hq hs 2 1 0 lineVector_mem).trans ?_)
  rw [adjacentOperator_pairEquiv, braiding_lineVector hq, map_smul, TensorProduct.tmul_smul]
  rfl

/-- The parameters `q = 2` and `s = 3` over the rational numbers are generic. -/
theorem generic_two_three : (∀ m : ℕ, m ≠ 0 → Units.mk0 (2 : ℚ) two_ne_zero ^ m ≠ 1) ∧
    ∀ j : ℕ, GenericVerma.lowerCoeff (Units.mk0 (2 : ℚ) two_ne_zero)
      (Units.mk0 3 three_ne_zero) j ≠ 0 := by
  have hq (m : ℕ) (hm : m ≠ 0) : Units.mk0 (2 : ℚ) two_ne_zero ^ m ≠ 1 := fun h =>
    (one_lt_pow₀ (one_lt_two (α := ℚ)) hm).ne' (congrArg Units.val h)
  refine ⟨hq, fun j hj => ?_⟩
  have h : (3 : ℚ) ^ 2 = 2 ^ (2 * j) :=
    congrArg Units.val ((GenericVerma.lowerCoeff_eq_zero_iff hq j).1 hj)
  have h1 : 3 ^ 2 = 2 ^ (2 * j) := by exact_mod_cast h
  cases j with
  | zero => simp at h1
  | succ j =>
    rw [Nat.mul_succ, pow_add] at h1
    omega

end Verma

end Published3.QuantumGroup.SingularExchangeTest
