/-
Tests of the eigenspaces of `K_i` and of the bound on the weights.
-/
import Canon.Published3.QuantumGroup.WeightsBelow
import Canon.QuantumGroup.Verma
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.VermaLift
import Canon.Lemmas.QuantumGroup.WeightBasis
import Mathlib

/-!
# Weights of modules over `U_q(𝔤)`, tested

* For the root lattice a weight space is the intersection of the eigenspaces of the `K_i`; the
  generators `E_j` and `F_j` shift the eigenspaces by the Cartan integers.
* The weights of a Verma module lie below its highest weight, and not below the weight under it.
* The generator of the Verma module of highest weight `1` of quantum `𝔰𝔩₂` at `q = 2` has the
  weight `1` and no other.
-/

namespace Published3.WeightsBelowSanity

open _root_.QuantumGroup Published3.QuantumGroup

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
variable {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- A vector lies in the eigenspace when `K_i` multiplies it by `q_i ^ m`. -/
theorem mem_simpleWeightSpace {i : I} {m : ℤ} {v : V} :
    v ∈ simpleWeightSpace q R V i m ↔
      Uq.K k q R (R.root i) • v = (((q ^ C.d i) ^ m : kˣ) : k) • v :=
  Module.End.mem_eigenspace_iff

/-- A vector of the weight `wt` with `wt (α_i) = d i * m` lies in the eigenspace of `K_i` for
`q_i ^ m`. -/
theorem weightSpace_le {wt : Λ →+ ℤ} {i : I} {m : ℤ} (h : wt (R.root i) = (C.d i : ℤ) * m) :
    weightSpace q R V wt ≤ simpleWeightSpace q R V i m := by
  intro v hv
  rw [mem_simpleWeightSpace, hv, h, zpow_mul, zpow_natCast]

/-- The generator `E_j` maps the eigenspace of `K_i` for `q_i ^ m` to that for
`q_i ^ (m + a i j)`. -/
theorem E_smul_mem {i j : I} {m : ℤ} {v : V} (hv : v ∈ simpleWeightSpace q R V i m) :
    Uq.E k q R j • v ∈ simpleWeightSpace q R V i (m + C.cartan i j) := by
  rw [mem_simpleWeightSpace] at hv ⊢
  rw [← mul_smul, Uq.K_mul_E, smul_assoc, mul_smul, hv, smul_comm (Uq.E k q R j), ← mul_smul,
    ← Units.val_mul, R.pairing_root, zpow_mul, zpow_natCast, ← zpow_add, add_comm]

/-- The generator `F_j` maps the eigenspace of `K_i` for `q_i ^ m` to that for
`q_i ^ (m - a i j)`. -/
theorem F_smul_mem {i j : I} {m : ℤ} {v : V} (hv : v ∈ simpleWeightSpace q R V i m) :
    Uq.F k q R j • v ∈ simpleWeightSpace q R V i (m - C.cartan i j) := by
  rw [mem_simpleWeightSpace] at hv ⊢
  rw [← mul_smul, Uq.K_mul_F, smul_assoc, mul_smul, hv, smul_comm (Uq.F k q R j), ← mul_smul,
    ← Units.val_mul, R.pairing_root, ← mul_neg, zpow_mul, zpow_natCast, ← zpow_add, add_comm,
    ← sub_eq_add_neg]

/-- For the root lattice the weight space of the weight with the fundamental coordinates `x` is
the intersection of the eigenspaces of the `K_i` for the `q_i ^ (x i)`. -/
theorem weightSpace_eq_iInf {W : Type*} [AddCommGroup W] [Module k W]
    [Module (Uq k q (RootDatum.rootLattice C)) W]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) W] (x : I → ℤ) :
    weightSpace q (RootDatum.rootLattice C) W (C.weight x) =
      ⨅ i, simpleWeightSpace q (RootDatum.rootLattice C) W i (x i) := by
  have hx : ∀ i, C.weight x (Finsupp.single i 1) = (C.d i : ℤ) * x i := fun i => by
    simp [CartanDatum.weight]
  refine le_antisymm (le_iInf fun i => weightSpace_le (hx i)) fun v hv => ?_
  refine mem_weightSpace_rootLattice_iff.mpr fun i => ?_
  have h := mem_simpleWeightSpace.mp ((Submodule.mem_iInf _).mp hv i)
  rw [hx, zpow_mul, zpow_natCast]
  exact h

/-- The word vector `F_{i_1} ⋯ F_{i_m} v` of a Verma module has the highest weight minus the sum of
the simple roots of the word. -/
theorem prod_F_smul_vermaVac_mem (wt : Λ →+ ℤ) (w : List I) :
    (w.map (Uq.F k q R)).prod • vermaVac q R wt ∈
      weightSpace q R (VermaModuleB q R wt) (wt - (w.map R.pairing).sum) := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_smul, List.sum_nil, sub_zero]
    exact K_smul_vermaVac q R wt
  | cons i w ih =>
    have h := F_smul_mem_weightSpace ih i
    rwa [sub_sub, add_comm (w.map R.pairing).sum, ← List.sum_cons, ← List.map_cons, ← mul_smul,
      ← List.prod_cons, ← List.map_cons] at h

/-- The sum of the simple roots of a word is a combination of simple roots with natural
coefficients. -/
theorem exists_sum_eq (w : List I) :
    ∃ ν : I →₀ ℕ, (w.map R.pairing).sum = ν.sum fun i n => n • R.pairing i := by
  classical
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons i w ih =>
    obtain ⟨ν, hν⟩ := ih
    refine ⟨Finsupp.single i 1 + ν, ?_⟩
    rw [List.map_cons, List.sum_cons, hν, Finsupp.sum_add_index' (by simp)
      (fun a b c => add_smul b c _), Finsupp.sum_single_index (by simp), one_smul]

/-- If `q` is not a root of unity, the weights of a Verma module lie below its highest weight. -/
theorem hasWeightsBelow_vermaModule (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (wt : Λ →+ ℤ) :
    HasWeightsBelow q R (VermaModuleB q R wt) wt := by
  intro wt' h
  by_contra hne
  refine h (weightSpace_eq_bot_of_span_range hq (prod_F_smul_vermaVac_mem wt)
    (VermaModuleB.span_prod_F_smul_vermaVac q R wt) fun w hw => hne ?_)
  obtain ⟨ν, hν⟩ := exists_sum_eq (R := R) w
  exact ⟨ν, hν ▸ hw⟩

/-- A module with a vector of weight `wt + α_i` does not have its weights below `wt`, when no
non-trivial combination of simple roots with natural coefficients vanishes. -/
theorem not_hasWeightsBelow {wt : Λ →+ ℤ} {i : I} {v : V} (hv : v ≠ 0)
    (hwt : v ∈ weightSpace q R V (wt + R.pairing i))
    (hR : ∀ ν : I →₀ ℕ, (ν.sum fun j n => n • R.pairing j) = 0 → ν = 0) :
    ¬ HasWeightsBelow q R V wt := by
  classical
  intro h
  obtain ⟨ν, hν⟩ := h _ fun h0 => hv ((Submodule.mem_bot k).mp (h0 ▸ hwt))
  have h1 := hR (ν + Finsupp.single i 1) <| by
    rw [Finsupp.sum_add_index' (by simp) (fun a b c => add_smul b c _),
      Finsupp.sum_single_index (by simp), one_smul]
    have h2 : R.pairing i = -ν.sum fun j n => n • R.pairing j := by
      rw [← add_right_inj wt, hν, sub_eq_add_neg]
    rw [h2, add_neg_cancel]
  have h2 := DFunLike.congr_fun h1 i
  simp at h2

end General

/-! ### Quantum `𝔰𝔩₂` over `ℚ` at `q = 2` -/

/-- The unit `2` of `ℚ`. -/
noncomputable abbrev two : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- The root lattice datum of `𝔰𝔩₂`. -/
noncomputable abbrev slTwo : LatticeDatum (CartanDatum.rankOne 1 one_pos) (Unit →₀ ℤ) :=
  RootDatum.rootLattice (CartanDatum.rankOne 1 one_pos)

/-- The weight of `𝔰𝔩₂` whose value on the coroot is `n`. -/
noncomputable abbrev slTwoWeight (n : ℤ) : (Unit →₀ ℤ) →+ ℤ :=
  (CartanDatum.rankOne 1 one_pos).weight fun _ => n

/-- The number `2` is not a root of unity. -/
theorem two_pow_ne_one (n : ℕ) (hn : n ≠ 0) : two ^ n ≠ 1 := fun h => by
  have h1 : (2 : ℚ) ^ n = 1 := by simpa using congrArg Units.val h
  exact hn ((pow_eq_one_iff_of_ne_zero hn).mp h1 |>.elim (by norm_num) (by norm_num))

/-- The generator of the Verma module of highest weight `1` lies in the eigenspace of `K` of the
integer `m` exactly for `m = 1`. -/
theorem vermaVac_mem_iff (m : ℤ) :
    vermaVac two slTwo (slTwoWeight 1) ∈
      simpleWeightSpace two slTwo (VermaModuleB two slTwo (slTwoWeight 1)) () m ↔ m = 1 := by
  have h1 : slTwoWeight 1 (slTwo.root ()) = 1 := by
    simp [slTwoWeight, CartanDatum.weight, RootDatum.rootLattice, CartanDatum.rankOne]
  have h2 : two ^ (CartanDatum.rankOne 1 one_pos).d () = two := pow_one two
  rw [mem_simpleWeightSpace, K_smul_vermaVac, h1, h2]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h
  exact (val_zpow_injective two_pow_ne_one
    (h.resolve_right (vermaVac_ne_zero two slTwo (slTwoWeight 1)))).symm

/-- With the symmetrizer `2` the generator of the Verma module of the fundamental weight lies in the
eigenspace of `K` of the integer `1`: there `K` has the eigenvalue `q ^ 2`. -/
theorem vermaVac_mem_of_symmetrizer_two :
    vermaVac two (RootDatum.rootLattice (CartanDatum.rankOne 2 two_pos))
        ((CartanDatum.rankOne 2 two_pos).weight fun _ => 1) ∈
      simpleWeightSpace two (RootDatum.rootLattice (CartanDatum.rankOne 2 two_pos))
        (VermaModuleB two (RootDatum.rootLattice (CartanDatum.rankOne 2 two_pos))
          ((CartanDatum.rankOne 2 two_pos).weight fun _ => 1)) () 1 :=
  weightSpace_le (by simp [CartanDatum.weight, RootDatum.rootLattice]) (K_smul_vermaVac _ _ _)

/-- The weights of the Verma module of highest weight `1` lie below `1`. -/
theorem hasWeightsBelow_slTwo :
    HasWeightsBelow two slTwo (VermaModuleB two slTwo (slTwoWeight 1)) (slTwoWeight 1) :=
  hasWeightsBelow_vermaModule two_pow_ne_one _

/-- The weights of the Verma module of highest weight `1` do not lie below `-1`, the highest weight
less the simple root. -/
theorem not_hasWeightsBelow_slTwo :
    ¬ HasWeightsBelow two slTwo (VermaModuleB two slTwo (slTwoWeight 1))
      (slTwoWeight 1 - slTwo.pairing ()) := by
  refine not_hasWeightsBelow (i := ()) (vermaVac_ne_zero two slTwo (slTwoWeight 1)) ?_ ?_
  · rw [sub_add_cancel]
    exact K_smul_vermaVac two slTwo _
  · intro ν hν
    have h := DFunLike.congr_fun hν (slTwo.root ())
    ext
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    simpa [RootDatum.rootLattice, CartanDatum.rankOne] using h

end Published3.WeightsBelowSanity
