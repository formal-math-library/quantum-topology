import Canon.ToricCode.NoisyMemory.Proofs.MemoryDecoder
import Canon.Lemmas.FurtherNotions.ToricCode.MeanWallCost
import Canon.Lemmas.ToricCode.Nishimori
import Canon.ToricCode.RandomBond

/-!
# Optimal decoding of perfect syndromes

A decoder that chooses a most probable class for every syndrome succeeds most often.  In the
coordinates of the lattice of chains, each of the two sectors is decoded as in
`Canon.Lemmas.ToricCode.Nishimori`, and the domain-wall free energy exceeds `M` exactly when the
class of the chain of negative bonds is clear at the level `M`.
-/

open Finset EdgeTrail TorusChain CombinatorialMapB

namespace ToricCode

variable {L : ℕ} [NeZero L]

section Sector

variable {S : Type*} [AddCommGroup S] [Module (ZMod 2) S] [Fintype S] [DecidableEq S]
  (δ : EdgeChain L →ₗ[ZMod 2] S) (B : Submodule (ZMod 2) (EdgeChain L))

open Classical in
/-- The probability that a decoder of one sector succeeds. -/
noncomputable def sectorSuccess (p : ℝ) (D : S → EdgeChain L) : ℝ :=
  ∑ e with e + D (δ e) ∈ B, bernoulliWeight p e

omit [Fintype S] [DecidableEq S] in
/-- Some decoder chooses a most probable class for every syndrome. -/
theorem exists_sectorDecoder_max (p : ℝ) :
    ∃ D : S → EdgeChain L, ∀ e,
      δ (D (δ e)) = δ e ∧ classWeight L p B e ≤ classWeight L p B (D (δ e)) := by
  classical
  have h : ∀ d : S, ∃ c, ∀ e, δ e = d → δ c = d ∧ classWeight L p B e ≤ classWeight L p B c := by
    intro d
    rcases (univ.filter fun e => δ e = d).eq_empty_or_nonempty with h | h
    · exact ⟨0, fun e he => absurd (mem_filter.mpr ⟨mem_univ e, he⟩)
        (by rw [h]; exact notMem_empty e)⟩
    · obtain ⟨c, hc, hmax⟩ := exists_max_image _ (classWeight L p B) h
      exact ⟨c, fun e he => ⟨(mem_filter.mp hc).2, hmax e (by simpa using he)⟩⟩
  choose D hD using h
  exact ⟨D, fun e => hD (δ e) e rfl⟩

omit [Fintype S] in
/-- The decoders of most probable classes succeed at least as often as all others. -/
theorem sectorSuccess_le (hB : ∀ b ∈ B, δ b = 0) {p : ℝ} {D D' : S → EdgeChain L}
    (hD : ∀ e, δ (D (δ e)) = δ e)
    (hmax : ∀ e, classWeight L p B e ≤ classWeight L p B (D (δ e)))
    (hD' : ∀ e, δ (D' (δ e)) = δ e) :
    sectorSuccess δ B p D' ≤ sectorSuccess δ B p D := by
  classical
  have key : ∀ (D : S → EdgeChain L), (∀ e, δ (D (δ e)) = δ e) →
      sectorSuccess δ B p D = ∑ d ∈ univ.image δ, classWeight L p B (D d) := by
    intro D hD
    rw [sectorSuccess, ← sum_fiberwise_of_maps_to (g := δ) (t := univ.image δ)
      fun e _ => mem_image_of_mem _ (mem_univ e)]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨e₀, -, rfl⟩ := mem_image.mp hd
    refine sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
    simp only [filter_filter, mem_filter, mem_univ, true_and]
    refine ⟨fun h => by rw [← h.2]; exact h.1, fun h => ?_⟩
    have he : δ e = δ e₀ := by
      have := hB _ h
      rw [map_add, hD] at this
      rw [← ZModModule.sub_eq_add] at this
      exact sub_eq_zero.mp this
    exact ⟨by rwa [he], he⟩
  rw [key D hD, key D' hD']
  refine sum_le_sum fun d hd => ?_
  obtain ⟨e, -, rfl⟩ := mem_image.mp hd
  have h := hmax (D' (δ e))
  rwa [hD' e] at h

end Sector

/-- The configurations have probability one in all. -/
theorem sum_bernoulliWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ z : ι → ZMod 2, bernoulliWeight p z = 1 := by
  let σ : Finset ι ≃ (ι → ZMod 2) := ⟨chain, support, support_chain, chain_support⟩
  rw [← σ.sum_comp]
  simp [σ, bernoulliWeight_eq_chainWeight, support_chain, sum_chainWeight]

omit [NeZero L] in
/-- Weights are non-negative for a probability. -/
theorem bernoulliWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (z : ι → ZMod 2) : 0 ≤ bernoulliWeight p z :=
  prod_nonneg fun i _ => by split_ifs <;> linarith

/-- Boundaries of faces have no boundary. -/
theorem boundary_eq_zero_of_mem {b : EdgeChain L} (hb : b ∈ (squareTorus L).boundaries) :
    (squareTorus L).boundary b = 0 := by
  obtain ⟨y, hy⟩ := (mem_boundaries_iff b).mp hb
  funext v
  rw [squareTorus_boundary_apply, ← hy, boundary_faceBoundary, Pi.zero_apply]

/-- Coboundaries of vertices have no coboundary. -/
theorem dual_boundary_eq_zero_of_mem {b : EdgeChain L}
    (hb : b ∈ (squareTorus L).dual.boundaries) : (squareTorus L).dual.boundary b = 0 := by
  obtain ⟨y, hy⟩ := (mem_dual_boundaries_iff b).mp hb
  funext v
  rw [squareTorus_dual_boundary_eq, ← hy, boundary_faceBoundary, Pi.zero_apply]

/-- The failure probability of a pair is one minus the product of the two success
probabilities. -/
theorem perfectSyndromeFailureProbability_eq (p : ℝ)
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    perfectSyndromeFailureProbability L p DX DZ =
      1 - sectorSuccess (squareTorus L).boundary (squareTorus L).boundaries p DX *
        sectorSuccess (squareTorus L).dual.boundary (squareTorus L).dual.boundaries p DZ := by
  classical
  rw [eq_sub_iff_add_eq, sectorSuccess, sectorSuccess, perfectSyndromeFailureProbability,
    sum_mul_sum, ← sum_product', add_comm]
  rw [← univ_product_univ, ← filter_product, univ_product_univ,
    sum_filter_add_sum_filter_not, Fintype.sum_prod_type]
  simp [← mul_sum, sum_bernoulliWeight]

/-- Maximum-likelihood decoders exist. -/
theorem exists_isMaximumLikelihoodDecoder (p : ℝ) :
    ∃ DX DZ, IsMaximumLikelihoodDecoder L p DX DZ := by
  obtain ⟨DX, hX⟩ :=
    exists_sectorDecoder_max (squareTorus L).boundary (squareTorus L).boundaries p
  obtain ⟨DZ, hZ⟩ :=
    exists_sectorDecoder_max (squareTorus L).dual.boundary (squareTorus L).dual.boundaries p
  exact ⟨DX, DZ, ⟨fun e => (hX e).1, fun e => (hZ e).1⟩, fun e => (hX e).2, fun e => (hZ e).2⟩

/-- Maximum-likelihood decoders attain the least failure probability. -/
theorem perfectSyndromeFailureProbability_eq_optimal {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L}
    (h : IsMaximumLikelihoodDecoder L p DX DZ) :
    perfectSyndromeFailureProbability L p DX DZ = optimalFailureProbability L p := by
  rw [optimalFailureProbability]
  refine (IsLeast.csInf_eq (a := perfectSyndromeFailureProbability L p DX DZ)
    (s := {r | ∃ D D', IsPerfectSyndromeDecoder L D D' ∧
      perfectSyndromeFailureProbability L p D D' = r}) ⟨⟨DX, DZ, h.1, rfl⟩, ?_⟩).symm
  rintro _ ⟨DX', DZ', h', rfl⟩
  have hnn : ∀ {δ : EdgeChain L →ₗ[ZMod 2] (ZMod L × ZMod L → ZMod 2)} {B D},
      0 ≤ sectorSuccess δ B p D := sum_nonneg fun _ _ => bernoulliWeight_nonneg h0 h1 _
  rw [perfectSyndromeFailureProbability_eq, perfectSyndromeFailureProbability_eq]
  exact sub_le_sub_left (mul_le_mul
    (sectorSuccess_le _ _ (fun _ => boundary_eq_zero_of_mem) h.1.1 h.2.1 h'.1)
    (sectorSuccess_le _ _ (fun _ => dual_boundary_eq_zero_of_mem) h.1.2 h.2.2 h'.2) hnn hnn) _

/-- The chain of the dual lattice crossing the edges of a chain. -/
def dualEquiv (L : ℕ) : EdgeChain L ≃ (Edge L → ZMod 2) :=
  (nestEquiv L).trans
    (Function.Involutive.toPerm (fun z => z ∘ TorusChain.dual) fun z => by
      funext e; simp [dual_dual])

/-- The probability of a chain in the coordinates of the lattice of chains. -/
theorem chainProb_nestEquiv (p : ℝ) (e : EdgeChain L) :
    chainProb p (nestEquiv L e) = bernoulliWeight p e := by
  rw [chainProb, ← bernoulliWeight_eq_chainWeight]
  exact bernoulliWeight_comp p (Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2)) e

/-- The probability of a chain in the coordinates of the dual lattice. -/
theorem chainProb_dualEquiv (p : ℝ) (e : EdgeChain L) :
    chainProb p (dualEquiv L e) = bernoulliWeight p e := by
  rw [← chainProb_nestEquiv p e, chainProb, chainProb, ← bernoulliWeight_eq_chainWeight,
    ← bernoulliWeight_eq_chainWeight]
  exact bernoulliWeight_comp p
    (Function.Involutive.toPerm (TorusChain.dual (L := L)) dual_dual) (nestEquiv L e)

open Classical in
/-- The success of a sector in the coordinates of the lattice of chains. -/
theorem one_sub_sectorSuccess (p : ℝ) (DX : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    1 - sectorSuccess (squareTorus L).boundary (squareTorus L).boundaries p DX =
      ∑ z with Fails (fun d => nestEquiv L (DX d)) z, chainProb p z := by
  rw [sub_eq_iff_eq_add', sectorSuccess, ← sum_bernoulliWeight (ι := ZMod L × ZMod L × Fin 2) p,
    ← sum_filter_add_sum_filter_not univ
      fun e => e + DX ((squareTorus L).boundary e) ∈ (squareTorus L).boundaries]
  congr 1
  refine sum_equiv (nestEquiv L) (fun e => ?_) fun e _ => (chainProb_nestEquiv p e).symm
  have h : EdgeTrail.boundary src tgt (nestEquiv L e) = (squareTorus L).boundary e :=
    funext fun v => (squareTorus_boundary_apply e v).symm
  simp [Fails, mem_boundaries_iff, nestEquiv_add, h]

open Classical in
/-- The success of the other sector in the coordinates of the dual lattice. -/
theorem one_sub_sectorSuccess_dual (p : ℝ)
    (DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    1 - sectorSuccess (squareTorus L).dual.boundary (squareTorus L).dual.boundaries p DZ =
      ∑ z with Fails (fun d => dualEquiv L (DZ fun f => d (-f))) z, chainProb p z := by
  rw [sub_eq_iff_eq_add', sectorSuccess, ← sum_bernoulliWeight (ι := ZMod L × ZMod L × Fin 2) p,
    ← sum_filter_add_sum_filter_not univ
      fun e => e + DZ ((squareTorus L).dual.boundary e) ∈ (squareTorus L).dual.boundaries]
  congr 1
  refine sum_equiv (dualEquiv L) (fun e => ?_) fun e _ => (chainProb_dualEquiv p e).symm
  have h : (fun f => EdgeTrail.boundary src tgt (dualEquiv L e) (-f)) =
      (squareTorus L).dual.boundary e :=
    funext fun f => (squareTorus_dual_boundary_eq e f).symm
  simp [Fails, mem_dual_boundaries_iff, ← h]
  rfl

open Classical in
/-- The unclear classes are at most `1 + exp M` times as likely as the failure of any pair. -/
theorem sum_unclear_le_perfect {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (M : ℝ)
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    ∑ z : Edge L → ZMod 2 with Unclear p M z, chainProb p z ≤
      (1 + Real.exp M) * perfectSyndromeFailureProbability L p DX DZ := by
  refine (sum_unclear_le h0 h1 M fun d => nestEquiv L (DX d)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← one_sub_sectorSuccess, perfectSyndromeFailureProbability_eq]
  refine sub_le_sub_left (mul_le_of_le_one_right
    (sum_nonneg fun _ _ => bernoulliWeight_nonneg h0.le h1.le _) ?_) _
  rw [← sum_bernoulliWeight (ι := ZMod L × ZMod L × Fin 2) p]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ => bernoulliWeight_nonneg h0.le h1.le _

/-- The least failure probability is not negative. -/
theorem optimalFailureProbability_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ optimalFailureProbability L p := by
  obtain ⟨DX, DZ, h⟩ := exists_isMaximumLikelihoodDecoder (L := L) p
  rw [← perfectSyndromeFailureProbability_eq_optimal h0 h1 h]
  exact sum_nonneg fun _ _ =>
    mul_nonneg (bernoulliWeight_nonneg h0 h1 _) (bernoulliWeight_nonneg h0 h1 _)

open Classical in
/-- The least failure probability is at most twice the probability of the unclear classes. -/
theorem optimalFailureProbability_le_two_mul {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    optimalFailureProbability L p ≤
      2 * ∑ z : Edge L → ZMod 2 with Unclear p 0 z, chainProb p z := by
  obtain ⟨D, hD, hF⟩ := exists_decoder_fails_imp_unclear (L := L) le_rfl h0 h1
  set DX : (ZMod L × ZMod L → ZMod 2) → EdgeChain L := fun d => (nestEquiv L).symm (D d)
  set DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L := fun d =>
    (dualEquiv L).symm (D fun v => d (-v))
  have hperf : IsPerfectSyndromeDecoder L DX DZ := by
    refine ⟨fun e => funext fun v => ?_, fun e => funext fun f => ?_⟩
    · have h : (squareTorus L).boundary e = EdgeTrail.boundary src tgt (nestEquiv L e) :=
        funext (squareTorus_boundary_apply e)
      rw [squareTorus_boundary_apply, squareTorus_boundary_apply, Equiv.apply_symm_apply, h, hD]
    · have h : (fun v => (squareTorus L).dual.boundary e (-v)) =
          EdgeTrail.boundary src tgt (dualEquiv L e) :=
        funext fun v => (squareTorus_dual_boundary_eq e (-v)).trans (by rw [neg_neg]; rfl)
      rw [squareTorus_dual_boundary_eq, squareTorus_dual_boundary_eq]
      change EdgeTrail.boundary src tgt (dualEquiv L ((dualEquiv L).symm _)) (-f) =
        EdgeTrail.boundary src tgt (dualEquiv L e) (-f)
      rw [Equiv.apply_symm_apply, h, hD]
  rw [optimalFailureProbability]
  refine (csInf_le ?_ (show perfectSyndromeFailureProbability L p DX DZ ∈
    {r | ∃ D D', IsPerfectSyndromeDecoder L D D' ∧
      perfectSyndromeFailureProbability L p D D' = r} from ⟨DX, DZ, hperf, rfl⟩)).trans ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨_, _, -, rfl⟩
    exact sum_nonneg fun _ _ =>
      mul_nonneg (bernoulliWeight_nonneg h0.le h1.le _) (bernoulliWeight_nonneg h0.le h1.le _)
  rw [perfectSyndromeFailureProbability_eq]
  have hs : ∀ s t U : ℝ, 1 - s ≤ U → 1 - t ≤ U → 0 ≤ 1 - s → 0 ≤ 1 - t → 1 - s * t ≤ 2 * U :=
    fun s t U h h' h₁ h₂ => by nlinarith
  have hle : ∀ D' : (Site L → ZMod 2) → Edge L → ZMod 2, D' = D →
      0 ≤ ∑ z with Fails D' z, chainProb p z ∧ ∑ z with Fails D' z, chainProb p z ≤
        ∑ z : Edge L → ZMod 2 with Unclear p 0 z, chainProb p z := by
    rintro _ rfl
    have hnn : ∀ z : Edge L → ZMod 2, 0 ≤ chainProb p z := fun z =>
      chainWeight_nonneg h0.le h1.le _
    exact ⟨sum_nonneg fun z _ => hnn z, sum_le_sum_of_subset_of_nonneg
      (fun z hz => by simpa using hF z (by simpa using hz)) fun z _ _ => hnn z⟩
  obtain ⟨hX0, hX⟩ := hle _ (funext fun d => by simp [DX] :
    (fun d => nestEquiv L (DX d)) = D)
  obtain ⟨hZ0, hZ⟩ := hle _ (funext fun d => by simp [DZ] :
    (fun d => dualEquiv L (DZ fun f => d (-f))) = D)
  rw [← one_sub_sectorSuccess] at hX0 hX
  rw [← one_sub_sectorSuccess_dual] at hZ0 hZ
  exact hs _ _ _ hX hZ hX0 hZ0

omit [NeZero L] in
/-- The real spin of the bond sign of a chain. -/
theorem cast_bondSigns (c : EdgeChain L) (e : ZMod L × ZMod L × Fin 2) :
    (((bondSigns L c e : ℤˣ) : ℤ) : ℝ) = spin (c e) := by
  unfold bondSigns spin
  split_ifs <;> simp

omit [NeZero L] in
/-- The signs of a sum of chains are the products of the signs. -/
theorem bondSigns_add (c d : EdgeChain L) :
    bondSigns L c * bondSigns L d = bondSigns L (c + d) := by
  funext e
  simp only [Pi.mul_apply, bondSigns, Pi.add_apply]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c e) with a | a <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (d e) with b | b <;>
    simp [a, b, CharTwo.add_self_eq_zero]

/-- On the Nishimori line the partition function is a constant times the class weight. -/
theorem classWeight_eq_partition {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (c : EdgeChain L) :
    TorusChain.classWeight p (nestEquiv L c) = Real.sqrt (p * (1 - p)) ^ Fintype.card (Edge L) *
      randomBondPartition L (nishimoriCoupling p) (bondSigns L c) := by
  have hq : 0 < 1 - p := sub_pos.mpr h1
  have hβ : Real.exp (-2 * nishimoriCoupling p) = p / (1 - p) := by
    rw [nishimoriCoupling, show -2 * (Real.log ((1 - p) / p) / 2) = -Real.log ((1 - p) / p) by
      ring, Real.exp_neg, Real.exp_log (div_pos hq h0), inv_div]
  rw [classWeight_eq_ising h0 h1 hβ, randomBondPartition]
  congr 1
  let σ : (Site L → ℤˣ) ≃ (Site L → ZMod 2) := Equiv.arrowCongr (Equiv.refl _)
    { toFun := fun u => if u = 1 then 0 else 1
      invFun := fun a => if a = 0 then 1 else -1
      left_inv := fun u => by rcases Int.units_eq_one_or u with h | h <;> simp [h]
      right_inv := fun a => by
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with h | h <;> simp [h] }
  have hσ : ∀ (u : Site L → ℤˣ) (f : Site L), spin (σ u f) = ((u f : ℤ) : ℝ) := fun u f => by
    rcases Int.units_eq_one_or (u f) with h | h <;> simp [σ, spin, h]
  rw [← σ.sum_comp]
  refine sum_congr rfl fun u _ => congrArg (fun t => Real.exp (nishimoriCoupling p * t)) ?_
  refine Fintype.sum_equiv (Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2)) _ _ fun e => ?_
  obtain ⟨⟨i, j⟩, b⟩ := e
  simp only [Equiv.prodAssoc_apply, Units.val_mul, Int.cast_mul, cast_bondSigns, hσ,
    nestEquiv_apply, mul_assoc]
  fin_cases b <;> simp [edgeFaces]

omit [NeZero L] in
/-- The three straight cycles represent the three non-trivial classes. -/
theorem nestEquiv_straightCycles :
    nestEquiv L (horizontalCycle L) = rep ![1, 0] ∧
    nestEquiv L (verticalCycle L) = rep ![0, 1] := by
  constructor <;> funext ⟨⟨i, j⟩, b⟩ <;> fin_cases b <;>
    simp [nestEquiv_apply, horizontalCycle, verticalCycle, rep, Prod.ext_iff] <;>
      split_ifs <;> simp_all

/-- The free energy is at most `M` exactly when the class of the bonds is unclear at `M`. -/
theorem not_lt_cheapestDomainWall_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (M : ℝ)
    (c : EdgeChain L) :
    ¬ M < cheapestDomainWall L p (bondSigns L c) ↔ Unclear p M (nestEquiv L c) := by
  have hC : 0 < Real.sqrt (p * (1 - p)) ^ Fintype.card (Edge L) :=
    pow_pos (Real.sqrt_pos.mpr (mul_pos h0 (sub_pos.mpr h1))) _
  have hpos : ∀ τ, 0 < randomBondPartition L (nishimoriCoupling p) τ := fun τ =>
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have key : ∀ d : EdgeChain L,
      Real.log (randomBondPartition L (nishimoriCoupling p) (bondSigns L c)) -
          Real.log (randomBondPartition L (nishimoriCoupling p)
            (bondSigns L c * bondSigns L d)) ≤ M ↔
        TorusChain.classWeight p (nestEquiv L c) ≤
          Real.exp M * TorusChain.classWeight p (nestEquiv L c + nestEquiv L d) := fun d => by
    rw [← Real.log_div (hpos _).ne' (hpos _).ne',
      Real.log_le_iff_le_exp (div_pos (hpos _) (hpos _)),
      div_le_iff₀ (hpos _), ← nestEquiv_add, classWeight_eq_partition h0 h1,
      classWeight_eq_partition h0 h1, bondSigns_add, mul_left_comm (Real.exp M),
      mul_le_mul_iff_right₀ hC]
  rw [not_lt, cheapestDomainWall, min_le_iff, min_le_iff]
  simp only [domainWallFreeEnergy]
  rw [key, key, key, nestEquiv_add,
    nestEquiv_straightCycles.1, nestEquiv_straightCycles.2, ← rep_add]
  have h11 : (![1, 0] + ![0, 1] : Fin 2 → ZMod 2) = ![1, 1] := by decide
  rw [h11, Unclear]
  constructor
  · rintro (h | h | h)
    exacts [⟨_, by decide, h⟩, ⟨_, by decide, h⟩, ⟨_, by decide, h⟩]
  · rintro ⟨k, hk, h⟩
    have : k = ![1, 0] ∨ k = ![0, 1] ∨ k = ![1, 1] :=
      (by decide : ∀ k : Fin 2 → ZMod 2, k ≠ 0 → k = ![1, 0] ∨ k = ![0, 1] ∨ k = ![1, 1]) k hk
    rcases this with rfl | rfl | rfl
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

open Classical in
/-- The probability of a large free energy is one minus that of the unclear classes. -/
theorem sum_lt_cheapestDomainWall {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (M : ℝ) :
    ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2 with M < cheapestDomainWall L p (bondSigns L c),
        bernoulliWeight p c =
      1 - ∑ z : Edge L → ZMod 2 with Unclear p M z, chainProb p z := by
  rw [eq_sub_iff_add_eq, ← sum_bernoulliWeight (ι := ZMod L × ZMod L × Fin 2) p,
    ← sum_filter_add_sum_filter_not univ
      fun c => M < cheapestDomainWall L p (bondSigns L c)]
  congr 1
  refine (sum_equiv (nestEquiv L) (fun c => ?_) fun c _ => (chainProb_nestEquiv p c).symm).symm
  simp [← not_lt_cheapestDomainWall_iff h0 h1 M c]

open Classical Filter Topology in
/-- The model is ordered exactly when the probability of the unclear classes tends to zero at every
level. -/
theorem isNishimoriOrdered_iff_unclear {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    IsNishimoriOrdered p ↔ ∀ M : ℝ, Tendsto (fun n : ℕ =>
      ∑ z : Edge (n + 2) → ZMod 2 with Unclear p M z, chainProb p z) atTop (𝓝 0) := by
  refine (FurtherNotions.ToricCode.isDomainWallOrdered_iff h0 h1).trans (forall_congr' fun M => ?_)
  simp only [sum_lt_cheapestDomainWall h0 h1]
  exact ⟨fun h => by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h,
    fun h => by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h⟩

end ToricCode
