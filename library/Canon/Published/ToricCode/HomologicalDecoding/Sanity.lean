import Canon.Published.ToricCode.HomologicalDecoding
import Canon.Published.ToricCode.SquareLattice
import Canon.ToricCode.RandomBond.Sanity

/-!
# Tests for homological decoding of the toric code

The winding numbers of a cycle do not depend on the cuts at which they are read, and a cycle bounds
exactly when they vanish. For each set of defects a decoder that removes the defects succeeds in
exactly one of the four classes of errors; failure is a logical error of the code. The
probabilities of the four classes add up to `1`, and they are proportional to partition functions of
the random-bond Ising model on the Nishimori line.
-/

namespace Published.ToricCode.HomologicalDecodingTest

open CombinatorialMapB FurtherNotions.RandomBond _root_.ToricCode NoisyMemorySanity RandomBondSanity
open scoped Classical

variable {L : ℕ} [NeZero L]

/-! ### Winding numbers -/

/-- The winding numbers as sums over the edges at the two cuts. -/
theorem windingNumbers_apply (c : EdgeChain L) :
    windingNumbers L c = (∑ x, c (x, 0, 1), ∑ y, c (0, y, 0)) := by
  simp [windingNumbers]

/-- The winding numbers are the crossing numbers with two loops of the dual lattice. -/
theorem windingNumbers_eq (c : EdgeChain L) : windingNumbers L c = (windV c, windH c) := by
  rw [windingNumbers_apply]
  refine Prod.ext ?_ ?_
  · simp [windV, loopV, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp [windH, loopH, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Link: the winding numbers count the edges in the straight cuts between the rows `0` and `1` and
between the columns `0` and `1`. -/
theorem windingNumbers_eq_straightCut (c : EdgeChain L) :
    windingNumbers L c = (straightCut 1 0 ⬝ᵥ c, straightCut 0 0 ⬝ᵥ c) := by
  rw [windingNumbers_apply]
  refine Prod.ext ?_ ?_
  · simp [straightCut, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp [straightCut, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Property: a chain bounds exactly when it is a cycle whose winding numbers vanish. -/
theorem mem_boundaries_iff_windingNumbers (c : EdgeChain L) :
    c ∈ (squareTorus L).boundaries ↔
      (squareTorus L).boundary c = 0 ∧ windingNumbers L c = 0 := by
  rw [mem_boundaries_iff, windingNumbers_eq, Prod.mk_eq_zero, and_comm (a := windV c = 0)]

/-- Value: the straight horizontal cycle crosses the vertical cut once, the straight vertical cycle
the horizontal one. -/
theorem windingNumbers_straight :
    windingNumbers L (horizontalCycle L) = (0, 1) ∧
      windingNumbers L (verticalCycle L) = (1, 0) := by
  obtain ⟨⟨-, a₂, a₃⟩, -, b₂, b₃⟩ := horizontal_verticalCycle (L := L)
  rw [windingNumbers_eq, windingNumbers_eq, a₂, a₃, b₂, b₃]
  exact ⟨rfl, rfl⟩

/-- Property: two cycles are homologous exactly when their winding numbers agree. -/
theorem add_mem_boundaries_iff_windingNumbers {c d : EdgeChain L}
    (hc : (squareTorus L).boundary c = 0) (hd : (squareTorus L).boundary d = 0) :
    c + d ∈ (squareTorus L).boundaries ↔ windingNumbers L c = windingNumbers L d := by
  rw [add_mem_boundaries_iff hc hd, windingNumbers_eq, windingNumbers_eq, Prod.mk.injEq,
    and_comm]

/-- The boundary of a chain at a vertex, as a sum over its four edges. -/
theorem boundary_apply_eq (c : EdgeChain L) (x y : ZMod L) :
    (squareTorus L).boundary c (x, y) =
      c (x, y, 0) + c (x, y, 1) + c (x - 1, y, 0) + c (x, y - 1, 1) := by
  rw [boundary_apply]
  simp [starVec, add_dotProduct, single_dotProduct]
  ring

/-- Property: the winding numbers of a cycle can be read at any column and any row. -/
theorem windingNumbers_eq_of_cycle {c : EdgeChain L} (hc : (squareTorus L).boundary c = 0)
    (x₀ y₀ : ZMod L) : windingNumbers L c = (∑ x, c (x, y₀, 1), ∑ y, c (x₀, y, 0)) := by
  have hx : ∀ x, ∑ y, c (x + 1, y, 0) = ∑ y, c (x, y, 0) := fun x => by
    have h : ∑ y, (squareTorus L).boundary c (x + 1, y) = 0 := by simp [hc]
    simp only [boundary_apply_eq, Finset.sum_add_distrib, add_sub_cancel_right] at h
    have h' : ∑ y, c (x + 1, y - 1, 1) = ∑ y, c (x + 1, y, 1) :=
      (Equiv.subRight (1 : ZMod L)).sum_comp fun y => c (x + 1, y, 1)
    rw [h'] at h
    grind
  have hy : ∀ y, ∑ x, c (x, y + 1, 1) = ∑ x, c (x, y, 1) := fun y => by
    have h : ∑ x, (squareTorus L).boundary c (x, y + 1) = 0 := by simp [hc]
    simp only [boundary_apply_eq, Finset.sum_add_distrib, add_sub_cancel_right] at h
    have h' : ∑ x, c (x - 1, y + 1, 0) = ∑ x, c (x, y + 1, 0) :=
      (Equiv.subRight (1 : ZMod L)).sum_comp fun x => c (x, y + 1, 0)
    rw [h'] at h
    grind
  rw [windingNumbers_apply, eq_of_shift_invariant (fun x => ∑ y, c (x, y, 0)) hx x₀,
    eq_of_shift_invariant (fun y => ∑ x, c (x, y, 1)) hy y₀]

/-- The winding numbers of the straight cycles. -/
theorem windingNumbers_straightCycle (k : ZMod 2 × ZMod 2) :
    windingNumbers L (straightCycle k) = k.swap := by
  rw [windingNumbers_eq, (straightCycle_spec k).2.1, (straightCycle_spec k).2.2, Prod.swap]

/-- Exchanging the two entries of a pair. -/
theorem eq_swap_iff {a b : ZMod 2 × ZMod 2} : a = b.swap ↔ b = a.swap :=
  ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩

/-! ### Failure of recovery -/

/-- Property: when the answer of the decoder removes all defects, recovery fails exactly when the
cycle that is left has a nonzero winding number. -/
theorem recoveryFails_iff_windingNumbers {D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L}
    {e : EdgeChain L}
    (h : (squareTorus L).boundary (D ((squareTorus L).boundary e)) = (squareTorus L).boundary e) :
    RecoveryFails L D e ↔ windingNumbers L (e + D ((squareTorus L).boundary e)) ≠ 0 := by
  rw [RecoveryFails, mem_boundaries_iff_windingNumbers, map_add, h, ZModModule.add_self]
  simp

/-- Property: of the four classes of errors with the same defects, a decoder that removes the
defects corrects exactly one. -/
theorem existsUnique_not_recoveryFails {D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L}
    {e : EdgeChain L}
    (h : (squareTorus L).boundary (D ((squareTorus L).boundary e)) = (squareTorus L).boundary e) :
    ∃! k : ZMod 2 × ZMod 2, ¬RecoveryFails L D (e + straightCycle k) := by
  have hk : ∀ k : ZMod 2 × ZMod 2, ¬RecoveryFails L D (e + straightCycle k) ↔
      k = (windingNumbers L (e + D ((squareTorus L).boundary e))).swap := fun k => by
    have hb : (squareTorus L).boundary (e + straightCycle k) = (squareTorus L).boundary e := by
      rw [map_add, (straightCycle_spec k).1, add_zero]
    rw [recoveryFails_iff_windingNumbers (by rw [hb, h]), hb, add_right_comm, map_add,
      windingNumbers_straightCycle, not_not, CharTwo.add_eq_zero, eq_swap_iff]
  exact ⟨_, (hk _).2 rfl, fun k => (hk k).1⟩

/-- Example: there is a decoder that recovers from every error on fewer than `L / 2` edges. -/
theorem exists_not_recoveryFails :
    ∃ D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L,
      ∀ e, 2 * (EdgeTrail.support e).card < L → ¬RecoveryFails L D e := by
  obtain ⟨D, hD⟩ := exists_decoderPair_half_distance (L := L)
  exact ⟨D.1.1, fun e he h => h (hD e he).1⟩

/-- Non-example: applying no correction fails on the chains that are not sums of boundaries of
faces, and only on these. -/
theorem recoveryFails_zero (e : EdgeChain L) :
    RecoveryFails L (fun _ => 0) e ↔ e ∉ (squareTorus L).boundaries := by
  rw [RecoveryFails, add_zero]

/-- Link: recovery from phase flips fails exactly when the remaining operator is a logical error of
the toric code. -/
theorem recoveryFails_iff_isLogicalError {D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L}
    {e : EdgeChain L}
    (h : (squareTorus L).boundary (D ((squareTorus L).boundary e)) = (squareTorus L).boundary e) :
    RecoveryFails L D e ↔ IsLogicalError L (0, e + D ((squareTorus L).boundary e)) := by
  rw [isLogicalError_iff, map_add, h, ZModModule.add_self]
  simp [RecoveryFails]

/-- Link: a pair of decoders for perfectly measured syndromes fails unless neither of the two
recoveries does, the one on the dual lattice being carried over to the lattice. -/
theorem perfectSyndromeFailureProbability_eq_recoveryFails (p : ℝ)
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    perfectSyndromeFailureProbability L p DX DZ =
      1 - (∑ e with ¬RecoveryFails L DX e, bernoulliWeight p e) *
        ∑ e with ¬RecoveryFails L (crossDecoder DZ) e, bernoulliWeight p e := by
  simp only [RecoveryFails, not_not]
  exact perfectSyndromeFailureProbability_eq p DX DZ

/-! ### The probability of a homology class -/

/-- Property: homologous chains have the same class and so the same probability. -/
theorem classProbability_add (p : ℝ) {z : EdgeChain L} (hz : z ∈ (squareTorus L).boundaries)
    (c : EdgeChain L) : classProbability L p (c + z) = classProbability L p c := by
  rw [classProbability, classProbability, classWeight_add p _ hz, map_add,
    ((mem_boundaries_iff_windingNumbers z).1 hz).1, add_zero]

/-- The weights of the four classes with a given boundary add up to that of the boundary. -/
theorem sum_classWeight (p : ℝ) (c : EdgeChain L) :
    ∑ k : ZMod 2 × ZMod 2, classWeight L p (squareTorus L).boundaries (c + straightCycle k) =
      ∑ e : EdgeChain L with (squareTorus L).boundary e = (squareTorus L).boundary c,
        bernoulliWeight p e := by
  simp only [classWeight, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hmem : ∀ k : ZMod 2 × ZMod 2, e + (c + straightCycle k) ∈ (squareTorus L).boundaries ↔
      (squareTorus L).boundary e = (squareTorus L).boundary c ∧
        k = (windingNumbers L (e + c)).swap := fun k => by
    rw [← add_assoc, mem_boundaries_iff_windingNumbers, map_add, map_add, (straightCycle_spec k).1,
      add_zero, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self, map_add,
      windingNumbers_straightCycle, CharTwo.add_eq_zero, eq_swap_iff]
  simp only [hmem]
  by_cases h : (squareTorus L).boundary e = (squareTorus L).boundary c <;> simp [h]

/-- For `0 < p < 1` every boundary has positive probability. -/
theorem sum_boundary_pos {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (c : EdgeChain L) :
    0 < ∑ e : EdgeChain L with (squareTorus L).boundary e = (squareTorus L).boundary c,
      bernoulliWeight p e :=
  Finset.sum_pos (fun e _ => bernoulliWeight_pos h₀ h₁ e) ⟨c, by simp⟩

/-- Property: the probabilities of the four classes with a given boundary add up to `1`. -/
theorem sum_classProbability {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (c : EdgeChain L) :
    ∑ k : ZMod 2 × ZMod 2, classProbability L p (c + straightCycle k) = 1 := by
  simp only [classProbability, map_add, (straightCycle_spec _).1, add_zero]
  rw [← Finset.sum_div, sum_classWeight, div_self (sum_boundary_pos h₀ h₁ c).ne']

/-- Link: the probability of a class is the share of its partition function of the random-bond Ising
model, on the Nishimori line and with the bonds of the chain reversed, among the four classes. -/
theorem classProbability_mul_sum {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (c : EdgeChain L) :
    classProbability L p c * ∑ k : ZMod 2 × ZMod 2, randomBondPartition L (nishimoriCoupling p)
        (bondSigns L (c + straightCycle k)) =
      randomBondPartition L (nishimoriCoupling p) (bondSigns L c) := by
  have hne : ((p * (1 - p)) ^ L ^ 2 : ℝ) ≠ 0 := (pow_pos (mul_pos h₀ (by linarith)) _).ne'
  refine mul_left_cancel₀ hne ?_
  rw [mul_left_comm, Finset.mul_sum]
  simp only [← two_mul_classWeight h₀ h₁]
  rw [← Finset.mul_sum, sum_classWeight, mul_left_comm, classProbability,
    div_mul_cancel₀ _ (sum_boundary_pos h₀ h₁ c).ne']

/-- Value: without noise only the class of the empty chain occurs. -/
theorem classProbability_zero (c : EdgeChain L) :
    classProbability L 0 c = if c ∈ (squareTorus L).boundaries then 1 else 0 := by
  simp only [classProbability, classWeight, bernoulliWeight_zero, Finset.sum_ite_eq',
    Finset.mem_filter, Finset.mem_univ, true_and, zero_add, map_zero]
  split_ifs with h h' h'
  · exact div_one 1
  · exact absurd ((mem_boundaries_iff_windingNumbers c).1 h).1.symm h'
  · exact zero_div 1
  · exact zero_div 0

/-- Value: at `p = 1/2` the four classes have the same probability. -/
theorem classProbability_half (c : EdgeChain L) : classProbability L (1 / 2) c = 1 / 4 := by
  have h := classProbability_mul_sum (p := 1 / 2) (by norm_num) (by norm_num) c
  simp only [nishimoriCoupling_half.1, randomBondPartition_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, nsmul_eq_mul] at h
  have h2 : (0 : ℝ) < 2 ^ L ^ 2 := by positivity
  push_cast at h
  nlinarith

/-- Link: a decoder succeeds exactly on the class of its answer, so that its probability of success is
the sum over the boundaries of the probability of the boundary times that of the chosen class. -/
theorem sum_not_recoveryFails {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1)
    {D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L}
    (h : ∀ e, (squareTorus L).boundary (D ((squareTorus L).boundary e)) =
      (squareTorus L).boundary e) :
    ∑ e with ¬RecoveryFails L D e, bernoulliWeight p e =
      ∑ d with d ∈ Set.range (squareTorus L).boundary,
        (∑ e : EdgeChain L with (squareTorus L).boundary e = d, bernoulliWeight p e) *
          classProbability L p (D d) := by
  have hd : ∀ d ∈ Finset.univ.filter fun d => d ∈ Set.range (squareTorus L).boundary,
      (∑ e : EdgeChain L with (squareTorus L).boundary e = d, bernoulliWeight p e) *
        classProbability L p (D d) = classWeight L p (squareTorus L).boundaries (D d) := by
    intro d hd
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hd).2
    rw [classProbability, h, mul_div_cancel₀ _ (sum_boundary_pos h₀ h₁ a).ne']
  rw [Finset.sum_congr rfl hd]
  simp only [RecoveryFails, not_not, classWeight, Finset.sum_filter]
  simp_rw [← Finset.sum_filter fun d => d ∈ Set.range (squareTorus L).boundary]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single ((squareTorus L).boundary e)]
  · rintro _ hd hne
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hd).2
    refine if_neg fun hb => hne ?_
    have h0 := ((mem_boundaries_iff_windingNumbers _).1 hb).1
    rwa [map_add, h, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self, eq_comm] at h0
  · exact fun hd => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, e, rfl⟩) hd

/-- Link: a maximum-likelihood decoder answers with a most probable class. -/
theorem classProbability_le {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1)
    {DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L} (h : IsMaximumLikelihoodDecoder L p DX DZ)
    (e : EdgeChain L) :
    classProbability L p e ≤ classProbability L p (DX ((squareTorus L).boundary e)) := by
  rw [classProbability, classProbability, h.1.1]
  exact div_le_div_of_nonneg_right (h.2.1 e) (sum_boundary_pos h₀ h₁ e).le

end Published.ToricCode.HomologicalDecodingTest
