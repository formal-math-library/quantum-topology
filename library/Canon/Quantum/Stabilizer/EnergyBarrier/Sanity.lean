import Canon.Quantum.Stabilizer.EnergyBarrier
import Canon.Quantum.Stabilizer.Sanity
import Canon.Lemmas.Quantum.Stabilizer.Correctable

/-!
# Tests for the energy barrier of a stabilizer code

* For the Hamiltonian `-∑ g i` the energy of `P ψ`, with `ψ` a code state, is `-N + ε(P)`.
* On the code of `XXXX` and `ZZZZ` single flips cost `2` or `4` and the logical operator `XXII`
  costs `0`; the energy barrier is `2`, and it is `4` when both generators are listed twice,
  although the group is the same.
* On the code on five qubits the barrier is `2` although every walk to a logical operator has two
  points of positive cost.
* A jump by two qubits is no walk; a code without logical operators has barrier `⊤`.
-/

namespace Quantum

namespace EnergyBarrierTest

open StabilizerTest

/-- `σˣ` on the first of four qubits. -/
noncomputable def flip : unitary (QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4)) :=
  pauliOp 0 ![1, 0, 0, 0] 0

/-- `σˣ σˣ` on the first two of four qubits. -/
noncomputable def flips : unitary (QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4)) :=
  pauliOp 0 ![1, 1, 0, 0] 0

/-- The walk `I`, `XIII`, `XXII`. -/
noncomputable def flipWalk : Fin 3 → unitary (QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4)) :=
  ![1, flip, flips]

/-- The generators `XXXX` and `ZZZZ`, each listed twice. -/
noncomputable def fourGenTwice : Fin 4 → unitary (QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4)) :=
  ![pauliOp 0 1 0, pauliOp 0 1 0, pauliOp 0 0 1, pauliOp 0 0 1]

theorem eq_zero_of_add_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : QubitSpace ι →L[ℂ] QubitSpace ι} (h : O + O = 0) : O = 0 := by
  ext v w
  have h1 := congrArg (fun T : QubitSpace ι →L[ℂ] QubitSpace ι => (T v).ofLp w) h
  simp only [add_apply, WithLp.ofLp_add, Pi.add_apply, zero_apply, WithLp.ofLp_zero,
    Pi.zero_apply] at h1 ⊢
  linear_combination h1 / 2

theorem anticommute_iff_not_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hP : P ∈ pauliGroup ι)
    (hQ : Q ∈ pauliGroup ι) :
    (P : QubitSpace ι →L[ℂ] QubitSpace ι) * Q = -((Q : QubitSpace ι →L[ℂ] QubitSpace ι) * P) ↔
      ¬Commute P Q := by
  constructor
  · intro h hc
    have hc' : (P : QubitSpace ι →L[ℂ] QubitSpace ι) * Q = Q * P := congrArg Subtype.val hc.eq
    have h0 := eq_zero_of_add_self (eq_neg_iff_add_eq_zero.mp (hc'.symm.trans h))
    rw [← Submonoid.coe_mul] at h0
    have h1 := congrArg (fun O => star ((Q * P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
      QubitSpace ι →L[ℂ] QubitSpace ι) * O) h0
    simp only [Unitary.coe_star_mul_self, mul_zero] at h1
    have h3 := congrArg (fun O : QubitSpace ι →L[ℂ] QubitSpace ι =>
      (O (EuclideanSpace.single 0 1)).ofLp 0) h1
    simp at h3
  · intro hc
    have h := congrArg Subtype.val ((commute_or_anticommute hP hQ).resolve_left hc)
    exact h.trans (neg_one_mul ((Q : QubitSpace ι →L[ℂ] QubitSpace ι) * P))

theorem energyCost_eq_card {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x z : Fin N → ι → ZMod 2) (a : ℕ) (x' z' : ι → ZMod 2) :
    energyCost (fun i => pauliOp 0 (x i) (z i)) (pauliOp a x' z') =
      2 * (Finset.univ.filter fun i => ¬(z i ⬝ᵥ x' + z' ⬝ᵥ x i = 0)).card := by
  rw [energyCost, ← Set.ncard_coe_finset]
  congr 2
  ext i
  simp only [Set.mem_ofPred_eq,
    anticommute_iff_not_commute (pauliOp_mem 0 (x i) (z i)) (pauliOp_mem a x' z'),
    commute_pauliOp_iff]
  simp

/-- On one generator: `σᶻ` is violated by `σˣ` and by no phase. -/
theorem energyCost_one_qubit :
    energyCost ![pauliOp 0 (0 : Fin 1 → ZMod 2) 1] (pauliOp 0 1 0) = 2 ∧
      energyCost ![pauliOp 0 (0 : Fin 1 → ZMod 2) 1] (pauliOp 3 0 0) = 0 := by
  have h : (![pauliOp 0 (0 : Fin 1 → ZMod 2) 1] : Fin 1 → _) =
      fun i => pauliOp 0 (![(0 : Fin 1 → ZMod 2)] i) (![(1 : Fin 1 → ZMod 2)] i) := by
    funext i
    fin_cases i
    rfl
  rw [h, energyCost_eq_card, energyCost_eq_card]
  decide

theorem fourGen_eq : fourGen =
    fun i => pauliOp 0 (![(1 : Fin 4 → ZMod 2), 0] i) (![(0 : Fin 4 → ZMod 2), 1] i) := by
  funext i
  fin_cases i <;> rfl

theorem fourGenTwice_eq : fourGenTwice = fun i =>
    pauliOp 0 (![(1 : Fin 4 → ZMod 2), 1, 0, 0] i) (![(0 : Fin 4 → ZMod 2), 0, 1, 1] i) := by
  funext i
  fin_cases i <;> rfl

/-- `σˣ` on one qubit violates `ZZZZ`, `σʸ` violates both generators, `XXII` violates none. -/
theorem energyCost_four :
    energyCost fourGen flip = 2 ∧
      energyCost fourGen (pauliOp 1 ![1, 0, 0, 0] ![1, 0, 0, 0]) = 4 ∧
      energyCost fourGen flips = 0 := by
  rw [flip, flips, fourGen_eq, energyCost_eq_card, energyCost_eq_card,
    energyCost_eq_card]
  decide

/-- For a code state `ψ` and a Pauli operator `P` the energy of `P ψ` for `-∑ g i` is
`-N + ε(P)`. -/
theorem hamiltonian_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (g : Fin N → unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (hS : IsStabilizerGroup (Subgroup.closure (Set.range g)))
    {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hP : P ∈ pauliGroup ι) {ψ : QubitSpace ι}
    (hψ : ψ ∈ stabilizerCodeSpace (Subgroup.closure (Set.range g))) :
    (-∑ i, (g i : QubitSpace ι →L[ℂ] QubitSpace ι)) ((P : QubitSpace ι →L[ℂ] QubitSpace ι) ψ) =
      (-(N : ℂ) + (energyCost g P : ℂ)) • (P : QubitSpace ι →L[ℂ] QubitSpace ι) ψ := by
  classical
  have hg := (mem_codeSpace_closure_iff g ψ).mp hψ
  have h : ∀ i, (g i : QubitSpace ι →L[ℂ] QubitSpace ι) ((P : QubitSpace ι →L[ℂ] QubitSpace ι) ψ) =
      (1 - 2 * if ¬Commute (g i) P then (1 : ℂ) else 0) •
        (P : QubitSpace ι →L[ℂ] QubitSpace ι) ψ := by
    intro i
    by_cases hc : Commute (g i) P
    · rw [if_neg (not_not.mpr hc), mul_zero, sub_zero, one_smul, ← mul_apply_eq_comp,
        ← Submonoid.coe_mul, hc.eq, Submonoid.coe_mul, mul_apply_eq_comp, hg i]
    · rcases commute_or_anticommute (hS.le_pauliGroup (Subgroup.subset_closure ⟨i, rfl⟩)) hP
        with h | h
      · exact absurd h hc
      rw [if_pos hc, show (1 : ℂ) - 2 * 1 = -1 by ring]
      have h1 := congrArg (fun U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) =>
        (U : QubitSpace ι →L[ℂ] QubitSpace ι) ψ) h
      simp only [Submonoid.coe_mul, mul_apply_eq_comp, hg i] at h1
      refine h1.trans (Eq.trans ?_ (neg_one_smul ℂ _).symm)
      rfl
  have hset : energyCost g P = 2 * (Finset.univ.filter fun i => ¬Commute (g i) P).card := by
    rw [energyCost, ← Set.ncard_coe_finset]
    congr 2
    ext i
    simp only [Set.mem_ofPred_eq,
      anticommute_iff_not_commute (hS.le_pauliGroup (Subgroup.subset_closure ⟨i, rfl⟩)) hP]
    simp
  rw [neg_apply, sum_apply, Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_smul, ← neg_smul]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, hset]
  simp
  ring

/-- `I`, `XIII`, `XXII` is a walk from `I` to `XXII`. -/
theorem isPauliWalk_flipWalk : IsPauliWalk flipWalk 1 flips := by
  have hmem : ∀ t, flipWalk t ∈ pauliGroup (Fin 4) := by
    intro t
    fin_cases t
    · exact one_mem _
    · exact pauliOp_mem _ _ _
    · exact pauliOp_mem _ _ _
  have hsteps : ∀ t : Fin 2, weight (((flipWalk t.castSucc)⁻¹ * flipWalk t.succ :
      unitary (QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4))) :
        QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4)) ≤ 1 := by
    have hinv : flip⁻¹ = flip := inv_eq_of_mul_eq_one_right (by
      rw [flip, pauliOp_mul, ← pauliOp_zero, pauliOp_eq_iff]
      decide)
    intro t
    fin_cases t
    · simp only [flipWalk, Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, one_mul, flip, weight_pauliOp]
      decide
    · change weight ((flip⁻¹ * flips : unitary (QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4))) :
        QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4)) ≤ 1
      rw [hinv, flip, flips, pauliOp_mul, weight_pauliOp]
      decide
  exact ⟨rfl, rfl, hmem, hsteps⟩

/-- Jumping from `I` to `XXII` in one step is no walk. -/
theorem not_isPauliWalk_jump : ¬IsPauliWalk (![1, flips] : Fin 2 → _) 1 flips := by
  rintro ⟨-, -, -, hs⟩
  have h := hs 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    inv_one, one_mul, flips, weight_pauliOp] at h
  revert h
  decide

/-- A walk must end at its target. -/
theorem not_isPauliWalk_flipWalk : ¬IsPauliWalk flipWalk 1 flip := by
  rintro ⟨-, h, -, -⟩
  have he : flips = flip := h
  rw [flips, flip, pauliOp_eq_iff] at he
  exact absurd he.2.1 (by decide)

/-- A walk must start at its starting point. -/
theorem not_isPauliWalk_flipWalk_start : ¬IsPauliWalk flipWalk flip flips := by
  rintro ⟨h, -, -, -⟩
  have he : (1 : unitary (QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4))) = flip := h
  rw [flip, ← pauliOp_zero, pauliOp_eq_iff] at he
  exact absurd he.2.1 (by decide)

/-- Turned around, the walk leads from `XXII` back to the identity. -/
theorem isPauliWalk_flipWalk_rev : IsPauliWalk (![flips, flip, 1] : Fin 3 → _) flips 1 := by
  refine ⟨rfl, rfl, fun t => ?_, fun t => ?_⟩
  · fin_cases t
    · exact pauliOp_mem _ _ _
    · exact pauliOp_mem _ _ _
    · exact one_mem _
  · have h1 : flips⁻¹ = flips := inv_eq_of_mul_eq_one_right (by
      rw [flips, pauliOp_mul, ← pauliOp_zero, pauliOp_eq_iff]
      decide)
    have h2 : flip⁻¹ = flip := inv_eq_of_mul_eq_one_right (by
      rw [flip, pauliOp_mul, ← pauliOp_zero, pauliOp_eq_iff]
      decide)
    fin_cases t
    · change weight ((flips⁻¹ * flip : unitary (QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4))) :
        QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4)) ≤ 1
      rw [h1, flip, flips, pauliOp_mul, weight_pauliOp]
      decide
    · change weight ((flip⁻¹ * 1 : unitary (QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4))) :
        QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4)) ≤ 1
      rw [h2, mul_one, flip, weight_pauliOp]
      decide

/-- Standing still is a walk to the identity. -/
theorem isPauliWalk_const :
    IsPauliWalk (fun _ : Fin 2 => (1 : unitary (QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1)))) 1
      1 := by
  refine ⟨rfl, rfl, fun _ => one_mem _, fun t => ?_⟩
  rw [show ((1 : unitary (QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1)))⁻¹ * 1) =
    pauliOp 0 0 0 by rw [inv_one, one_mul, pauliOp_zero], weight_pauliOp]
  decide

/-- One `σʸ` flip is a single step of a walk: both bits of the one qubit change. -/
theorem isPauliWalk_yStep :
    IsPauliWalk (![1, pauliOp 1 ![1, 0] ![1, 0]] :
      Fin 2 → unitary (QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2))) 1
      (pauliOp 1 ![1, 0] ![1, 0]) := by
  refine ⟨rfl, rfl, fun t => ?_, fun t => ?_⟩
  · fin_cases t
    · exact one_mem _
    · exact pauliOp_mem _ _ _
  · fin_cases t
    simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, inv_one, one_mul, weight_pauliOp]
    decide

/-- Standing still reaches no `σˣ`. -/
theorem not_isPauliWalk_const :
    ¬IsPauliWalk (fun _ : Fin 2 => (1 : unitary (QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1)))) 1
      (pauliOp 0 (1 : Fin 1 → ZMod 2) 0) := by
  rintro ⟨-, h, -, -⟩
  have he : pauliOp 0 (0 : Fin 1 → ZMod 2) 0 = pauliOp 0 1 0 := by
    rw [pauliOp_zero]
    exact h
  exact absurd (congrFun ((pauliOp_eq_iff _ _ _ _ _ _).mp he).2.1 0) (by decide)

/-- Two flips at once are no step of a walk. -/
theorem not_isPauliWalk_two_flips :
    ¬IsPauliWalk (![1, pauliOp 0 ![1, 1] 0] :
      Fin 2 → unitary (QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2))) 1 (pauliOp 0 ![1, 1] 0) := by
  rintro ⟨-, -, -, hs⟩
  have h := hs 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    inv_one, one_mul, weight_pauliOp] at h
  revert h
  decide

theorem closure_fourGenTwice :
    Subgroup.closure (Set.range fourGenTwice) = Subgroup.closure (Set.range fourGen) := by
  congr 1
  ext P
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [⟨0, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨1, rfl⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩]

/-- A walk to a nontrivial logical operator of `XXXX` and `ZZZZ` passes a Pauli operator on exactly
one qubit. -/
theorem exists_weight_one_of_walk {T : ℕ}
    {γ : Fin (T + 1) → unitary (QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4))}
    {P : unitary (QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4))}
    (hP : IsNontrivialLogical (Subgroup.closure (Set.range fourGen)) P) (hw : IsPauliWalk γ 1 P) :
    ∃ (t : Fin (T + 1)) (a : ℕ) (x z : Fin 4 → ZMod 2), γ t = pauliOp a x z ∧
      (Finset.univ.filter fun j => x j ≠ 0 ∨ z j ≠ 0).card = 1 := by
  obtain ⟨h0, hend, hmem, hstep⟩ := hw
  by_contra hne
  push Not at hne
  have key : ∀ t, ∃ a, γ t = pauliOp a 0 0 := by
    intro t
    induction t using Fin.induction with
    | zero => exact ⟨0, by rw [h0, pauliOp_zero]⟩
    | succ t ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨c, x, z, hq⟩ := (mem_pauliGroup_iff _).mp
        (mul_mem (inv_mem (hmem t.castSucc)) (hmem t.succ))
      have hs := hstep t
      rw [hq, weight_pauliOp] at hs
      have hsucc : γ t.succ = pauliOp (a + c) x z := by
        rw [← mul_inv_cancel_left (γ t.castSucc) (γ t.succ), hq, ha, pauliOp_mul]
        simp
      have h1 := hne t.succ _ x z hsucc
      have h2 : (Finset.univ.filter fun j => x j ≠ 0 ∨ z j ≠ 0).card = 0 := by omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h2
      obtain rfl : x = 0 := funext fun j => by simpa using (not_or.mp (h2 (Finset.mem_univ j))).1
      obtain rfl : z = 0 := funext fun j => by simpa using (not_or.mp (h2 (Finset.mem_univ j))).2
      exact ⟨_, hsucc⟩
  obtain ⟨a, ha⟩ := key (Fin.last T)
  refine hP.2.2 ⟨a, 1, one_mem _, ?_⟩
  rw [← hend, ha, coe_pauliOp, pauliXString_zero, pauliZString_zero, one_mul]
  rfl

/-- A one-qubit Pauli operator violates a member of each family listing `XXXX` and `ZZZZ`. -/
theorem four_weight_one : ∀ x z : Fin 4 → ZMod 2,
    (Finset.univ.filter fun j => x j ≠ 0 ∨ z j ≠ 0).card = 1 →
      1 ≤ (Finset.univ.filter fun i : Fin 2 =>
        ¬((![(0 : Fin 4 → ZMod 2), 1] i) ⬝ᵥ x + z ⬝ᵥ (![(1 : Fin 4 → ZMod 2), 0] i) = 0)).card ∧
      2 ≤ (Finset.univ.filter fun i : Fin 4 =>
        ¬((![(0 : Fin 4 → ZMod 2), 0, 1, 1] i) ⬝ᵥ x +
          z ⬝ᵥ (![(1 : Fin 4 → ZMod 2), 1, 0, 0] i) = 0)).card := by
  decide

/-- The energy barrier of `XXXX` and `ZZZZ` is `2`. -/
theorem energyBarrier_fourGen : energyBarrier fourGen = 2 := by
  refine le_antisymm ?_ (le_iInf₂ fun E hE => ?_)
  · refine iInf₂_le_of_le 2 ?_ le_rfl
    refine ⟨flips, 2, flipWalk, isNontrivialLogical_four, isPauliWalk_flipWalk, fun t => ?_⟩
    fin_cases t
    · change energyCost fourGen 1 ≤ 2
      rw [← pauliOp_zero, fourGen_eq, energyCost_eq_card]
      decide
    · exact energyCost_four.1.le
    · exact (le_of_eq energyCost_four.2.2).trans (Nat.zero_le _)
  · obtain ⟨P, T, γ, hP, hw, hE⟩ := hE
    obtain ⟨t, a, x, z, ht, hc⟩ := exists_weight_one_of_walk hP hw
    have h := hE t
    rw [ht, fourGen_eq, energyCost_eq_card] at h
    exact_mod_cast (Nat.mul_le_mul_left 2 (four_weight_one x z hc).1).trans h

/-- With each generator listed twice the group is the same and the energy barrier is `4`. -/
theorem energyBarrier_fourGenTwice : energyBarrier fourGenTwice = 4 := by
  refine le_antisymm ?_ (le_iInf₂ fun E hE => ?_)
  · refine iInf₂_le_of_le 4 ?_ le_rfl
    refine ⟨flips, 2, flipWalk, closure_fourGenTwice ▸ isNontrivialLogical_four,
      isPauliWalk_flipWalk, fun t => ?_⟩
    fin_cases t
    · change energyCost fourGenTwice 1 ≤ 4
      rw [← pauliOp_zero, fourGenTwice_eq, energyCost_eq_card]
      decide
    · change energyCost fourGenTwice flip ≤ 4
      rw [flip, fourGenTwice_eq, energyCost_eq_card]
      decide
    · change energyCost fourGenTwice flips ≤ 4
      rw [flips, fourGenTwice_eq, energyCost_eq_card]
      decide
  · obtain ⟨P, T, γ, hP, hw, hE⟩ := hE
    rw [closure_fourGenTwice] at hP
    obtain ⟨t, a, x, z, ht, hc⟩ := exists_weight_one_of_walk hP hw
    have h := hE t
    rw [ht, fourGenTwice_eq, energyCost_eq_card] at h
    exact_mod_cast (Nat.mul_le_mul_left 2 (four_weight_one x z hc).2).trans h

/-- Standing still at a phase that is no fourth root of unity is no walk: walks stay inside the
Pauli group. -/
theorem not_isPauliWalk_oddPhase : ¬IsPauliWalk (fun _ : Fin 2 =>
    (oddPhase : unitary (QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1)))) oddPhase oddPhase :=
  fun h => oddPhase_notMem (h.2.2.1 0)

/-- Some Pauli operator of two qubits is more than one step away from the identity. -/
theorem exists_not_isPauliWalk_step :
    ∃ P ∈ pauliGroup (Fin 2), ¬IsPauliWalk
      (![1, P] : Fin 2 → unitary (QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2))) 1 P :=
  ⟨_, pauliOp_mem _ _ _, not_isPauliWalk_two_flips⟩

/-- Some Pauli operator is not reached by standing still. -/
theorem exists_not_isPauliWalk_const :
    ∃ P ∈ pauliGroup (Fin 1), ¬IsPauliWalk
      (fun _ : Fin 2 => (1 : unitary (QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1)))) 1 P :=
  ⟨_, pauliOp_mem _ _ _, not_isPauliWalk_const⟩

/-- The identity violates no generator. -/
theorem energyCost_identity :
    ∀ g : Fin 1 → unitary (QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1)), energyCost g 1 = 0 := by
  intro g
  rw [energyCost, mul_eq_zero]
  refine Or.inr ((Set.ncard_eq_zero).mpr (Set.eq_empty_iff_forall_notMem.mpr fun i hi => ?_))
  have h0 : (g i : QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1)) = 0 := by
    have h := eq_neg_iff_add_eq_zero.mp hi
    rw [OneMemClass.coe_one, mul_one, one_mul] at h
    exact eq_zero_of_add_self h
  have h1 := Unitary.coe_star_mul_self (g i)
  rw [h0, mul_zero] at h1
  have h3 := congrArg (fun O : QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1) =>
    (O (EuclideanSpace.single 0 1)).ofLp 0) h1
  simp at h3

/-- Some family of generators on four qubits has energy barrier `2`. -/
theorem exists_energyBarrier_eq_two :
    ∃ g : Fin 2 → unitary (QubitSpace (Fin 4) →L[ℂ] QubitSpace (Fin 4)), energyBarrier g = 2 :=
  ⟨fourGen, energyBarrier_fourGen⟩

/-- One qubit with the stabilizer `Z` has no logical operator, so its barrier is `⊤`. -/
theorem energyBarrier_z :
    energyBarrier ![pauliOp 0 (0 : Fin 1 → ZMod 2) 1] = ⊤ := by
  simp only [energyBarrier, iInf_eq_top]
  rintro E ⟨P, T, γ, hP, -⟩
  exfalso
  obtain ⟨a, x, z, rfl⟩ := (mem_pauliGroup_iff _).mp hP.1
  have hz : pauliOp 0 (0 : Fin 1 → ZMod 2) 1 ∈
      Subgroup.closure (Set.range ![pauliOp 0 (0 : Fin 1 → ZMod 2) 1]) :=
    Subgroup.subset_closure ⟨0, rfl⟩
  have hc := hP.2.1 _ hz
  rw [commute_pauliOp_iff] at hc
  obtain rfl : x = 0 := by
    clear hP hz
    revert hc
    revert x z
    decide
  rcases (by decide : ∀ w : Fin 1 → ZMod 2, w = 0 ∨ w = 1) z with rfl | rfl
  · exact not_isNontrivialLogical_phase _ a hP
  · exact hP.2.2 ⟨a, _, hz, by rw [coe_pauliOp, coe_pauliOp, pow_zero, one_smul]⟩

/-! ### Five qubits: the largest cost along a walk, not their sum -/

/-- The number of qubits that a bit pattern meets. -/
def bitCount {ι : Type*} [Fintype ι] (v : ι → ZMod 2 × ZMod 2) : ℕ :=
  (Finset.univ.filter fun j => v j ≠ 0).card

/-- The bit patterns of `XZZXI`, `IXZZX`, `XIXZZ` and `ZXIXZ`, which generate the code on five
qubits of distance three. -/
def fiveBits : Fin 4 → Fin 5 → ZMod 2 × ZMod 2 :=
  ![![(1, 0), (0, 1), (0, 1), (1, 0), (0, 0)], ![(0, 0), (1, 0), (0, 1), (0, 1), (1, 0)],
    ![(1, 0), (0, 0), (1, 0), (0, 1), (0, 1)], ![(0, 1), (1, 0), (0, 0), (1, 0), (0, 1)]]

/-- A bit pattern on at most two of the five qubits that commutes with the four generators is
zero. -/
theorem five_light : ∀ v : Fin 5 → ZMod 2 × ZMod 2, v ≠ 0 → bitCount v ≤ 2 →
    ∃ i, SymplecticCode.pairing (Fin 5) (fiveBits i) v ≠ 0 := by
  simp only [SymplecticCode.pairing_apply]
  decide +kernel

/-- A walk from the identity to a Pauli operator on at least `k` qubits passes an operator on
exactly `k` qubits. -/
theorem exists_bitCount_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {T k : ℕ}
    {γ : Fin (T + 1) → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hw : IsPauliWalk γ 1 P)
    (hk : k ≤ bitCount (pauliBits P.1)) : ∃ t, bitCount (pauliBits (γ t).1) = k := by
  obtain ⟨h0, hend, hmem, hstep⟩ := hw
  by_contra hne
  push Not at hne
  have key : ∀ t, bitCount (pauliBits (γ t).1) < k := by
    intro t
    induction t using Fin.induction with
    | zero =>
      have h := hne 0
      rw [h0, Submonoid.coe_one, pauliBits_one] at h ⊢
      simp only [bitCount, Pi.zero_apply, ne_eq, not_true_eq_false, Finset.filter_false,
        Finset.card_empty] at h ⊢
      omega
    | succ t ih =>
      have hm := mul_mem (inv_mem (hmem t.castSucc)) (hmem t.succ)
      have hs := hstep t
      rw [weight, support_eq_pauliBits hm] at hs
      have hsucc : pauliBits (γ t.succ).1 = pauliBits (γ t.castSucc).1 +
          pauliBits ((γ t.castSucc)⁻¹ * γ t.succ).1 := by
        rw [← pauliBits_mul (hmem _) hm, mul_inv_cancel_left]
      have hle : bitCount (pauliBits (γ t.succ).1) ≤ bitCount (pauliBits (γ t.castSucc).1) +
          bitCount (pauliBits ((γ t.castSucc)⁻¹ * γ t.succ).1) := by
        rw [hsucc]
        refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
        intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply]
        intro hj
        by_contra hc
        push Not at hc
        exact hj (by rw [hc.1, hc.2, add_zero])
      have h1 : bitCount (pauliBits ((γ t.castSucc)⁻¹ * γ t.succ).1) ≤ 1 := by
        refine le_trans (le_of_eq ?_) hs
        rw [bitCount, ← Set.ncard_coe_finset]
        simp
      have h2 := hne t.succ
      omega
  have h := key (Fin.last T)
  rw [hend] at h
  omega

/-- Every Pauli operator on one or two of the five qubits anticommutes with a generator. -/
theorem two_le_energyCost_five {Q : unitary (QubitSpace (Fin 5) →L[ℂ] QubitSpace (Fin 5))}
    (hQ : Q ∈ pauliGroup (Fin 5)) (h1 : 1 ≤ bitCount (pauliBits Q.1))
    (h2 : bitCount (pauliBits Q.1) ≤ 2) :
    2 ≤ energyCost (fun i => pauliOfBits (fiveBits i)) Q := by
  obtain ⟨i, hi⟩ := five_light _ (fun h => by simp [h, bitCount] at h1) h2
  refine le_mul_of_one_le_right (Nat.zero_le _) ((Set.ncard_pos).mpr ⟨i, ?_⟩)
  rw [← pauliBits_pauliOfBits (fiveBits i), ne_eq,
    ← commute_iff_pauliBits (pauliOfBits_mem _) hQ] at hi
  exact (mul_eq_neg_one_smul_mul_of_not_commute (pauliOfBits_mem _) hQ hi).trans
    (neg_one_smul ℂ
      ((Q : QubitSpace (Fin 5) →L[ℂ] QubitSpace (Fin 5)) * (pauliOfBits (fiveBits i)).1))

/-- A nontrivial logical operator of the five-qubit code meets at least three qubits. -/
theorem three_le_bitCount_five {P : unitary (QubitSpace (Fin 5) →L[ℂ] QubitSpace (Fin 5))}
    (hP : IsNontrivialLogical
      (Subgroup.closure (Set.range fun i => pauliOfBits (fiveBits i))) P) :
    3 ≤ bitCount (pauliBits P.1) := by
  by_contra h
  have h0 : pauliBits P.1 = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ := five_light _ hne (by omega)
    rw [← pauliBits_pauliOfBits (fiveBits i), ne_eq,
      ← commute_iff_pauliBits (pauliOfBits_mem _) hP.1] at hi
    exact hi (hP.2.1 _ (Subgroup.subset_closure ⟨i, rfl⟩)).symm
  obtain ⟨a, ha⟩ := exists_eq_I_pow_smul_of_pauliBits_eq hP.1 (one_mem _)
    (h0.trans pauliBits_one.symm)
  exact hP.2.2 ⟨a, 1, one_mem _, ha⟩

/-- The bit patterns of `X₁`, `X₁X₂` and `X₁X₂Z₄`, with the qubits numbered from `0`. -/
def fiveSteps : Fin 4 → Fin 5 → ZMod 2 × ZMod 2 :=
  ![fun _ => (0, 0), ![(0, 0), (1, 0), (0, 0), (0, 0), (0, 0)],
    ![(0, 0), (1, 0), (1, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (1, 0), (0, 0), (0, 1)]]

/-- `X₁X₂Z₄` is a nontrivial logical operator of the five-qubit code: it commutes with the four
generators and anticommutes with the logical operator `XXXXX`. -/
theorem isNontrivialLogical_five :
    IsNontrivialLogical (Subgroup.closure (Set.range fun i => pauliOfBits (fiveBits i)))
      (pauliOfBits (fiveSteps 3)) := by
  have hle : ∀ v : Fin 5 → ZMod 2 × ZMod 2,
      (∀ i, SymplecticCode.pairing (Fin 5) (fiveBits i) v = 0) →
      ∀ s ∈ Subgroup.closure (Set.range fun i => pauliOfBits (fiveBits i)),
        Commute (pauliOfBits v) s := by
    intro v hv s hs
    induction hs using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ((commute_iff_pauliBits (pauliOfBits_mem _) (pauliOfBits_mem _)).mpr (by
        rw [pauliBits_pauliOfBits, pauliBits_pauliOfBits]; exact hv i)).symm
    | one => exact Commute.one_right _
    | mul x y _ _ hx hy => exact hx.mul_right hy
    | inv x _ hx => exact hx.inv_right
  refine ⟨pauliOfBits_mem _, hle _ (by simp only [SymplecticCode.pairing_apply]; decide), ?_⟩
  rintro ⟨a, s, hs, h⟩
  have hsmem : s ∈ pauliGroup (Fin 5) :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact pauliOfBits_mem _) hs
  have hc := (commute_iff_pauliBits (pauliOfBits_mem (fun _ => (1, 0))) hsmem).mp
    (hle _ (by simp only [SymplecticCode.pairing_apply]; decide) s hs)
  rw [← pauliBits_I_pow_smul hsmem a, ← h, pauliBits_pauliOfBits, pauliBits_pauliOfBits,
    SymplecticCode.pairing_apply] at hc
  revert hc
  decide

/-- Value. The code on five qubits has energy barrier `2`: the walk `I`, `X₁`, `X₁X₂`, `X₁X₂Z₄`
costs `0`, `2`, `2`, `0`. Every walk to a logical operator has two points of positive cost, so the
costs along it add up to at least `4`: the barrier is the largest of them and not their sum. -/
theorem energyBarrier_five : energyBarrier (fun i => pauliOfBits (fiveBits i)) = 2 := by
  refine le_antisymm ?_ (le_iInf₂ fun E hE => ?_)
  · refine iInf₂_le_of_le 2 ?_ le_rfl
    refine ⟨pauliOfBits (fiveSteps 3), 3, fun t => pauliOfBits (fiveSteps t),
      isNontrivialLogical_five, ⟨?_, rfl, fun t => pauliOfBits_mem _, fun t => ?_⟩, fun t => ?_⟩
    · apply Subtype.ext
      change pauliString _ _ = 1
      rw [← pauliString_zero]
      rfl
    · have hm := mul_mem (inv_mem (pauliOfBits_mem (fiveSteps t.castSucc)))
        (pauliOfBits_mem (fiveSteps t.succ))
      rw [weight, support_eq_pauliBits hm, pauliBits_mul (inv_mem (pauliOfBits_mem _))
        (pauliOfBits_mem _), pauliBits_inv (pauliOfBits_mem _), pauliBits_pauliOfBits,
        pauliBits_pauliOfBits]
      refine le_of_eq_of_le ?_ ((by decide +kernel : ∀ t : Fin 3,
        bitCount (fiveSteps t.castSucc + fiveSteps t.succ) ≤ 1) t)
      rw [bitCount, ← Set.ncard_coe_finset]
      simp
    · refine (Nat.mul_le_mul_left 2 ?_ : _ ≤ 2 * 1)
      refine le_trans (Set.ncard_le_ncard (t := {i |
        SymplecticCode.pairing (Fin 5) (fiveBits i) (fiveSteps t) ≠ 0}) fun i hi => ?_) ?_
      · have hn := (anticommute_iff_not_commute (pauliOfBits_mem _) (pauliOfBits_mem _)).mp hi
        rw [commute_iff_pauliBits (pauliOfBits_mem _) (pauliOfBits_mem _), pauliBits_pauliOfBits,
          pauliBits_pauliOfBits] at hn
        exact hn
      · rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
        simp only [SymplecticCode.pairing_apply]
        revert t
        decide +kernel
  · obtain ⟨P, T, γ, hP, hw, hE⟩ := hE
    obtain ⟨t, ht⟩ := exists_bitCount_eq hw (le_trans (by norm_num) (three_le_bitCount_five hP) :
      1 ≤ bitCount (pauliBits P.1))
    exact_mod_cast (two_le_energyCost_five (hw.2.2.1 t) (by omega) (by omega)).trans (hE t)

end EnergyBarrierTest

end Quantum
