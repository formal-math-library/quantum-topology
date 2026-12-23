/-
Tests for generalized Toffoli gates and reversible circuits.
-/
import Canon.Published3.Quantum.ControlledGate
import Canon.Published3.Quantum.GateOnWires
import Canon.Published3.Quantum.ReversibleCircuit
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.Tactic

/-!
# Tests for reversible circuits

* The gate without controls is the NOT, with one control the controlled NOT, with two the Toffoli
  gate; three controlled NOTs exchange two wires.
* Every permutation of the bit strings of a finite register is computed by a reversible circuit.
* The quantum gate `Λ_k(X)` is the NOT gate controlled `k` times, and on chosen wires of a register
  it acts on the basis vectors as the generalized Toffoli gate.
-/

namespace Published3.Quantum

namespace ReversibleCircuitSanity

variable {ι : Type*} [DecidableEq ι]

/-- The value of a generalized Toffoli gate. -/
theorem generalizedToffoli_apply (C : Finset ι) (t : ι) (x : ι → Bool) :
    generalizedToffoli C t x = Function.update x t (x t ^^ decide (∀ i ∈ C.erase t, x i = true)) :=
  rfl

/-- The wires other than the target keep their bits. -/
theorem generalizedToffoli_apply_of_ne (C : Finset ι) {t i : ι} (h : i ≠ t) (x : ι → Bool) :
    generalizedToffoli C t x i = x i := by
  rw [generalizedToffoli_apply, Function.update_of_ne h]

/-- The target is flipped exactly when all the controls are `1`. -/
theorem generalizedToffoli_apply_ne_iff {C : Finset ι} {t : ι} (ht : t ∉ C) (x : ι → Bool) :
    generalizedToffoli C t x t ≠ x t ↔ ∀ i ∈ C, x i = true := by
  rw [generalizedToffoli_apply, Function.update_self, Finset.erase_eq_of_notMem ht]
  by_cases h : ∀ i ∈ C, x i = true <;> cases x t <;> simp [h]

/-- The gate negates the target when all the controls are `1`. -/
theorem generalizedToffoli_apply_of_forall {C : Finset ι} {t : ι} {x : ι → Bool}
    (h : ∀ i ∈ C.erase t, x i = true) :
    generalizedToffoli C t x = Function.update x t (!x t) := by
  rw [generalizedToffoli_apply, decide_eq_true h, Bool.xor_true]

/-- The gate does nothing when one of the controls is `0`. -/
theorem generalizedToffoli_apply_of_not_forall {C : Finset ι} {t : ι} {x : ι → Bool}
    (h : ¬ ∀ i ∈ C.erase t, x i = true) : generalizedToffoli C t x = x := by
  rw [generalizedToffoli_apply, decide_eq_false h, Bool.xor_false, Function.update_eq_self]

/-- Without controls the gate is the NOT. -/
theorem generalizedToffoli_empty (t : ι) (x : ι → Bool) :
    generalizedToffoli ∅ t x = Function.update x t (!x t) :=
  generalizedToffoli_apply_of_forall (by simp)

/-- With one control it is the controlled NOT `|a, b⟩ ↦ |a, a ⊕ b⟩`. -/
theorem generalizedToffoli_one_control (a b : Bool) :
    generalizedToffoli {(0 : Fin 2)} 1 ![a, b] = ![a, a ^^ b] := by
  revert a b
  decide

/-- With two controls it is the Toffoli gate `|a, b, c⟩ ↦ |a, b, c ⊕ ab⟩`. -/
theorem generalizedToffoli_two_controls (a b c : Bool) :
    generalizedToffoli {(0 : Fin 3), 1} 2 ![a, b, c] = ![a, b, c ^^ (a && b)] := by
  revert a b c
  decide

/-- Three controlled NOTs exchange two wires. -/
theorem reversibleCircuit_swap (a b : Bool) :
    reversibleCircuit [({(0 : Fin 2)}, 1), ({1}, 0), ({0}, 1)] ![a, b] = ![b, a] := by
  revert a b
  decide

/-- The gates act in the order of the list: a NOT on the control before or after a controlled NOT
makes a difference. -/
theorem reversibleCircuit_order :
    reversibleCircuit [(∅, (0 : Fin 2)), ({0}, 1)] ![false, false] = ![true, true] ∧
      reversibleCircuit [({(0 : Fin 2)}, 1), (∅, 0)] ![false, false] = ![true, false] := by
  decide

/-- Circuits one after the other. -/
theorem reversibleCircuit_append (c d : List (Finset ι × ι)) :
    reversibleCircuit (c ++ d) = reversibleCircuit d * reversibleCircuit c := by
  induction c with
  | nil => rw [List.nil_append, reversibleCircuit, mul_one]
  | cons g c ih => rw [List.cons_append, reversibleCircuit, ih, mul_assoc, reversibleCircuit]

/-- The circuit read backwards computes the inverse. -/
theorem reversibleCircuit_reverse (c : List (Finset ι × ι)) :
    reversibleCircuit c.reverse = (reversibleCircuit c)⁻¹ := by
  induction c with
  | nil => rw [List.reverse_nil, reversibleCircuit, inv_one]
  | cons g c ih =>
    rw [List.reverse_cons, reversibleCircuit_append, ih, reversibleCircuit, reversibleCircuit,
      reversibleCircuit, one_mul, mul_inv_rev]
    rfl

/-- The permutations computed by reversible circuits form a group. -/
def circuitGroup (ι : Type*) [DecidableEq ι] : Subgroup (Equiv.Perm (ι → Bool)) where
  carrier := Set.range reversibleCircuit
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨d ++ c, reversibleCircuit_append d c⟩
  inv_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨c.reverse, reversibleCircuit_reverse c⟩

/-- A generalized Toffoli gate is a circuit. -/
theorem generalizedToffoli_mem (C : Finset ι) (t : ι) :
    generalizedToffoli C t ∈ circuitGroup ι :=
  ⟨[(C, t)], rfl⟩

/-- Flipping a bit of one bit string and its image only is a circuit: NOT gates turn the other bits
into `1`, a gate with all controls flips the target, and the NOT gates are undone. -/
theorem swap_update_mem [Fintype ι] (x : ι → Bool) (t : ι) :
    Equiv.swap x (Function.update x t (!x t)) ∈ circuitGroup ι := by
  have key : ∀ s : Finset ι, ∀ x : ι → Bool, (∀ i ∉ s, i ≠ t → x i = true) →
      Equiv.swap x (Function.update x t (!x t)) ∈ circuitGroup ι := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      convert generalizedToffoli_mem Finset.univ t using 1
      refine Equiv.ext fun y => ?_
      by_cases hy : ∀ i ∈ Finset.univ.erase t, y i = true
      · have h1 : ∀ i, i ≠ t → y i = x i := fun i hi =>
          (hy i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)).trans (hx i (by simp) hi).symm
        rw [generalizedToffoli_apply_of_forall hy]
        rcases Bool.eq_or_eq_not (y t) (x t) with h | h
        · have : y = x := funext fun i => if hi : i = t then by rw [hi, h] else h1 i hi
          rw [this, Equiv.swap_apply_left]
        · have h2 : y = Function.update x t (!x t) := funext fun i => by
            by_cases hi : i = t
            · rw [hi, Function.update_self, h]
            · rw [Function.update_of_ne hi, h1 i hi]
          rw [h2, Equiv.swap_apply_right, Function.update_self, Function.update_idem, Bool.not_not,
            Function.update_eq_self]
      · rw [generalizedToffoli_apply_of_not_forall hy]
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · rintro rfl
          exact hy fun i hi => hx i (by simp) (Finset.ne_of_mem_erase hi)
        · rintro rfl
          exact hy fun i hi => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            exact hx i (by simp) (Finset.ne_of_mem_erase hi)
    | insert a s _ ih =>
      intro x hx
      by_cases ha : a = t ∨ x a = true
      · refine ih x fun i hi hit => ?_
        by_cases hia : i = a
        · subst hia
          exact ha.resolve_left hit
        · exact hx i (by simp [hi, hia]) hit
      · rw [not_or] at ha
        have h1 := ih (generalizedToffoli ∅ a x) fun i hi hit => by
          by_cases hia : i = a
          · subst hia
            rw [generalizedToffoli_empty, Function.update_self, Bool.eq_false_of_not_eq_true ha.2]
            rfl
          · rw [generalizedToffoli_apply_of_ne _ hia]
            exact hx i (by simp [hi, hia]) hit
        have h2 := mul_mem (mul_mem (inv_mem (generalizedToffoli_mem ∅ a)) h1)
          (generalizedToffoli_mem ∅ a)
        convert h2 using 1
        have h3 : Function.update (generalizedToffoli ∅ a x) t (!generalizedToffoli ∅ a x t) =
            generalizedToffoli ∅ a (Function.update x t (!x t)) := by
          rw [generalizedToffoli_apply_of_ne _ (Ne.symm ha.1), generalizedToffoli_empty,
            generalizedToffoli_empty, Function.update_of_ne ha.1, Function.update_comm ha.1]
        rw [h3, Equiv.swap_apply_apply]
        group
  exact key Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi

/-- Reversible circuits are universal: every permutation of the bit strings of a finite register is
computed by one. -/
theorem exists_reversibleCircuit [Fintype ι] (σ : Equiv.Perm (ι → Bool)) :
    ∃ c : List (Finset ι × ι), reversibleCircuit c = σ := by
  have hswap : ∀ (s : Finset ι) (x y : ι → Bool), (∀ i ∉ s, x i = y i) →
      Equiv.swap x y ∈ circuitGroup ι := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x y hxy
      rw [funext fun i => hxy i (by simp), Equiv.swap_self]
      exact one_mem _
    | insert a s _ ih =>
      intro x y hxy
      have h1 : Equiv.swap x (Function.update y a (x a)) ∈ circuitGroup ι := ih _ _ fun i hi => by
        by_cases hia : i = a
        · rw [hia, Function.update_self]
        · rw [Function.update_of_ne hia, hxy i (by simp [hi, hia])]
      have h2 : Equiv.swap (Function.update y a (x a)) y ∈ circuitGroup ι := by
        rcases Bool.eq_or_eq_not (x a) (y a) with h | h
        · rw [h, Function.update_eq_self, Equiv.swap_self]
          exact one_mem _
        · rw [h, Equiv.swap_comm]
          exact swap_update_mem y a
      exact SubmonoidClass.swap_mem_trans _ h1 h2
  have hσ : σ ∈ circuitGroup ι := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact one_mem _
    | swap_mul f x y _ hf =>
      exact mul_mem (hswap Finset.univ x y fun i hi => absurd (Finset.mem_univ i) hi) hf
  exact hσ

/-! ### The quantum gate -/

/-- The `k`-controlled NOT flips the last bit when the first `k` bits are all `1`. -/
theorem multiControlledNot_snoc (k : ℕ) (x : Fin k → Bool) (b : Bool) :
    multiControlledNot k (Fin.snoc x b) = Fin.snoc x (b ^^ decide (∀ i, x i = true)) := by
  have h : (∀ i ∈ Finset.univ.erase (Fin.last k), (Fin.snoc x b : Fin (k + 1) → Bool) i = true) ↔
      ∀ i, x i = true := by
    simp [Fin.forall_fin_succ', Fin.castSucc_ne_last]
  by_cases hx : ∀ i, x i = true
  · rw [multiControlledNot, generalizedToffoli_apply_of_forall (h.2 hx), decide_eq_true hx,
      Fin.snoc_last, Bool.xor_true]
    exact Fin.update_snoc_last (α := fun _ => Bool) b x (!b)
  · rw [multiControlledNot, generalizedToffoli_apply_of_not_forall (mt h.1 hx),
      decide_eq_false hx, Bool.xor_false]

/-- The matrix of the `k`-controlled NOT gate. -/
theorem multiControlledNotGate_eq (k : ℕ) :
    ((multiControlledNotGate k).2.1 : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ) =
      Matrix.of fun x y => if x = multiControlledNot k y then 1 else 0 := by
  change (multiControlledNot k)⁻¹.permMatrix ℂ = _
  ext x y
  simp [PEquiv.toMatrix_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]

/-- Without controls the gate is the NOT. -/
theorem multiControlledNotGate_zero (x y : Fin 1 → Bool) :
    (multiControlledNotGate 0).2.1 x y = if x 0 = !y 0 then 1 else 0 := by
  refine (congrFun₂ (multiControlledNotGate_eq 0) x y).trans (if_congr ?_ rfl rfl)
  revert x y
  decide

/-- With one more bit in front, the `k + 1`-controlled NOT is the `k`-controlled NOT when this bit
is `1` and does nothing when it is `0`. -/
theorem multiControlledNot_cons (k : ℕ) (b : Bool) (x : Fin (k + 1) → Bool) :
    multiControlledNot (k + 1) (Fin.cons b x) =
      Fin.cons b (if b then multiControlledNot k x else x) := by
  obtain ⟨u, c, rfl⟩ : ∃ (u : Fin k → Bool) (c : Bool), x = Fin.snoc u c :=
    ⟨Fin.init x, x (Fin.last k), (Fin.snoc_init_self x).symm⟩
  rw [multiControlledNot_snoc]
  have h := multiControlledNot_snoc (k + 1) (Fin.cons b u) c
  rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons] at h
  cases b
  · simpa [Fin.forall_fin_succ] using h
  · simpa [Fin.forall_fin_succ] using h

/-- The `k + 1`-controlled NOT gate is the `k`-controlled one with one more control in front. -/
theorem multiControlledNotGate_succ (k : ℕ) :
    multiControlledNotGate (k + 1) = controlledGate (multiControlledNotGate k) := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ((multiControlledNotGate_eq (k + 1)).trans
    (Eq.trans ?_ (congrArg (controlled (k := k + 1)) (multiControlledNotGate_eq k)).symm))))
  ext x y
  rw [Matrix.of_apply, ← Fin.cons_self_tail x, ← Fin.cons_self_tail y, multiControlledNot_cons,
    controlled, multiplexor, Matrix.of_apply]
  cases h : x 0 <;> cases h' : y 0 <;> simp [Fin.cons_inj, Matrix.one_apply]

/-- On chosen wires of a register the gate acts on the basis vectors as the generalized Toffoli
gate with these wires. -/
theorem gateOnWires_multiControlledNotGate [Fintype ι] (k : ℕ) (w : Fin (k + 1) ↪ ι)
    (x y : ι → Bool) :
    gateOnWires w (multiControlledNotGate k).2.1 x y =
      if x = generalizedToffoli (Finset.univ.map w) (w (Fin.last k)) y then 1 else 0 := by
  have h1 : ∀ j, generalizedToffoli (Finset.univ.map w) (w (Fin.last k)) y (w j) =
      multiControlledNot k (fun j => y (w j)) j := fun j => by
    have h2 : (∀ i ∈ (Finset.univ.map w).erase (w (Fin.last k)), y i = true) ↔
        ∀ j ∈ Finset.univ.erase (Fin.last k), y (w j) = true := by
      rw [← Finset.map_erase, Finset.forall_mem_map]
    by_cases hy : ∀ j ∈ Finset.univ.erase (Fin.last k), y (w j) = true
    · rw [generalizedToffoli_apply_of_forall (h2.2 hy), multiControlledNot,
        generalizedToffoli_apply_of_forall hy]
      by_cases hj : j = Fin.last k
      · rw [hj, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne (w.injective.ne hj)]
    · rw [generalizedToffoli_apply_of_not_forall (mt h2.1 hy), multiControlledNot,
        generalizedToffoli_apply_of_not_forall hy]
  have h3 : x = generalizedToffoli (Finset.univ.map w) (w (Fin.last k)) y ↔
      (∀ i, (∀ j, w j ≠ i) → x i = y i) ∧
        (fun j => x (w j)) = multiControlledNot k fun j => y (w j) := by
    refine ⟨fun h => ⟨fun i hi => ?_, funext fun j => by rw [h, h1]⟩, fun h => funext fun i => ?_⟩
    · rw [h, generalizedToffoli_apply_of_ne _ (hi _).symm]
    · by_cases hi : ∃ j, w j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [h1, ← h.2]
      · rw [h.1 i fun j hj => hi ⟨j, hj⟩,
          generalizedToffoli_apply_of_ne _ fun hj => hi ⟨_, hj.symm⟩]
  refine (congrFun₂ (congrArg (gateOnWires w) (multiControlledNotGate_eq k)) x y).trans ?_
  rw [gateOnWires, Matrix.of_apply, Matrix.of_apply]
  by_cases h : x = generalizedToffoli (Finset.univ.map w) (w (Fin.last k)) y
  · rw [if_pos h, if_pos (h3.1 h).1, if_pos (h3.1 h).2]
  · rw [if_neg h]
    split_ifs with h4 h5
    · exact absurd (h3.2 ⟨h4, h5⟩) h
    · rfl
    · rfl

end ReversibleCircuitSanity

end Published3.Quantum
