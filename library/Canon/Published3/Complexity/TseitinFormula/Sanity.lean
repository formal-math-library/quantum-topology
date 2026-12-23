/-
Tests of Tseitin's formula of a reversible circuit.
-/
import Canon.Published3.Complexity.SatCount
import Canon.Published3.Complexity.TseitinFormula
import Canon.Published3.Quantum.ReversibleCircuit

/-!
# Tseitin's formula of a reversible circuit, tested

The clauses of a gate hold exactly when the new variable has the value that the gate computes. The
formula of a circuit is satisfiable exactly when the circuit accepts some certificate, and it has as
many satisfying assignments as the circuit has accepted certificates.
-/

namespace Published3.TseitinFormulaSanity

open Std.Sat Published3.Quantum

/-- The clauses of the Toffoli gate, with the controls `0` and `1` and the target `2`. -/
theorem toffoliFormula_two_controls (a b c d : Bool) :
    (toffoliFormula [(0 : Fin 4), 1] 2 3).eval ![a, b, c, d] = (d == (c ^^ (a && b))) := by
  revert a b c d
  decide +kernel

/-- The controlled NOT with its control as certificate and its target as answer accepts the
certificate `1` alone. -/
theorem circuitFormula_controlledNot (a b c : Bool) :
    (circuitFormula [({(0 : Fin 2)}, 1)] {0} 1).eval (Sum.elim ![a, b] ![c]) = (a && !b && c) := by
  revert a b c
  decide +kernel

/-- A NOT on the answer wire leads from `0` to `1`, and a later gate on another wire does not change
this. -/
theorem circuitFormula_not_not :
    (circuitFormula [(∅, (0 : Fin 2)), (∅, 1)] Finset.univ 0).eval
      (Sum.elim ![false, false] ![true, true]) = true := by
  decide +kernel

/-- The clauses of a gate hold exactly when the new variable has the value that the gate computes.
-/
theorem eval_toffoliFormula {α : Type*} (C : List α) (t n : α) (σ : α → Bool) :
    (toffoliFormula C t n).eval σ = (σ n == (σ t ^^ C.all σ)) := by
  have h1 : ((C.flatMap fun c => [[(c, true), (t, false), (n, true)],
      [(c, true), (t, true), (n, false)]]).all fun c => CNF.Clause.eval σ c) =
      (C.all σ || σ n == σ t) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_flatMap, List.all_eq_true, List.all_cons, List.all_nil,
      CNF.Clause.eval_cons, CNF.Clause.eval_nil, Bool.or_eq_true]
    cases σ n <;> cases σ t <;> simp
  have h2 : ∀ b b' : Bool, CNF.Clause.eval σ (C.map (·, false) ++ [(t, b), (n, b')]) =
      (!C.all σ || (σ t == b) || (σ n == b')) := by
    intro b b'
    rw [Bool.eq_iff_iff]
    simp [CNF.Clause.eval, List.any_append, List.any_map, Bool.or_assoc]
  rw [CNF.eval, toffoliFormula, Array.all_append, List.all_toArray, h1]
  simp only [List.all_toArray, List.all_cons, List.all_nil, h2]
  cases σ n <;> cases σ t <;> cases C.all σ <;> rfl

variable {ι : Type*}

/-- The circuit of the first `k + 1` gates is that of the first `k` gates, followed by the next. -/
theorem reversibleCircuit_take_succ [DecidableEq ι] (gates : List (Finset ι × ι)) (k : ℕ)
    (hk : k < gates.length) (x : ι → Bool) :
    reversibleCircuit (gates.take (k + 1)) x =
      generalizedToffoli gates[k].1 gates[k].2 (reversibleCircuit (gates.take k) x) := by
  induction gates generalizing k x with
  | nil => simp at hk
  | cons g gates ih =>
    cases k with
    | zero => simp [reversibleCircuit]
    | succ k =>
      simp only [List.take_succ_cons, reversibleCircuit, Equiv.Perm.coe_mul, Function.comp_apply,
        List.getElem_cons_succ]
      exact ih k (by simpa using hk) _

/-- If all the gates before the `k`-th one have their right outputs, the variable of a wire has the
value that the wire has after `k` gates. -/
theorem apply_wireVariable [DecidableEq ι] (gates : List (Finset ι × ι))
    (σ : ι ⊕ Fin gates.length → Bool) (k : ℕ) (hk : k ≤ gates.length)
    (h : ∀ j : Fin gates.length, j < k → σ (.inr j) =
      reversibleCircuit (gates.take (j + 1)) (fun i => σ (.inl i)) gates[j].2) (i : ι) :
    σ (wireVariable gates k i) = reversibleCircuit (gates.take k) (fun i => σ (.inl i)) i := by
  induction k generalizing i with
  | zero => simp [wireVariable, reversibleCircuit]
  | succ k ih =>
    have hk' : k < gates.length := hk
    rw [wireVariable]
    split_ifs with hi
    · obtain ⟨_, rfl⟩ := hi
      exact h ⟨k, hk'⟩ (by simp)
    · have hne : i ≠ gates[k].2 := fun h' => hi ⟨hk', h'.symm⟩
      rw [ih hk'.le fun j hj => h j (by omega), reversibleCircuit_take_succ _ _ hk']
      exact (Function.update_of_ne hne _ _).symm

/-- If the gates before the `k`-th one have their right outputs, the clauses of this gate hold
exactly when its output is right too. -/
theorem eval_gate_iff [LinearOrder ι] (gates : List (Finset ι × ι))
    (σ : ι ⊕ Fin gates.length → Bool) (k : Fin gates.length)
    (h : ∀ j < k, σ (.inr j) =
      reversibleCircuit (gates.take (j + 1)) (fun i => σ (.inl i)) gates[j].2) :
    (toffoliFormula ((gates[k].1.erase gates[k].2).sort.map (wireVariable gates k))
      (wireVariable gates k gates[k].2) (.inr k)).eval σ = true ↔
      σ (.inr k) = reversibleCircuit (gates.take (k + 1)) (fun i => σ (.inl i)) gates[k].2 := by
  obtain ⟨y, hy⟩ : ∃ y : ι → Bool,
      y = reversibleCircuit (gates.take k) (fun i => σ (.inl i)) := ⟨_, rfl⟩
  have hw : ∀ i, σ (wireVariable gates k i) = y i :=
    fun i => hy ▸ apply_wireVariable gates σ k k.2.le h i
  have hall : ∀ s : Finset ι, (s.sort.map (wireVariable gates k)).all σ =
      decide (∀ i ∈ s, y i = true) := by
    intro s
    rw [Bool.eq_iff_iff]
    simp [hw]
  have hgate : ∀ (C : Finset ι) (t : ι), generalizedToffoli C t y t =
      (y t ^^ decide (∀ i ∈ C.erase t, y i = true)) := fun C t => Function.update_self ..
  rw [eval_toffoliFormula, beq_iff_eq, hw, reversibleCircuit_take_succ _ _ k.2, ← hy, hall]
  exact Iff.of_eq (congrArg _ (hgate _ _).symm)

/-- **What the formula says**: the inputs outside `free` are false, the variables of the gates have
the values that the gates compute from the inputs, and the answer is true. -/
theorem eval_circuitFormula [Fintype ι] [LinearOrder ι] (gates : List (Finset ι × ι))
    (free : Finset ι) (out : ι) (σ : ι ⊕ Fin gates.length → Bool) :
    (circuitFormula gates free out).eval σ = true ↔
      (∀ i ∉ free, σ (.inl i) = false) ∧
      (∀ k : Fin gates.length, σ (.inr k) =
        reversibleCircuit (gates.take (k + 1)) (fun i => σ (.inl i)) gates[k].2) ∧
      reversibleCircuit gates (fun i => σ (.inl i)) out = true := by
  have hfold : ∀ L : List (CNF (ι ⊕ Fin gates.length)),
      (L.foldr (· ++ ·) CNF.empty).eval σ = true ↔ ∀ f ∈ L, f.eval σ = true := by
    intro L
    induction L with
    | nil => simp
    | cons f L ih => simp [ih]
  have hunit : (⟨(freeᶜ.sort.map fun i => [(.inl i, false)]).toArray⟩ :
      CNF (ι ⊕ Fin gates.length)).eval σ = true ↔ ∀ i ∉ free, σ (.inl i) = false := by
    simp [CNF.eval]
  have hout : (⟨#[[(wireVariable gates gates.length out, true)]]⟩ :
      CNF (ι ⊕ Fin gates.length)).eval σ = σ (wireVariable gates gates.length out) := by
    simp [CNF.eval]
  rw [circuitFormula, CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true, hunit,
    hfold, hout, List.forall_mem_map, and_assoc]
  refine and_congr_right fun _ => ?_
  have hgates : (∀ k ∈ List.finRange gates.length,
      (toffoliFormula ((gates[k].1.erase gates[k].2).sort.map (wireVariable gates k))
        (wireVariable gates k gates[k].2) (.inr k)).eval σ = true) ↔
      ∀ k : Fin gates.length, σ (.inr k) =
        reversibleCircuit (gates.take (k + 1)) (fun i => σ (.inl i)) gates[k].2 := by
    constructor
    · intro h k
      obtain ⟨k, hk⟩ := k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        exact (eval_gate_iff gates σ ⟨k, hk⟩ fun j hj => ih j hj j.2).1 (h _ (List.mem_finRange _))
    · exact fun h k _ => (eval_gate_iff gates σ k fun j _ => h j).2 (h k)
  rw [hgates]
  refine and_congr_right fun h => ?_
  rw [apply_wireVariable gates σ _ le_rfl fun j _ => h j, List.take_length]

/-- **The formula has as many satisfying assignments as the circuit has accepted certificates**: an
assignment is determined by its restriction to the inputs. -/
theorem satCount_circuitFormula [Fintype ι] [LinearOrder ι] (gates : List (Finset ι × ι))
    (free : Finset ι) (out : ι) :
    satCount (circuitFormula gates free out) =
      Nat.card {x : ι → Bool // (∀ i ∉ free, x i = false) ∧ reversibleCircuit gates x out = true} := by
  rw [satCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun σ := ⟨fun i => σ.1 (.inl i),
        ((eval_circuitFormula gates free out σ.1).1 σ.2).1,
        ((eval_circuitFormula gates free out σ.1).1 σ.2).2.2⟩
      invFun x := ⟨Sum.elim x.1 fun k => reversibleCircuit (gates.take (k + 1)) x.1 gates[k].2,
        (eval_circuitFormula gates free out _).2 ⟨x.2.1, fun _ => rfl, x.2.2⟩⟩
      left_inv σ := by
        ext (i | k)
        · rfl
        · exact (((eval_circuitFormula gates free out σ.1).1 σ.2).2.1 k).symm
      right_inv _ := rfl }

/-- The formula is satisfiable exactly when the circuit accepts some certificate. -/
theorem exists_eval_circuitFormula_iff [Fintype ι] [LinearOrder ι] (gates : List (Finset ι × ι))
    (free : Finset ι) (out : ι) :
    (∃ σ, (circuitFormula gates free out).eval σ = true) ↔
      ∃ x : ι → Bool, (∀ i ∉ free, x i = false) ∧ reversibleCircuit gates x out = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨h, -, h'⟩ := (eval_circuitFormula gates free out σ).1 hσ
    exact ⟨_, h, h'⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨Sum.elim x fun k => reversibleCircuit (gates.take (k + 1)) x gates[k].2,
      (eval_circuitFormula gates free out _).2 ⟨hx, fun _ => rfl, h⟩⟩

end Published3.TseitinFormulaSanity
