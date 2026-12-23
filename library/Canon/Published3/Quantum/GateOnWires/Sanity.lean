/-
Tests for gates applied to chosen wires.
-/
import Canon.Published3.Quantum.GateOnWires
import Canon.Quantum.Circuit
import Mathlib.Tactic

/-!
# Tests for gates on chosen wires

* Applying a gate to chosen wires respects products, adjoints and the identity, so unitary gates
  give unitary operators; gates on disjoint sets of wires commute.
* For wires next to each other it is the operator `Id ⊗ g ⊗ Id` of the official circuits.
* The controlled NOT on the wires `2` and `0` of three qubits is computed.
-/

namespace Published3.Quantum

namespace GateOnWiresSanity

variable {κ κ' ι : Type*} [Fintype κ] [Fintype κ'] [Fintype ι] [DecidableEq ι]

/-- The entries of a gate on chosen wires. -/
theorem gateOnWires_apply (w : κ ↪ ι) (g : Matrix (κ → Bool) (κ → Bool) ℂ) (x y : ι → Bool) :
    gateOnWires w g x y =
      if ∀ i, (∀ j, w j ≠ i) → x i = y i then g (fun j => x (w j)) fun j => y (w j) else 0 :=
  rfl

/-- A sum over the bit strings that agree with a given one outside the wires. -/
theorem sum_eq_sum_extend (w : κ ↪ ι) [DecidableEq κ] (x : ι → Bool) (F : (ι → Bool) → ℂ)
    (hF : ∀ y, (¬ ∀ i, (∀ j, w j ≠ i) → x i = y i) → F y = 0) :
    ∑ v : κ → Bool, F (Function.extend w v x) = ∑ y, F y := by
  refine Finset.sum_of_injOn (fun v => Function.extend w v x) (fun v _ v' _ h => ?_)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun y _ hy => hF y fun h => hy ?_)
    fun _ _ => rfl
  · funext j
    simpa only [w.injective.extend_apply] using congrFun h (w j)
  · refine ⟨fun j => y (w j), Finset.mem_coe.2 (Finset.mem_univ _), funext fun i => ?_⟩
    by_cases hi : ∃ j, w j = i
    · obtain ⟨j, rfl⟩ := hi
      exact w.injective.extend_apply _ _ j
    · exact (Function.extend_apply' _ _ _ hi).trans (h i fun j hj => hi ⟨j, hj⟩)

/-- Applying gates to the same wires respects products. -/
theorem gateOnWires_mul [DecidableEq κ] (w : κ ↪ ι) (g h : Matrix (κ → Bool) (κ → Bool) ℂ) :
    gateOnWires w g * gateOnWires w h = gateOnWires w (g * h) := by
  ext x z
  rw [Matrix.mul_apply, ← sum_eq_sum_extend w x _ fun y hy => by
    rw [gateOnWires_apply, if_neg hy, zero_mul], gateOnWires_apply, Matrix.mul_apply]
  have h1 : ∀ v : κ → Bool, (fun j => Function.extend w v x (w j)) = v := fun v =>
    funext fun j => w.injective.extend_apply _ _ j
  have h2 : ∀ (v : κ → Bool) (i : ι), (∀ j, w j ≠ i) → Function.extend w v x i = x i :=
    fun v i hi => Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi j hj
  split_ifs with hxz
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [gateOnWires_apply, gateOnWires_apply, if_pos fun i hi => (h2 v i hi).symm,
      if_pos fun i hi => (h2 v i hi).trans (hxz i hi), h1]
  · refine Finset.sum_eq_zero fun v _ => ?_
    rw [gateOnWires_apply w h, if_neg fun h' => hxz fun i hi => (h2 v i hi).symm.trans (h' i hi),
      mul_zero]

/-- The identity on some wires is the identity. -/
theorem gateOnWires_one [DecidableEq κ] (w : κ ↪ ι) :
    gateOnWires w (1 : Matrix (κ → Bool) (κ → Bool) ℂ) = 1 := by
  ext x y
  rw [gateOnWires_apply, Matrix.one_apply, Matrix.one_apply, ← ite_and]
  refine if_congr ⟨fun h => funext fun i => ?_, fun h => ⟨fun i _ => by rw [h], by rw [h]⟩⟩ rfl rfl
  by_cases hi : ∃ j, w j = i
  · obtain ⟨j, rfl⟩ := hi
    exact congrFun h.2 j
  · exact h.1 i fun j hj => hi ⟨j, hj⟩

omit [DecidableEq ι] in
/-- Applying gates to wires respects adjoints. -/
theorem conjTranspose_gateOnWires [DecidableEq ι] (w : κ ↪ ι)
    (g : Matrix (κ → Bool) (κ → Bool) ℂ) :
    (gateOnWires w g).conjTranspose = gateOnWires w g.conjTranspose := by
  ext x y
  rw [Matrix.conjTranspose_apply, gateOnWires_apply, gateOnWires_apply]
  simp only [eq_comm (a := y _)]
  split_ifs <;> simp

/-- A unitary gate on chosen wires is a unitary operator of the register. -/
theorem gateOnWires_mem_unitaryGroup [DecidableEq κ] (w : κ ↪ ι)
    {g : Matrix (κ → Bool) (κ → Bool) ℂ} (hg : g ∈ Matrix.unitaryGroup (κ → Bool) ℂ) :
    gateOnWires w g ∈ Matrix.unitaryGroup (ι → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_gateOnWires,
    gateOnWires_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.1 hg,
    gateOnWires_one]

/-- On wires next to each other the gate gives the operator `Id_p ⊗ g ⊗ Id_q` of the official
circuits. -/
theorem gateOnWires_eq_placeGate {k n p : ℕ} (h : p + k ≤ n) (w : Fin k ↪ Fin n)
    (hw : ∀ j, (w j : ℕ) = p + j) (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    gateOnWires w g = Quantum.placeGate g n p h := by
  have h1 : ∀ j, w j = ⟨p + j, by omega⟩ := fun j => Fin.ext (hw j)
  have h2 : ∀ i : Fin n, (∀ j, w j ≠ i) ↔ (i : ℕ) < p ∨ p + k ≤ (i : ℕ) := fun i => by
    constructor
    · intro hi
      by_contra hc
      exact hi ⟨i - p, by omega⟩ (Fin.ext ((hw _).trans (by simp; omega)))
    · rintro hi j rfl
      have := hw j
      omega
  ext x y
  simp only [gateOnWires_apply, Quantum.placeGate, Matrix.of_apply, h1, ← h2]

/-- Choosing wires twice is choosing them once. -/
theorem gateOnWires_gateOnWires [DecidableEq κ] (v : κ' ↪ κ) (w : κ ↪ ι)
    (g : Matrix (κ' → Bool) (κ' → Bool) ℂ) :
    gateOnWires w (gateOnWires v g) = gateOnWires (v.trans w) g := by
  ext x y
  simp only [gateOnWires_apply, ← ite_and, Function.Embedding.trans_apply]
  refine if_congr ⟨fun h i hi => ?_, fun h => ⟨fun i hi => h i fun j => hi (v j), fun j hj =>
    h (w j) fun j' hj' => hj j' (w.injective hj')⟩⟩ rfl rfl
  by_cases hi' : ∃ j, w j = i
  · obtain ⟨j, rfl⟩ := hi'
    exact h.2 j fun j' hj' => hi j' (by rw [hj'])
  · exact h.1 i fun j hj => hi' ⟨j, hj⟩

/-- The product of two gates on disjoint sets of wires acts by each of them on its own wires. -/
theorem gateOnWires_mul_apply_of_disjoint [DecidableEq κ] (w : κ ↪ ι) (w' : κ' ↪ ι)
    (hw : ∀ j j', w j ≠ w' j') (g : Matrix (κ → Bool) (κ → Bool) ℂ)
    (h : Matrix (κ' → Bool) (κ' → Bool) ℂ) (x z : ι → Bool) :
    (gateOnWires w g * gateOnWires w' h) x z =
      if ∀ i, (∀ j, w j ≠ i) → (∀ j, w' j ≠ i) → x i = z i then
        g (fun j => x (w j)) (fun j => z (w j)) * h (fun j => x (w' j)) fun j => z (w' j)
      else 0 := by
  have h1 : ∀ (v : κ → Bool) j, Function.extend w v x (w j) = v j := fun v j =>
    w.injective.extend_apply _ _ j
  have h2 : ∀ (v : κ → Bool) (i : ι), (∀ j, w j ≠ i) → Function.extend w v x i = x i :=
    fun v i hi => Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi j hj
  rw [Matrix.mul_apply, ← sum_eq_sum_extend w x _ fun y hy => by
    rw [gateOnWires_apply, if_neg hy, zero_mul]]
  rw [Finset.sum_eq_single fun j => z (w j)]
  · rw [gateOnWires_apply, gateOnWires_apply, if_pos fun i hi => (h2 _ i hi).symm]
    simp only [h1, h2 _ (w' _) fun j => hw j _, mul_ite, mul_zero]
    refine if_congr ⟨fun hz i hi hi' => (h2 _ i hi).symm.trans (hz i hi'), fun hz i hi' => ?_⟩
      rfl rfl
    by_cases hi : ∃ j, w j = i
    · obtain ⟨j, rfl⟩ := hi
      exact h1 _ j
    · exact (h2 _ i fun j hj => hi ⟨j, hj⟩).trans (hz i (fun j hj => hi ⟨j, hj⟩) hi')
  · refine fun v _ hv => ?_
    rw [gateOnWires_apply w' h, if_neg fun hz => hv (funext fun j => ?_), mul_zero]
    rw [← h1 v j]
    exact hz (w j) fun j' => (hw j j').symm
  · exact fun hz => absurd (Finset.mem_univ _) hz

/-- Gates on disjoint sets of wires commute. -/
theorem gateOnWires_commute [DecidableEq κ] [DecidableEq κ'] (w : κ ↪ ι) (w' : κ' ↪ ι)
    (hw : ∀ j j', w j ≠ w' j') (g : Matrix (κ → Bool) (κ → Bool) ℂ)
    (h : Matrix (κ' → Bool) (κ' → Bool) ℂ) :
    Commute (gateOnWires w g) (gateOnWires w' h) := by
  ext x z
  rw [gateOnWires_mul_apply_of_disjoint w w' hw,
    gateOnWires_mul_apply_of_disjoint w' w fun j' j => (hw j j').symm]
  exact if_congr ⟨fun hz i hi hi' => hz i hi' hi, fun hz i hi hi' => hz i hi' hi⟩ (mul_comm _ _) rfl

/-- The controlled NOT on two qubits, the first one being the control. -/
def cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.of fun x y => if x = ![y 0, y 0 ^^ y 1] then 1 else 0

/-- The controlled NOT applied to the wires `2` and `0` of three qubits has its control on the last
wire and its target on the first: it sends `|a, b, c⟩` to `|a ⊕ c, b, c⟩`. -/
theorem gateOnWires_cnot (x y : Fin 3 → Bool) :
    gateOnWires ⟨![2, 0], by decide⟩ cnot x y = if x = ![y 0 ^^ y 2, y 1, y 2] then 1 else 0 := by
  have key : ∀ x y : Fin 3 → Bool, ((∀ i, (∀ j, (![2, 0] : Fin 2 → Fin 3) j ≠ i) → x i = y i) ∧
      (fun j : Fin 2 => x (![2, 0] j)) = ![y 2, y 2 ^^ y 0]) ↔ x = ![y 0 ^^ y 2, y 1, y 2] := by
    decide
  rw [gateOnWires_apply, cnot, Matrix.of_apply]
  split_ifs with h1 h2 h3 h3 h3
  · rfl
  · exact absurd ((key x y).1 ⟨h1, h2⟩) h3
  · exact absurd ((key x y).2 h3).2 h2
  · rfl
  · exact absurd ((key x y).2 h3).1 h1
  · rfl

end GateOnWiresSanity

end Published3.Quantum
