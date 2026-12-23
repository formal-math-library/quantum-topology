import Canon.RepresentationTheory.QuantumGroup.HabiroLe.BraidAction


noncomputable section

namespace QuantumGroup.DrinfeldJimbo

open TensorProduct
open scoped Matrix

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

omit [DecidableEq ι] in
theorem map_pbwWeight (f : (ι → ℤ) →+ ℤ) (w : List ι) (n : Fin w.length → ℕ) :
    f (pbwWeight A P C w n) = ∑ r, (n r : ℤ) * f (pbwRoot A P C w r) := by
  simp only [pbwWeight, map_sum, map_zsmul, smul_eq_mul]

omit [DecidableEq ι] in
theorem le_of_pbwWeight_eq (f : (ι → ℤ) →+ ℤ) {w : List ι}
    (hpos : ∀ r, 0 < f (pbwRoot A P C w r)) {β : ι → ℤ} {n : Fin w.length → ℕ}
    (hn : pbwWeight A P C w n = β) (r : Fin w.length) : (n r : ℤ) ≤ f β := by
  rw [← hn, map_pbwWeight]
  have h1 : 1 ≤ f (pbwRoot A P C w r) := hpos r
  calc (n r : ℤ) ≤ (n r : ℤ) * f (pbwRoot A P C w r) :=
        le_mul_of_one_le_right (Int.natCast_nonneg _) h1
    _ ≤ ∑ r, (n r : ℤ) * f (pbwRoot A P C w r) :=
        Finset.single_le_sum (f := fun r => (n r : ℤ) * f (pbwRoot A P C w r))
          (fun r _ => mul_nonneg (Int.natCast_nonneg _) (hpos r).le) (Finset.mem_univ r)

omit [DecidableEq ι] in
theorem finite_setOf_pbwWeight_eq (f : (ι → ℤ) →+ ℤ) {w : List ι}
    (hpos : ∀ r, 0 < f (pbwRoot A P C w r)) (β : ι → ℤ) :
    {n : Fin w.length → ℕ | pbwWeight A P C w n = β}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin w.length => Set.Iic (f β).toNat)
    (fun _ => Set.finite_Iic _)).subset ?_
  intro n hn
  refine Set.mem_univ_pi.2 fun r => ?_
  have := le_of_pbwWeight_eq f hpos hn r
  simp only [Set.mem_Iic]
  omega

omit [DecidableEq ι] in
theorem eq_zero_of_pbwWeight_eq_zero (f : (ι → ℤ) →+ ℤ) {w : List ι}
    (hpos : ∀ r, 0 < f (pbwRoot A P C w r)) {n : Fin w.length → ℕ}
    (hn : pbwWeight A P C w n = 0) : n = 0 := by
  funext r
  have := le_of_pbwWeight_eq f hpos hn r
  rw [map_zero] at this
  simp only [Pi.zero_apply]
  omega

omit [DecidableEq ι] in
theorem exists_nonneg_of_pbwWeight_eq {w : List ι}
    (hspan : ∀ r, ∃ c : ι → ℕ, pbwRoot A P C w r = ∑ i, (c i : ℤ) • C i)
    (n : Fin w.length → ℕ) : ∃ d : ι → ℕ, pbwWeight A P C w n = ∑ i, (d i : ℤ) • C i := by
  choose c hc using hspan
  refine ⟨fun i => ∑ r, n r * c r i, ?_⟩
  simp only [pbwWeight, hc, Finset.smul_sum, smul_smul, Nat.cast_sum, Nat.cast_mul,
    Finset.sum_smul]
  exact Finset.sum_comm

omit [DecidableEq ι] in
theorem setOf_pbwWeight_eq_eq_empty {w : List ι}
    (hspan : ∀ r, ∃ c : ι → ℕ, pbwRoot A P C w r = ∑ i, (c i : ℤ) • C i) {β : ι → ℤ}
    (hβ : ¬∃ d : ι → ℕ, β = ∑ i, (d i : ℤ) • C i) :
    {n : Fin w.length → ℕ | pbwWeight A P C w n = β} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun n h => hβ ?_
  obtain ⟨d, hd⟩ := exists_nonneg_of_pbwWeight_eq hspan n
  exact ⟨d, (h : pbwWeight A P C w n = β).symm.trans hd⟩


theorem pbwRoot_pos_A1 (r : Fin ([0] : List (Fin 1)).length) :
    0 < Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0
      (pbwRoot (!![2] : Matrix (Fin 1) (Fin 1) ℤ) !![2] 1 [0] r) := by
  fin_cases r; decide

theorem finite_setOf_pbwWeight_eq_A1 (β : Fin 1 → ℤ) :
    {n | pbwWeight (!![2] : Matrix (Fin 1) (Fin 1) ℤ) !![2] 1 [0] n = β}.Finite :=
  finite_setOf_pbwWeight_eq _ pbwRoot_pos_A1 β

theorem infinite_setOf_pbwWeight_eq_zero_A1_twice :
    {n | pbwWeight (!![2] : Matrix (Fin 1) (Fin 1) ℤ) !![2] 1 [0, 0] n = 0}.Infinite := by
  have hr : ∀ r, pbwRoot (!![2] : Matrix (Fin 1) (Fin 1) ℤ) !![2] 1 [0, 0] r =
      ![![1], ![-1]] r := by
    intro r; funext x; fin_cases r <;> fin_cases x <;> decide
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ => (fun _ => m : Fin ([0, 0] : List (Fin 1)).length → ℕ)) ?_ ?_
  · intro a b h
    exact congrFun h ⟨0, by decide⟩
  · intro m
    show pbwWeight _ _ _ _ _ = _
    simp only [pbwWeight, hr]
    funext x
    fin_cases x
    simp

theorem pbwRoot_pos_A2 (r : Fin ([0, 1, 0] : List (Fin 2)).length) :
    0 < (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0 + Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 1)
      (pbwRoot (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) !![2, -1; -1, 2] 1 [0, 1, 0] r) := by
  fin_cases r <;> decide

theorem pbwRoot_mem_span_A2 (r : Fin ([0, 1, 0] : List (Fin 2)).length) : ∃ c : Fin 2 → ℕ,
    pbwRoot (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) !![2, -1; -1, 2] 1 [0, 1, 0] r =
      ∑ i, (c i : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) i := by
  refine ⟨fun i => (pbwRoot (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) !![2, -1; -1, 2] 1
    [0, 1, 0] r i).toNat, ?_⟩
  funext x; fin_cases r <;> fin_cases x <;> decide

theorem finite_setOf_pbwWeight_eq_A2 (β : Fin 2 → ℤ) :
    {n | pbwWeight (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) !![2, -1; -1, 2] 1 [0, 1, 0] n =
      β}.Finite :=
  finite_setOf_pbwWeight_eq _ pbwRoot_pos_A2 β

theorem pbwRoot_pos_B2 (r : Fin ([0, 1, 0, 1] : List (Fin 2)).length) :
    0 < (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0 + Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 1)
      (pbwRoot (!![2, -2; -2, 4] : Matrix (Fin 2) (Fin 2) ℤ) !![2, -2; -2, 4] 1
        [0, 1, 0, 1] r) := by
  fin_cases r <;> decide

theorem pbwRoot_mem_span_B2 (r : Fin ([0, 1, 0, 1] : List (Fin 2)).length) : ∃ c : Fin 2 → ℕ,
    pbwRoot (!![2, -2; -2, 4] : Matrix (Fin 2) (Fin 2) ℤ) !![2, -2; -2, 4] 1 [0, 1, 0, 1] r =
      ∑ i, (c i : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) i := by
  refine ⟨fun i => (pbwRoot (!![2, -2; -2, 4] : Matrix (Fin 2) (Fin 2) ℤ) !![2, -2; -2, 4] 1
    [0, 1, 0, 1] r i).toNat, ?_⟩
  funext x; fin_cases r <;> fin_cases x <;> decide

theorem finite_setOf_pbwWeight_eq_B2 (β : Fin 2 → ℤ) :
    {n | pbwWeight (!![2, -2; -2, 4] : Matrix (Fin 2) (Fin 2) ℤ) !![2, -2; -2, 4] 1 [0, 1, 0, 1] n =
      β}.Finite :=
  finite_setOf_pbwWeight_eq _ pbwRoot_pos_B2 β

theorem pbwRoot_pos_G2 (r : Fin ([0, 1, 0, 1, 0, 1] : List (Fin 2)).length) :
    0 < (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0 + Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 1)
      (pbwRoot (!![2, -3; -3, 6] : Matrix (Fin 2) (Fin 2) ℤ) !![2, -3; -3, 6] 1
        [0, 1, 0, 1, 0, 1] r) := by
  fin_cases r <;> decide

theorem pbwRoot_mem_span_G2 (r : Fin ([0, 1, 0, 1, 0, 1] : List (Fin 2)).length) :
    ∃ c : Fin 2 → ℕ, pbwRoot (!![2, -3; -3, 6] : Matrix (Fin 2) (Fin 2) ℤ) !![2, -3; -3, 6] 1
      [0, 1, 0, 1, 0, 1] r = ∑ i, (c i : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) i := by
  refine ⟨fun i => (pbwRoot (!![2, -3; -3, 6] : Matrix (Fin 2) (Fin 2) ℤ) !![2, -3; -3, 6] 1
    [0, 1, 0, 1, 0, 1] r i).toNat, ?_⟩
  funext x; fin_cases r <;> fin_cases x <;> decide

theorem finite_setOf_pbwWeight_eq_G2 (β : Fin 2 → ℤ) :
    {n | pbwWeight (!![2, -3; -3, 6] : Matrix (Fin 2) (Fin 2) ℤ) !![2, -3; -3, 6] 1
      [0, 1, 0, 1, 0, 1] n = β}.Finite :=
  finite_setOf_pbwWeight_eq _ pbwRoot_pos_G2 β

theorem pbwRoot_pos_A3 (r : Fin ([0, 1, 0, 2, 1, 0] : List (Fin 3)).length) :
    0 < (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 0 + Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1
      + Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2)
      (pbwRoot (!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ)
        !![2, -1, 0; -1, 2, -1; 0, -1, 2] 1 [0, 1, 0, 2, 1, 0] r) := by
  fin_cases r <;> decide

theorem pbwRoot_mem_span_A3 (r : Fin ([0, 1, 0, 2, 1, 0] : List (Fin 3)).length) :
    ∃ c : Fin 3 → ℕ, pbwRoot (!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ)
        !![2, -1, 0; -1, 2, -1; 0, -1, 2] 1 [0, 1, 0, 2, 1, 0] r =
      ∑ i, (c i : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) i := by
  refine ⟨fun i => (pbwRoot (!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ)
    !![2, -1, 0; -1, 2, -1; 0, -1, 2] 1 [0, 1, 0, 2, 1, 0] r i).toNat, ?_⟩
  funext x; fin_cases r <;> fin_cases x <;> decide

theorem finite_setOf_pbwWeight_eq_A3 (β : Fin 3 → ℤ) :
    {n | pbwWeight (!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ)
      !![2, -1, 0; -1, 2, -1; 0, -1, 2] 1 [0, 1, 0, 2, 1, 0] n = β}.Finite :=
  finite_setOf_pbwWeight_eq _ pbwRoot_pos_A3 β

end QuantumGroup.DrinfeldJimbo
