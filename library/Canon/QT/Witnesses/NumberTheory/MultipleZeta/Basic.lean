import Canon.NumberTheory.MultipleZeta.Basic
import Canon.NumberTheory.MultipleZeta.Basic.Widening.CheckHasSumOfIsAdmissible

noncomputable section

namespace MultipleZeta

theorem hasSum_multipleZeta_one_two :
    HasSum (fun n : Fin [1, 2].length ↪o ℕ+ => ∏ i, (((n i : ℕ) : ℝ) ^ [1, 2][i])⁻¹)
      (multipleZeta [1, 2]) :=
  hasSum_of_isAdmissible [1, 2] (by simp [IsAdmissible])

theorem hasSum_multipleZeta_two_two :
    HasSum (fun n : Fin [2, 2].length ↪o ℕ+ => ∏ i, (((n i : ℕ) : ℝ) ^ [2, 2][i])⁻¹)
      (multipleZeta [2, 2]) :=
  hasSum_of_isAdmissible [2, 2] (by simp [IsAdmissible])

theorem hasSum_multipleZeta_one_one_two :
    HasSum (fun n : Fin [1, 1, 2].length ↪o ℕ+ => ∏ i, (((n i : ℕ) : ℝ) ^ [1, 1, 2][i])⁻¹)
      (multipleZeta [1, 1, 2]) :=
  hasSum_of_isAdmissible [1, 1, 2] (by simp [IsAdmissible])

theorem multipleZeta_pos_of_isAdmissible (s : List ℕ) (hs : IsAdmissible s) :
    0 < multipleZeta s := by
  have hterm : ∀ n : Fin s.length ↪o ℕ+, 0 < ∏ i, (((n i : ℕ) : ℝ) ^ s[i])⁻¹ := fun n =>
    Finset.prod_pos fun i _ => inv_pos.2 (pow_pos (by exact_mod_cast (n i).pos) _)
  let e : Fin s.length ↪o ℕ+ := OrderEmbedding.ofStrictMono
    (fun i => (⟨i.val + 1, Nat.succ_pos _⟩ : ℕ+)) (fun _ _ h => Nat.succ_lt_succ h)
  show 0 < ∑' n : Fin s.length ↪o ℕ+, ∏ i : Fin s.length, (((n i : ℕ) : ℝ) ^ s[i])⁻¹
  exact (hasSum_of_isAdmissible s hs).summable.tsum_pos (fun n => (hterm n).le) e (hterm e)

theorem hasSum_of_mem_weightSpace_generators (w : ℕ) (s : List ℕ)
    (hs : s ∈ {s : List ℕ | IsAdmissible s ∧ weight s = w}) :
    HasSum (fun n : Fin s.length ↪o ℕ+ => ∏ i, (((n i : ℕ) : ℝ) ^ s[i])⁻¹) (multipleZeta s) ∧
      ∀ x : ℝ, HasSum (fun n : Fin s.length ↪o ℕ+ => ∏ i, (((n i : ℕ) : ℝ) ^ s[i])⁻¹) x →
        x = multipleZeta s :=
  ⟨hasSum_of_isAdmissible s hs.1, fun _ hx => hx.unique (hasSum_of_isAdmissible s hs.1)⟩

end MultipleZeta

end
