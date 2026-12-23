import Canon.Other.Proofs.QuantumInvariant.TuraevViro.QuantumSixJ
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.Tactic.FinCases

/-!
# The symmetry of the tetrahedral coefficient

The quantum 6j-symbol and the tetrahedral coefficient of six colours do not change when the four
vertices of the tetrahedron are renumbered.

## Main results

* `Canon.tetrahedralCoefficient_perm`.
-/

namespace Canon

variable {K : Type*} [Field K] (q : Kˣ)

theorem quantumSixJ_swap (i j k l m n : ℕ) :
    quantumSixJ q i k j l n m = quantumSixJ q i j k l m n := by
  have hT : faceSums i k j l n m = faceSums i j k l m n ∘ Equiv.swap (2 : Fin 4) 3 := by
    funext a
    fin_cases a <;> simp [faceSums, Equiv.swap_apply_def] <;> omega
  have hQ : quadSums i k j l n m = quadSums i j k l m n ∘ Equiv.swap (0 : Fin 3) 1 := by
    funext a
    fin_cases a <;> simp [quadSums, Equiv.swap_apply_def] <;> omega
  have hsup : Finset.univ.sup (faceSums i k j l n m) = Finset.univ.sup (faceSums i j k l m n) := by
    conv_rhs => rw [← Finset.map_univ_equiv (Equiv.swap (2 : Fin 4) 3), Finset.sup_map]
    rw [hT]
    rfl
  have hinf : Finset.univ.inf' Finset.univ_nonempty (quadSums i k j l n m) =
      Finset.univ.inf' Finset.univ_nonempty (quadSums i j k l m n) := by
    refine le_antisymm (Finset.le_inf' _ _ fun b _ => ?_) (Finset.le_inf' _ _ fun b _ => ?_)
    · exact le_trans (Finset.inf'_le _ (Finset.mem_univ (Equiv.swap (0 : Fin 3) 1 b)))
        (le_of_eq (by simp [hQ]))
    · exact le_trans (Finset.inf'_le _ (Finset.mem_univ (Equiv.swap (0 : Fin 3) 1 b)))
        (le_of_eq (by simp [hQ]))
  simp only [quantumSixJ]
  rw [hsup, hinf]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [hT, hQ, Function.comp_apply]
  rw [Equiv.prod_comp (Equiv.swap (2 : Fin 4) 3) fun a => qFactorial q
      (z - faceSums i j k l m n a),
    Equiv.prod_comp (Equiv.swap (0 : Fin 3) 1) fun b => qFactorial q
      (quadSums i j k l m n b - z)]

theorem quantumSixJ_rotate (i j k l m n : ℕ) :
    quantumSixJ q j n l m k i = quantumSixJ q i j k l m n := by
  have hT : faceSums j n l m k i =
      faceSums i j k l m n ∘ (fun a : Fin 4 => ![2, 0, 1, 3] a) := by
    funext a
    fin_cases a <;> simp [faceSums] <;> omega
  have hQ : quadSums j n l m k i =
      quadSums i j k l m n ∘ (fun a : Fin 3 => ![2, 0, 1] a) := by
    funext a
    fin_cases a <;> simp [quadSums] <;> omega
  simp only [quantumSixJ, hT, hQ, Fin.prod_univ_four, Fin.prod_univ_three, Function.comp_apply]
  have hsup : ∀ f : Fin 4 → ℕ, Finset.univ.sup (f ∘ fun a : Fin 4 => ![2, 0, 1, 3] a) =
      Finset.univ.sup f := fun f =>
    le_antisymm (Finset.sup_le fun a _ => Finset.le_sup (f := f) (Finset.mem_univ _))
      (Finset.sup_le fun a _ => by
        obtain ⟨b, rfl⟩ : ∃ b, (![2, 0, 1, 3] : Fin 4 → Fin 4) b = a := by revert a; decide
        exact Finset.le_sup (f := f ∘ fun a : Fin 4 => ![2, 0, 1, 3] a) (Finset.mem_univ b))
  have hinf : ∀ f : Fin 3 → ℕ,
      Finset.univ.inf' Finset.univ_nonempty (f ∘ fun a : Fin 3 => ![2, 0, 1] a) =
        Finset.univ.inf' Finset.univ_nonempty f := fun f =>
    le_antisymm
      (Finset.le_inf' _ _ fun a _ => by
        obtain ⟨b, rfl⟩ : ∃ b, (![2, 0, 1] : Fin 3 → Fin 3) b = a := by revert a; decide
        exact Finset.inf'_le (f := f ∘ fun a : Fin 3 => ![2, 0, 1] a) (Finset.mem_univ b))
      (Finset.le_inf' _ _ fun a _ => Finset.inf'_le _ (Finset.mem_univ _))
  rw [show (fun x => quadSums i j k l m n (![2, 0, 1] x)) =
    quadSums i j k l m n ∘ fun a : Fin 3 => ![2, 0, 1] a from rfl, hsup, hinf]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- A transposition of two faces; with `tetrahedralCoefficient_rotate` it generates the symmetry
of the tetrahedron. -/
theorem tetrahedralCoefficient_swap (i j k l m n : ℕ) :
    tetrahedralCoefficient q i k j l n m = tetrahedralCoefficient q i j k l m n := by
  have e : (i + k + j) / 2 = (i + j + k) / 2 ∧ (i + n + m) / 2 = (i + m + n) / 2 ∧
      (k + j + n + m) / 2 = (j + k + m + n) / 2 := by omega
  simp only [tetrahedralCoefficient, quantumSixJ_swap q i j k l m n, faceSums, quadSums,
    Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, e.1, e.2.1, e.2.2]
  ring

/-- A cyclic permutation of three faces. -/
theorem tetrahedralCoefficient_rotate (i j k l m n : ℕ) :
    tetrahedralCoefficient q j n l m k i = tetrahedralCoefficient q i j k l m n := by
  have e : (j + n + l) / 2 = (j + l + n) / 2 ∧ (j + k + i) / 2 = (i + j + k) / 2 ∧
      (n + m + i) / 2 = (i + m + n) / 2 ∧ (l + m + k) / 2 = (k + l + m) / 2 ∧
      (j + n + m + k) / 2 = (j + k + m + n) / 2 ∧ (j + l + m + i) / 2 = (i + j + l + m) / 2 ∧
      (n + l + k + i) / 2 = (i + k + l + n) / 2 := by omega
  simp only [tetrahedralCoefficient, quantumSixJ_rotate q i j k l m n, faceSums, quadSums,
    Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2]
  ring

/-- **The tetrahedral coefficient is symmetric in the vertices.** -/
theorem tetrahedralCoefficient_perm {e : Fin 4 → Fin 4 → ℕ} (he : ∀ a b, e a b = e b a)
    (π : Equiv.Perm (Fin 4)) :
    tetrahedralCoefficient q (e (π 0) (π 1)) (e (π 0) (π 2)) (e (π 1) (π 2)) (e (π 2) (π 3))
        (e (π 1) (π 3)) (e (π 0) (π 3)) =
      tetrahedralCoefficient q (e 0 1) (e 0 2) (e 1 2) (e 2 3) (e 1 3) (e 0 3) := by
  have hπ : π ∈ Subgroup.closure {Equiv.swap (0 : Fin 4) 1,
      Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3} := by
    set H := Subgroup.closure {Equiv.swap (0 : Fin 4) 1,
      Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3}
    set s := Equiv.swap (0 : Fin 4) 1
    set b := Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3
    have hs : s ∈ H := Subgroup.subset_closure (.inl rfl)
    have hb : b ∈ H := Subgroup.subset_closure (.inr rfl)
    have h₁ : Equiv.swap (1 : Fin 4) 2 ∈ H := by
      rw [show Equiv.swap (1 : Fin 4) 2 = s * (b * s * b⁻¹) * s by decide]
      exact H.mul_mem (H.mul_mem hs (H.mul_mem (H.mul_mem hb hs) (H.inv_mem hb))) hs
    have h₂ : Equiv.swap (2 : Fin 4) 3 ∈ H := by
      rw [show Equiv.swap (2 : Fin 4) 3 = Equiv.swap (1 : Fin 4) 2 * b by simp [b, ← mul_assoc]]
      exact H.mul_mem h₁ hb
    have h : Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) ≤
        H.toSubmonoid := Submonoid.closure_le.2 <| Set.range_subset_iff.2 fun i => by
      fin_cases i <;> assumption
    rw [Equiv.Perm.mclosure_swap_castSucc_succ] at h
    exact h (Submonoid.mem_top π)
  induction hπ using Subgroup.closure_induction generalizing e with
  | mem g hg =>
    rcases hg with rfl | rfl
    · simp [Equiv.swap_apply_def]
      rw [he 1 0, tetrahedralCoefficient_swap]
    · simp [Equiv.swap_apply_def]
      rw [he 3 1, he 2 1]
      exact tetrahedralCoefficient_rotate q _ _ _ _ _ _
  | one => rfl
  | mul g h _ _ ihg ihh =>
    exact (ihh (e := fun a b => e (g a) (g b)) fun a b => he _ _).trans (ihg he)
  | inv g _ ih =>
    simpa using (ih (e := fun a b => e (g⁻¹ a) (g⁻¹ b)) fun a b => he _ _).symm

end Canon
