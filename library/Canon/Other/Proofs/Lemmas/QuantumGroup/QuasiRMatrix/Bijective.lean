import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix.Intertwining
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Grading

/-!
# Bijectivity of the quasi-R-matrix

On a tensor product whose second factor is a highest weight module the quasi-R-matrix differs from
the identity by a map that lowers the degree of that factor, so by a locally nilpotent one, and is
bijective.
-/

noncomputable section

open TensorProduct

namespace Canon.QuantumGroup

universe u

variable {I : Type u} {D : CartanDatum I}

/-- A word in the raising generators lowers the degree by its weight. -/
lemma toPositivePart_word_smul_mem {n : I → ℕ} : ∀ (w : List I) {μ : I →₀ ℕ}
    {v : HighestWeightModule D n}, v ∈ degreeSpace D n μ → NegativeHalf.wordWeight w ≤ μ →
      NegativeHalf.toPositivePart D (w.map NegativeHalf.theta).prod • v ∈
        degreeSpace D n (μ - NegativeHalf.wordWeight w) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro μ v hv _; simpa using hv
  | append_singleton w i ihw =>
    intro μ v hv hle
    rw [List.map_append, List.prod_append, map_mul, mul_smul, List.map_singleton,
      List.prod_singleton, NegativeHalf.toPositivePart_theta]
    have hi1 : Finsupp.single i 1 ≤ μ := le_trans (by simp) hle
    have hsub := NegativeHalf.wordWeight_append w [i]
    have := ihw (μ := μ - Finsupp.single i 1)
      (E_smul_mem_degreeSpace i (by rwa [add_tsub_cancel_of_le hi1]))
      (le_tsub_of_add_le_right (by simpa [hsub] using hle))
    rw [hsub, show NegativeHalf.wordWeight [i] = Finsupp.single i 1 by simp, add_comm,
      ← tsub_tsub]
    exact this

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  (ρ : QuantumGroup D.rootLattice qVar →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) M) (n : I → ℕ)

/-- The span of the products whose second factor has total degree below `N`. -/
def lowerDegreeSpan (M : Type*) [AddCommGroup M] [Module (RatFunc ℚ) M] (n : I → ℕ) (N : ℕ) :
    Submodule (RatFunc ℚ) (M ⊗[RatFunc ℚ] HighestWeightModule D n) :=
  Submodule.span (RatFunc ℚ)
    {z | ∃ μ : I →₀ ℕ, (μ.sum fun _ a => a) < N ∧ ∃ (x : M) (v : HighestWeightModule D n),
      v ∈ degreeSpace D n μ ∧ x ⊗ₜ[RatFunc ℚ] v = z}

/-- The difference of `Θ` and the identity lowers the degree of the second factor. -/
theorem sub_quasiRMatrixAction_mem_lowerDegreeSpan {μ : I →₀ ℕ} (x : M)
    {v : HighestWeightModule D n} (hv : v ∈ degreeSpace D n μ) :
    x ⊗ₜ v - quasiRMatrixAction ρ n (x ⊗ₜ v) ∈
      lowerDegreeSpan (D := D) M n (μ.sum fun _ a => a) := by
  classical
  set S := lowerDegreeSpan (D := D) M n (μ.sum fun _ a => a)
  set f := fun ν => quasiRMatrixTerm ρ n ν (x ⊗ₜ v)
  have hrest : ∀ ν, ν ≠ 0 → f ν ∈ S := by
    intro ν hν
    by_cases hle : ν ≤ μ
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hν
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
      have hlt : ((μ - ν).sum fun _ a => a) < μ.sum fun _ a => a := by
        conv_rhs => rw [← tsub_add_cancel_of_le hle, Finsupp.sum_add_index' (fun _ => rfl)
          (fun _ _ _ => rfl)]
        have : 0 < ν.sum fun _ a => a :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
            (Finset.single_le_sum (f := fun j => ν j) (fun j _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.2 hi))
        omega
      simp only [f]
      rw [quasiRMatrixTerm_eq_pairAction, quasiRMatrixComponent_eq, map_smul,
        LinearMap.smul_apply, NegativeHalf.canonicalElement_eq_sum, map_sum, map_sum,
        LinearMap.sum_apply]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_)
      refine Submodule.subset_span ⟨μ - ν, hlt, _, _, ?_, rfl⟩
      suffices key : ∀ y ∈ NegativeHalf.weightSpace (D := D) ν,
          NegativeHalf.toPositivePart D y • v ∈ degreeSpace D n (μ - ν) from
        key _ (NegativeHalf.degreeDual D ν k).2
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, hw, rfl⟩ := hy
        rw [← hw] at hle ⊢
        exact toPositivePart_word_smul_mem w hv hle
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, add_smul]; exact add_mem ha hb
      | smul c a _ ha => rw [map_smul, smul_assoc]; exact Submodule.smul_mem _ c ha
    · simp only [f, quasiRMatrixTerm_eq_zero ρ n hle x hv]
      exact zero_mem _
  have hsum : quasiRMatrixAction ρ n (x ⊗ₜ v) = x ⊗ₜ v +
      ∑ ν ∈ (insert 0 (finite_quasiRMatrixTerm ρ n (x ⊗ₜ v)).toFinset).erase 0, f ν := by
    show ∑ᶠ ν, f ν = _
    rw [finsum_eq_sum_of_support_subset f
      (s := insert 0 (finite_quasiRMatrixTerm ρ n (x ⊗ₜ v)).toFinset)
      (fun ν hν => Finset.mem_coe.2 (Finset.mem_insert_of_mem
        ((Set.Finite.mem_toFinset _).2 hν))),
      ← Finset.add_sum_erase _ f (Finset.mem_insert_self 0 _)]
    congr 1
    simp [f, quasiRMatrixTerm_eq_pairAction]
  rw [hsum, sub_add_cancel_left]
  refine neg_mem ?_
  exact Submodule.sum_mem _ fun ν hν => hrest ν (Finset.ne_of_mem_erase hν)

/-- `1 - Θ` is nilpotent on each degree filtration step. -/
theorem one_sub_quasiRMatrixAction_pow_eq_zero : ∀ (N : ℕ) {z : M ⊗[RatFunc ℚ]
    HighestWeightModule D n},
    z ∈ lowerDegreeSpan (D := D) M n N → ((1 - quasiRMatrixAction ρ n) ^ N) z = 0 := by
  intro N
  induction N with
  | zero =>
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨μ, h, -⟩ := hz; exact absurd h (Nat.not_lt_zero _)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  | succ N ih =>
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨μ, h, x, v, hv, rfl⟩ := hz
      rw [pow_succ, Module.End.mul_apply]
      rw [LinearMap.sub_apply, Module.End.one_apply]
      refine ih (Submodule.span_mono ?_ (sub_quasiRMatrixAction_mem_lowerDegreeSpan ρ n x hv))
      rintro z ⟨μ', h', hz'⟩
      exact ⟨μ', h'.trans_le (Nat.le_of_lt_succ h), hz'⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]

/-- `1 - Θ` is locally nilpotent. -/
theorem exists_one_sub_quasiRMatrixAction_pow_eq_zero (z : M ⊗[RatFunc ℚ] HighestWeightModule D n) :
    ∃ N : ℕ, ((1 - quasiRMatrixAction ρ n) ^ N) z = 0 := by
  have hadd : ∀ a b, (∃ N : ℕ, ((1 - quasiRMatrixAction ρ n) ^ N) a = 0) →
      (∃ N : ℕ, ((1 - quasiRMatrixAction ρ n) ^ N) b = 0) →
      ∃ N : ℕ, ((1 - quasiRMatrixAction ρ n) ^ N) (a + b) = 0 := by
    rintro a b ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A + B, ?_⟩
    rw [map_add]
    nth_rw 1 [add_comm A B]
    simp [pow_add, hA, hB]
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb => exact hadd a b ha hb
  | tmul x v =>
    refine Submodule.iSup_induction _
      (motive := fun v => ∃ N : ℕ, ((1 - quasiRMatrixAction ρ n) ^ N) (x ⊗ₜ[RatFunc ℚ] v) = 0)
      (show v ∈ ⨆ μ, degreeSpace D n μ by rw [iSup_degreeSpace]; trivial) (fun μ w hw => ?_)
      ⟨0, by simp⟩ fun a b ha hb => by rw [tmul_add]; exact hadd _ _ ha hb
    exact ⟨_, one_sub_quasiRMatrixAction_pow_eq_zero ρ n _
      (Submodule.subset_span ⟨μ, Nat.lt_succ_self _, x, w, hw, rfl⟩)⟩

/-- The quasi-R-matrix is injective. -/
theorem quasiRMatrixAction_injective : Function.Injective (quasiRMatrixAction ρ n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨N, hN⟩ := exists_one_sub_quasiRMatrixAction_pow_eq_zero ρ n z
  have h : ∀ k : ℕ, ((1 - quasiRMatrixAction ρ n) ^ k) z = z := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, LinearMap.mem_ker.1 hz,
        sub_zero, Module.End.one_apply]
  exact (h N).symm.trans hN

/-- The quasi-R-matrix is surjective. -/
theorem quasiRMatrixAction_surjective : Function.Surjective (quasiRMatrixAction ρ n) := by
  intro z
  obtain ⟨N, hN⟩ := exists_one_sub_quasiRMatrixAction_pow_eq_zero ρ n z
  refine ⟨(∑ k ∈ Finset.range N, (1 - quasiRMatrixAction ρ n) ^ k) z, ?_⟩
  have h := LinearMap.congr_fun (mul_neg_geom_sum (1 - quasiRMatrixAction ρ n) N) z
  rw [sub_sub_cancel, Module.End.mul_apply] at h
  rw [h, LinearMap.sub_apply, hN, Module.End.one_apply, sub_zero]

/-- The quasi-R-matrix is bijective. -/
theorem quasiRMatrixAction_bijective : Function.Bijective (quasiRMatrixAction ρ n) :=
  ⟨quasiRMatrixAction_injective ρ n, quasiRMatrixAction_surjective ρ n⟩

end Canon.QuantumGroup

end
