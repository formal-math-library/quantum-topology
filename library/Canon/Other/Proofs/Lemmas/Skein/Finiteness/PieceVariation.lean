import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicPieces
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Variation

/-!
# The variation along a link made of pieces

A link closed up from pieces on unit intervals varies by at most the number of pieces times a bound
on the rate of change along each of them.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.IsPieceFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} {succ : Equiv.Perm ι} {P : ι → ℝ × ℝ → TangentBundle I M}
  [Finite ι]

/-- Some link through the pieces varies by at most the number of pieces times a bound on the rate
of change along each. -/
theorem exists_framedLink_variation_le (h : IsPieceFamily succ P) (s : ℝ) :
    ∃ L : FramedLink I M, L.support = ⋃ p, (fun τ => P p (s, τ)) '' Icc 0 1 ∧
      ∀ (g : M → ℝ) (B : ℝ),
        (∀ p, ∀ τ ∈ Ico (0 : ℝ) 1, |deriv (fun u => g (P p (s, u)).proj) τ| ≤ B) →
        0 ≤ B → L.variation g ≤ Nat.card ι * B := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨n, r, hcycle, hb, hs⟩ := h.exists_representatives
  refine ⟨⟨n, _, hb s⟩, hs s, fun g B hB hB0 => ?_⟩
  set k : Fin n → ℕ := fun i => minimalPeriod succ (r i) with hk
  have hcard : ∑ i, k i ≤ Nat.card ι := by
    rw [Nat.card_eq_fintype_card,
      show ∑ i, k i = Fintype.card (Σ i, Fin (k i)) by simp]
    refine Fintype.card_le_of_injective (fun x => (succ ^ (x.2 : ℕ)) (r x.1)) ?_
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    simp only at hab
    obtain rfl : i = j := hcycle i j ((Equiv.Perm.sameCycle_pow_left (n := (a : ℕ))).1
      (hab ▸ Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _)))
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at hab
    exact congrArg (Sigma.mk i) (Fin.ext
      ((iterate_eq_iterate_iff_of_lt_minimalPeriod a.2 b.2).1 hab))
  have hloop : ∀ i t, |deriv (fun u => g (loop succ P (r i) (s, u)).proj) t| ≤ k i * B := by
    intro i t
    set p := (succ ^ ⌊(k i : ℝ) * t⌋) (r i)
    set m : ℝ := (⌊(k i : ℝ) * t⌋ : ℝ)
    have he : (fun u => g (loop succ P (r i) (s, u)).proj) =ᶠ[𝓝 t]
        fun u => (fun y => g (P p (s, y - m)).proj) ((k i : ℝ) * u) := by
      filter_upwards [((continuous_const.prodMk continuous_id).tendsto t).eventually
        (h.loop_eventuallyEq (r i) (s, t))] with u hu
      exact congrArg (fun z => g z.proj) hu
    rw [he.deriv_eq, deriv_comp_mul_left (k i : ℝ) (fun y => g (P p (s, y - m)).proj) t,
      deriv_comp_sub_const (fun y => g (P p (s, y)).proj) m _, smul_eq_mul, abs_mul,
      Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hB _ _ ⟨sub_nonneg.2 (Int.floor_le _),
      by linarith [Int.lt_floor_add_one ((k i : ℝ) * t)]⟩) (Nat.cast_nonneg _)
  calc FramedLink.variation (⟨n, _, hb s⟩ : FramedLink I M) g
      ≤ ∑ i, (k i : ℝ) * B := Finset.sum_le_sum fun i _ => by
        refine (le_abs_self _).trans ?_
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := (k i : ℝ) * B)
              (f := fun t => |deriv (fun u => g (loop succ P (r i) (s, u)).proj) t|)
          fun t _ => by simpa using hloop i t
        simpa using this
    _ ≤ Nat.card ι * B := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0

end Canon.IsPieceFamily
