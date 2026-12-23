import Canon.Topology.Knot.Khovanov.BarNatan.Bracket
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

namespace FlatTangle

open CategoryTheory

/-- The boundary `B` of the strip, `2n` bottom and `2m` top points, has `2n + 2m` points.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §4.2, unnumbered.
Catalogue: qt-not-shorthand-kob-h-kob-h-b-kob-h. -/
theorem ncard_markedPoints (m n : ℕ) : (markedPoints m n).ncard = 2 * n + 2 * m := by
  let f : Fin (2 * n) ⊕ Fin (2 * m) → ℝ × ℝ :=
    Sum.elim (fun k => ((k : ℕ) + 1, 0)) (fun k => ((k : ℕ) + 1, 1))
  have hf : Function.Injective f := by
    rintro (a | a) (b | b) h <;> simp [f, Prod.ext_iff] at h ⊢ <;> omega
  have hrange : markedPoints m n = Set.range f := by
    ext x
    simp only [markedPoints, Set.mem_ofPred_eq, Set.mem_range, Sum.exists, f, Sum.elim_inl,
      Sum.elim_inr]
    constructor
    · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
      · exact Or.inl ⟨⟨k, hk⟩, rfl⟩
      · exact Or.inr ⟨⟨k, hk⟩, rfl⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨k, Or.inl ⟨k.2, rfl⟩⟩
      · exact ⟨k, Or.inr ⟨k.2, rfl⟩⟩
  rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_sum,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]

/-- The dictionary between a boundary `B` of `2n + 2m` points on the circle and the strip's `2n`
bottom and `2m` top points: the `k`-th point `exp(2πik/(2n + 2m))` of `B`, counted anticlockwise,
is the `k`-th point counted anticlockwise round the boundary of the strip's box, the bottom points
`(k + 1, 0)` from left to right for `k < 2n`, then the top points `(2n + 2m - k, 1)` from right to
left.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §4.2, unnumbered.
Catalogue: qt-not-shorthand-kob-h-kob-h-b-kob-h. -/
theorem exists_circle_markedPoints_equiv (m n : ℕ) :
    ∃ e : Set.range (fun k : Fin (2 * n + 2 * m) =>
        Circle.exp (2 * Real.pi * (k : ℕ) / (2 * n + 2 * m : ℕ))) ≃ markedPoints m n,
      ∀ k : Fin (2 * n + 2 * m),
        (e ⟨Circle.exp (2 * Real.pi * (k : ℕ) / (2 * n + 2 * m : ℕ)), k, rfl⟩ : ℝ × ℝ) =
          if (k : ℕ) < 2 * n then (((k : ℕ) : ℝ) + 1, 0)
          else (((2 * n + 2 * m - (k : ℕ) : ℕ) : ℝ), 1) := by
  set N := 2 * n + 2 * m with hN
  let c : Fin N → Circle := fun k => Circle.exp (2 * Real.pi * (k : ℕ) / (N : ℕ))
  let g : Fin N → ℝ × ℝ := fun k =>
    if (k : ℕ) < 2 * n then (((k : ℕ) : ℝ) + 1, 0) else (((N - (k : ℕ) : ℕ) : ℝ), 1)
  have hc : Function.Injective c := by
    intro i j hij
    have hpos : (0 : ℝ) < (N : ℕ) := by
      have := i.2
      exact_mod_cast (by omega : 0 < N)
    have hmem : ∀ k : Fin N, 2 * Real.pi * (k : ℕ) / (N : ℕ) ∈ Set.Ico 0 (2 * Real.pi) := by
      intro k
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ hpos]
      have hk : ((k : ℕ) : ℝ) < (N : ℕ) := by exact_mod_cast k.2
      nlinarith [Real.pi_pos]
    have h := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp) (hmem i) (hmem j) hij
    have h' : ((i : ℕ) : ℝ) = (j : ℕ) := by
      field_simp at h
      nlinarith [Real.pi_pos]
    exact Fin.ext (by exact_mod_cast h')
  have hg : Function.Injective g := by
    intro i j hij
    simp only [g] at hij
    apply Fin.ext
    split_ifs at hij with hi hj hj <;> simp only [Prod.mk.injEq] at hij
    · exact_mod_cast (add_right_cancel hij.1 : ((i : ℕ) : ℝ) = (j : ℕ))
    · norm_num at hij
    · norm_num at hij
    · have := i.2
      have := j.2
      have h1 : N - (i : ℕ) = N - (j : ℕ) := by exact_mod_cast hij.1
      omega
  have hrange : Set.range g = markedPoints m n := by
    ext x
    simp only [Set.mem_range, markedPoints, Set.mem_ofPred_eq, g]
    constructor
    · rintro ⟨k, rfl⟩
      split_ifs with hk
      · exact ⟨k, Or.inl ⟨hk, rfl⟩⟩
      · have := k.2
        refine ⟨N - (k : ℕ) - 1, Or.inr ⟨by omega, ?_⟩⟩
        rw [Prod.mk.injEq]
        refine ⟨?_, rfl⟩
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
    · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
      · refine ⟨⟨k, by omega⟩, ?_⟩
        simp [hk]
      · refine ⟨⟨N - 1 - k, by omega⟩, ?_⟩
        have h1 : ¬ (N - 1 - k < 2 * n) := by omega
        have h2 : N - (N - 1 - k) = k + 1 := by omega
        simp only [h1, if_false, h2]
        push_cast
        rfl
  let e : Set.range c ≃ markedPoints m n :=
    (Equiv.ofInjective c hc).symm.trans ((Equiv.ofInjective g hg).trans (Equiv.setCongr hrange))
  refine ⟨e, fun k => ?_⟩
  simp only [e, Equiv.trans_apply, Equiv.setCongr_apply]
  rw [show (⟨c k, k, rfl⟩ : Set.range c) = ⟨c k, Set.mem_range_self k⟩ from rfl,
    Equiv.ofInjective_symm_apply]
  rfl

end FlatTangle
