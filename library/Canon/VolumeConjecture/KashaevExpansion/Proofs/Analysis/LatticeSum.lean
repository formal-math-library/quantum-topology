import Canon.Other.Proofs.Lemmas.Analysis.SumToIntegral
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Cell
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sums over the centres of cells as integrals

The sum of a holomorphic function over the centres of finitely many cells of the lattice is `Nⁿ`
times its integral over their union, up to a multiple of the supremum on the heights `± Y`
weighted by `exp (-2 π N Y)` and of the supremum over the outer facets weighted by
`exp (-2 π N |y|)`.  One variable is treated at a time: a slice is a union of runs of consecutive
indices, and only the ends of the runs, which lie on outer facets, contribute.

## Main results

* `VolumeConjecture.Expansion.norm_sum_sub_integral_le`: the sum against the integral.
-/

noncomputable section

open Set MeasureTheory Complex
open scoped Real

namespace VolumeConjecture.Expansion

/-- A sum over half-integers of an arbitrary finite set of indices as an integral. -/
theorem norm_sum_sub_intervalIntegral_le {g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : DifferentiableOn ℂ g V) {N : ℕ} (hN : 0 < N) {Y B : ℝ} (hY : 0 < Y)
    (hexp : Real.exp (-(2 * π * N * Y)) ≤ 1 / 2) (T : Finset ℤ)
    (hmem : ∀ a ∈ T, ∀ x ∈ Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N), ∀ y : ℝ, |y| ≤ Y →
      (x : ℂ) + y * I ∈ V)
    (hline : ∀ a ∈ T, ∀ x ∈ Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N), ∀ y : ℝ, |y| = Y →
      ‖g (x + y * I)‖ * Real.exp (-(2 * π * N * Y)) ≤ B)
    (hside : ∀ a ∈ T, ∀ x : ℝ, (x = (a : ℝ) / N ∧ a - 1 ∉ T ∨
      x = ((a : ℝ) + 1) / N ∧ a + 1 ∉ T) → ∀ y : ℝ, |y| ≤ Y →
      ‖g (x + y * I)‖ * Real.exp (-(2 * π * N * |y|)) ≤ B) :
    ‖(∑ a ∈ T, g (((2 * (a : ℝ) + 1) / (2 * N) : ℝ) : ℂ)) -
        (N : ℂ) * ∑ a ∈ T, ∫ x : ℝ in (a : ℝ) / N..((a : ℝ) + 1) / N, g x‖ ≤
      T.card * (4 + 4 * N * Y) * B := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    obtain ⟨a, ha, hmin⟩ := T.exists_min_image id hT
    have hex : ∃ m : ℕ, a + m ∉ T := by
      obtain ⟨b, -, hmax⟩ := T.exists_max_image id hT
      refine ⟨(b + 1 - a).toNat, fun h => ?_⟩
      have h1 : a + ((b + 1 - a).toNat : ℤ) ≤ b := hmax _ h
      have h2 : a ≤ b := hmax a ha
      omega
    set m := Nat.find hex
    have hm : a + m ∉ T := Nat.find_spec hex
    have hrun : ∀ i < m, a + (i : ℤ) ∈ T := fun i hi => not_not.1 (Nat.find_min hex hi)
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hm (by simpa [h] using ha)
    set R := (Finset.range m).image fun i : ℕ => a + (i : ℤ)
    have hmemR : ∀ {b : ℤ}, b ∈ R ↔ a ≤ b ∧ b < a + m := fun {b} => by
      simp only [R, Finset.mem_image, Finset.mem_range]
      exact ⟨by rintro ⟨i, hi, rfl⟩; omega, fun ⟨h1, h2⟩ => ⟨(b - a).toNat, by omega, by omega⟩⟩
    have hRT : R ⊆ T := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
      exact hrun i (Finset.mem_range.1 hi)
    have hcardR : R.card = m := by
      rw [Finset.card_image_of_injective _ fun i j h => by simpa using h, Finset.card_range]
    -- the remaining indices
    have hrest := ih (T \ R) (Finset.sdiff_ssubset hRT ⟨a, hmemR.2 ⟨le_rfl, by omega⟩⟩)
      (fun b hb => hmem b (Finset.mem_sdiff.1 hb).1)
      (fun b hb => hline b (Finset.mem_sdiff.1 hb).1)
      fun b hb x hx => by
        obtain ⟨hb, hbR⟩ := Finset.mem_sdiff.1 hb
        have hle : a ≤ b := hmin b hb
        have hbm : a + (m : ℤ) < b := by
          rcases lt_trichotomy b (a + m) with h | h | h
          · exact absurd (hmemR.2 ⟨hle, h⟩) hbR
          · exact absurd (h ▸ hb) hm
          · exact h
        refine hside b hb x (hx.imp (And.imp_right ?_) (And.imp_right ?_)) <;>
        · intro h h'
          exact h (Finset.mem_sdiff.2 ⟨h', fun hR => by have := hmemR.1 hR; omega⟩)
    -- the run of `m` indices from `a`
    set c := (a : ℝ) / N with hc
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hcell : ∀ x : ℝ, 0 ≤ x → x ≤ (m : ℝ) / N → ∃ i < m,
        x + c ∈ Icc (((a + i : ℤ) : ℝ) / N) ((((a + i : ℤ) : ℝ) + 1) / N) := by
      intro x h0 h1
      rw [le_div_iff₀ hN'] at h1
      have h2 := Nat.floor_le (mul_nonneg h0 hN'.le)
      have h3 := Nat.lt_floor_add_one (x * N)
      rcases Nat.lt_or_ge ⌊x * N⌋₊ m with h | h
      · refine ⟨⌊x * N⌋₊, h, ?_, ?_⟩ <;> push_cast <;> rw [hc] <;>
          [rw [div_le_iff₀ hN']; rw [le_div_iff₀ hN']] <;>
          rw [add_mul, div_mul_cancel₀ _ hN'.ne'] <;> linarith
      · have h4 : (m : ℝ) ≤ x * N := le_trans (by exact_mod_cast h) h2
        refine ⟨m - 1, by omega, ?_, ?_⟩ <;> push_cast [Nat.cast_sub hm0] <;> rw [hc] <;>
          [rw [div_le_iff₀ hN']; rw [le_div_iff₀ hN']] <;>
          rw [add_mul, div_mul_cancel₀ _ hN'.ne'] <;> linarith
    have hshift : ∀ x y : ℝ, (x : ℂ) + y * I + c = ((x + c : ℝ) : ℂ) + y * I :=
      fun x y => by push_cast; ring
    have hB : 0 ≤ B := le_trans (by positivity)
      (hline a ha _ (left_mem_Icc.2 (by gcongr; linarith)) Y (abs_of_pos hY))
    have h := Complex.norm_sum_sub_integral_le (f := fun z => g (z + c))
      (U := (fun z : ℂ => z + c) ⁻¹' V) (hV.preimage (by fun_prop))
      (hg.comp (by fun_prop) fun z hz => hz) hN (Nat.zero_le m) hY
      (M := B / Real.exp (-(2 * π * N * Y))) (S := B) hexp
      (fun z h0 h1 h2 => by
        obtain ⟨i, hi, hx⟩ := hcell z.re (by simpa using h0) h1
        rw [mem_preimage, ← re_add_im z, hshift]
        exact hmem _ (hrun i hi) _ hx _ h2)
      (fun x hx y hy => by
        obtain ⟨i, hi, hxi⟩ := hcell x (by simpa using hx.1) hx.2
        rw [le_div_iff₀ (Real.exp_pos _), hshift]
        exact hline _ (hrun i hi) _ hxi y hy)
      (fun x hx y hy => by
        rw [hshift]
        rcases hx with rfl | rfl
        · refine hside a ha _ (.inl ⟨by simp [hc], fun h => ?_⟩) y hy
          have : a ≤ a - 1 := hmin _ h
          omega
        · refine hside _ (hrun (m - 1) (by omega)) _ (.inr ⟨?_, ?_⟩) y hy
          · push_cast [Nat.cast_sub hm0]; rw [hc]; ring
          · rwa [show a + ((m - 1 : ℕ) : ℤ) + 1 = a + m by omega])
    have hsum : ∑ b ∈ R, g (((2 * (b : ℝ) + 1) / (2 * N) : ℝ) : ℂ) =
        ∑ k ∈ Finset.Ico 0 m, g ((2 * k + 1) / (2 * N) + c) := by
      rw [← Finset.range_eq_Ico, Finset.sum_image fun i _ j _ h => by simpa using h]
      refine Finset.sum_congr rfl fun i _ => congrArg g ?_
      rw [hc]
      have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      push_cast
      field_simp
      ring
    have hint : ∑ b ∈ R, ∫ x : ℝ in (b : ℝ) / N..((b : ℝ) + 1) / N, g x =
        ∫ x : ℝ in ((0 : ℕ) : ℝ) / N..(m : ℝ) / N, g (x + c) := by
      rw [Finset.sum_image fun i _ j _ h => by simpa using h]
      have hcont : ∀ i < m, IntervalIntegrable (fun x : ℝ => g x) volume
          (((a + i : ℤ) : ℝ) / N) (((a + (i + 1 : ℕ) : ℤ) : ℝ) / N) := fun i hi => by
        refine ContinuousOn.intervalIntegrable_of_Icc (by push_cast; gcongr; linarith) ?_
        refine hg.continuousOn.comp (by fun_prop) fun x hx => ?_
        simpa using hmem _ (hrun i hi) x (by push_cast at hx ⊢; convert hx using 3; ring) 0
          (by simpa using hY.le)
      have := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun i : ℕ => ((a + i : ℤ) : ℝ) / N) hcont
      simp only [← ofReal_add]
      rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => g x)]
      convert this using 3 with i _
      all_goals ((try simp only [hc]); push_cast; ring)
    rw [← Finset.sum_sdiff hRT, ← Finset.sum_sdiff hRT, mul_add, add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add hrest
      (d := (m : ℝ) * (4 + 4 * N * Y) * B) ?_).trans_eq ?_)
    · rw [hsum, hint]
      refine h.trans (le_of_eq_of_le (b := 4 * m * B + 4 * N * Y * B) ?_ ?_)
      · have := (Real.exp_pos (-(2 * π * N * Y))).ne'
        field_simp
        push_cast
        ring
      · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) hN'.le) (mul_nonneg hY.le hB)]
    · rw [← Finset.card_sdiff_add_card_eq_card hRT, hcardR]
      push_cast
      ring

variable {n : ℕ}

theorem complexPoint_cons_zero (a y : ℝ) (x : Fin n → ℝ) :
    complexPoint (Fin.cons a x) (Pi.single 0 y) =
      Fin.cons ((a : ℂ) + y * I) (complexPoint x 0) := by
  ext i
  cases i using Fin.cases <;> simp

theorem complexPoint_cons_succ (a y : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    complexPoint (Fin.cons a x) (Pi.single j.succ y) =
      Fin.cons (a : ℂ) (complexPoint x (Pi.single j y)) := by
  ext i
  cases i using Fin.cases <;> simp [Pi.single_apply, Fin.succ_ne_zero, eq_comm]

theorem complexPoint_cons (a : ℝ) (x : Fin n → ℝ) :
    complexPoint (Fin.cons a x) 0 = Fin.cons (a : ℂ) (complexPoint x 0) := by
  ext i
  cases i using Fin.cases <;> simp

theorem cons_mem_cell_iff {N : ℕ} {k : Fin (n + 1) → ℤ} {a : ℝ} {x : Fin n → ℝ} :
    Fin.cons a x ∈ cell N k ↔
      a ∈ Icc ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N) ∧ x ∈ cell N (Fin.tail k) := by
  simp only [cell, mem_Icc, Pi.le_def, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  tauto

theorem cellCenter_eq_cons (N : ℕ) (k : Fin (n + 1) → ℤ) :
    cellCenter N k = Fin.cons ((2 * (k 0 : ℝ) + 1) / (2 * N)) (cellCenter N (Fin.tail k)) := by
  ext i
  cases i using Fin.cases <;> simp [cellCenter, Fin.tail]

/-- The integral over a cube by integrating the last variables first. -/
theorem setIntegral_cell_succ {G : (Fin (n + 1) → ℝ) → ℂ} {N : ℕ} {k : Fin (n + 1) → ℤ}
    (hG : ContinuousOn G (cell N k)) :
    IntegrableOn (fun a => ∫ x in cell N (Fin.tail k), G (Fin.cons a x))
        (Icc ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N)) ∧
      ∫ x in cell N k, G x = ∫ a in Icc ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N),
        ∫ x in cell N (Fin.tail k), G (Fin.cons a x) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he : ∀ p, e.symm p = Fin.cons p.1 p.2 := fun p => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hpre : e.symm ⁻¹' cell N k =
      Icc ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N) ×ˢ cell N (Fin.tail k) := by
    ext p
    rw [mem_preimage, he, cons_mem_cell_iff, mem_prod]
  have hint : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => G (Fin.cons p.1 p.2))
      (Icc ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N) ×ˢ cell N (Fin.tail k)) :=
    (hG.comp (f := fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ))
      (Continuous.finCons (A := fun _ : Fin (n + 1) => ℝ) continuous_fst
        continuous_snd).continuousOn
      fun p hp => cons_mem_cell_iff.2 ⟨hp.1, hp.2⟩).integrableOn_compact
        (isCompact_Icc.prod (isCompact_cell _ _))
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
    exact hint.integral_prod_left
  · rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
      |>.setIntegral_preimage_emb e.symm.measurableEmbedding, hpre, ← setIntegral_prod _ hint]
    exact setIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_cell _ _)) fun p _ =>
      congrArg G (he p)

theorem differentiable_cons_left (w : Fin n → ℂ) :
    Differentiable ℂ fun z : ℂ => (Fin.cons z w : Fin (n + 1) → ℂ) :=
  differentiable_pi.2 fun i => by cases i using Fin.cases <;> simp

theorem differentiable_cons_right (a : ℂ) :
    Differentiable ℂ fun w : Fin n → ℂ => (Fin.cons a w : Fin (n + 1) → ℂ) :=
  differentiable_pi.2 fun i => by
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using differentiable_apply i

section Head

variable {U : Set (Fin (n + 1) → ℂ)} {F : (Fin (n + 1) → ℂ) → ℂ} {N : ℕ} {Y B : ℝ}
  {S : Finset (Fin (n + 1) → ℤ)}

/-- The first variable: on a line parallel to the first axis the indices form a finite set of
integers. -/
theorem norm_sum_sub_sum_intervalIntegral_le (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hN : 0 < N) (hY : 0 < Y) (hexp : Real.exp (-(2 * π * N * Y)) ≤ 1 / 2)
    (hmem : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ y : ℝ, |y| ≤ Y → complexPoint x (Pi.single 0 y) ∈ U)
    (hline : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ y : ℝ, |y| = Y →
      ‖F (complexPoint x (Pi.single 0 y))‖ * Real.exp (-(2 * π * N * Y)) ≤ B)
    (hside : ∀ x, IsOuterFacet N S 0 x → ∀ y : ℝ, |y| ≤ Y →
      ‖F (complexPoint x (Pi.single 0 y))‖ * Real.exp (-(2 * π * N * |y|)) ≤ B) :
    ‖(∑ k ∈ S, F (complexPoint (cellCenter N k) 0)) -
        (N : ℂ) * ∑ k ∈ S, ∫ a : ℝ in (k 0 : ℝ) / N..((k 0 : ℝ) + 1) / N,
          F (Fin.cons (a : ℂ) (complexPoint (cellCenter N (Fin.tail k)) 0))‖ ≤
      S.card * (4 + 4 * N * Y) * B := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_fiberwise_of_maps_to (g := Fin.tail) (t := S.image Fin.tail)
      fun k hk => Finset.mem_image_of_mem _ hk,
    show (S.card : ℝ) * (4 + 4 * N * Y) * B = ∑ k' ∈ S.image Fin.tail,
        ((S.filter fun k => Fin.tail k = k').card : ℝ) * (4 + 4 * N * Y) * B by
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.card_eq_sum_card_image Fin.tail S]
      push_cast
      rfl]
  refine norm_sum_le_of_le _ fun k' _ => ?_
  set T := (S.filter fun k => Fin.tail k = k').image fun k => k 0
  have hinj : InjOn (fun k : Fin (n + 1) → ℤ => k 0)
      (S.filter fun k => Fin.tail k = k') := fun k hk l hl (h : k 0 = l 0) => by
    rw [← Fin.cons_self_tail k, ← Fin.cons_self_tail l, (Finset.mem_filter.1 hk).2,
      (Finset.mem_filter.1 hl).2, h]
  have hmemT : ∀ {a : ℤ}, a ∈ T ↔ Fin.cons a k' ∈ S := fun {a} => by
    simp only [T, Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, fun h => ⟨_, ⟨h, Fin.tail_cons _ _⟩, Fin.cons_zero _ _⟩⟩
    rintro ⟨k, ⟨hk, rfl⟩, rfl⟩
    rwa [Fin.cons_self_tail]
  set g : ℂ → ℂ := fun z => F (Fin.cons z (complexPoint (cellCenter N k') 0))
  have hcell : ∀ {a : ℤ}, a ∈ T → ∀ x ∈ Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N),
      Fin.cons x (cellCenter N k') ∈ cell N (Fin.cons a k' : Fin (n + 1) → ℤ) := fun _ x hx =>
    cons_mem_cell_iff.2 ⟨by simpa using hx, by simpa using cellCenter_mem_cell N k'⟩
  have hval : ∑ k ∈ S.filter (fun k => Fin.tail k = k'),
      (F (complexPoint (cellCenter N k) 0) - N * ∫ a : ℝ in (k 0 : ℝ) / N..((k 0 : ℝ) + 1) / N,
        F (Fin.cons (a : ℂ) (complexPoint (cellCenter N (Fin.tail k)) 0))) =
      ∑ a ∈ T, (g (((2 * (a : ℝ) + 1) / (2 * N) : ℝ) : ℂ) -
        N * ∫ x : ℝ in (a : ℝ) / N..((a : ℝ) + 1) / N, g x) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [cellCenter_eq_cons, complexPoint_cons, (Finset.mem_filter.1 hk).2]
  rw [hval, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.card_image_of_injOn hinj]
  refine norm_sum_sub_intervalIntegral_le (g := g) (hU.preimage
      (differentiable_cons_left _).continuous)
    (hF.comp (differentiable_cons_left _).differentiableOn fun z hz => hz) hN hY hexp T
    (fun a ha x hx y hy => ?_) (fun a ha x hx y hy => ?_) fun a ha x hx y hy => ?_
  · rw [mem_preimage, ← complexPoint_cons_zero]
    exact hmem _ (hmemT.1 ha) _ (hcell ha x hx) y hy
  · rw [show g (x + y * I) = _ from congrArg F (complexPoint_cons_zero x y _).symm]
    exact hline _ (hmemT.1 ha) _ (hcell ha x hx) y hy
  · rw [show g (x + y * I) = _ from congrArg F (complexPoint_cons_zero x y _).symm]
    have hle : (a : ℝ) / N ≤ ((a : ℝ) + 1) / N := by gcongr; linarith
    refine hside _ ⟨_, hmemT.1 ha, hcell ha x ?_, ?_⟩ y hy
    · rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [left_mem_Icc.2 hle, right_mem_Icc.2 hle]
    · refine hx.imp (And.imp (fun h => by simpa using h) ?_)
        (And.imp (fun h => by simpa using h) ?_)
        <;> intro h h' <;> refine h (hmemT.2 ?_) <;> convert h' using 1 <;>
        ext i <;> cases i using Fin.cases <;> simp [Fin.succ_ne_zero]

end Head

/-- **Sums as integrals.** The sum of a holomorphic function over the centres of the cells of `S`
is `Nⁿ` times its integral over the cells, up to the supremum on the lines of height `± Y j` along
the axis `j` and on the outer facets, weighted by the exponential factors. -/
theorem norm_sum_sub_integral_le {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ} {N : ℕ}
    {Y : Fin n → ℝ} {Ym B : ℝ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hN : 0 < N) (hY : ∀ j, 0 < Y j) (hYm : ∀ j, Y j ≤ Ym)
    (hexp : ∀ j, Real.exp (-(2 * π * N * Y j)) ≤ 1 / 2)
    (S : Finset (Fin n → ℤ))
    (hmem : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ j, ∀ y : ℝ, |y| ≤ Y j → complexPoint x (Pi.single j y) ∈ U)
    (hline : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ j, ∀ y : ℝ, |y| = Y j →
      ‖F (complexPoint x (Pi.single j y))‖ * Real.exp (-(2 * π * N * Y j)) ≤ B)
    (hside : ∀ j x, IsOuterFacet N S j x → ∀ y : ℝ, |y| ≤ Y j →
      ‖F (complexPoint x (Pi.single j y))‖ * Real.exp (-(2 * π * N * |y|)) ≤ B) :
    ‖(∑ k ∈ S, F (complexPoint (cellCenter N k) 0)) -
        (N : ℂ) ^ n * ∑ k ∈ S, ∫ x in cell N k, F (complexPoint x 0)‖ ≤
      n * S.card * (4 + 4 * N * Ym) * B := by
  induction n with
  | zero =>
    have : ∀ k : Fin 0 → ℤ, ∫ x in cell N k, F (complexPoint x 0) =
        F (complexPoint (cellCenter N k) 0) := fun k => by
      rw [setIntegral_congr_fun (measurableSet_cell N k)
        (g := fun _ => F (complexPoint (cellCenter N k) 0)) fun x _ => by
          rw [Subsingleton.elim x (cellCenter N k)], setIntegral_const, volume_real_cell]
      simp
    simp only [this, pow_zero, one_mul, sub_self, norm_zero]
    simp
  | succ n ih =>
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hle : ∀ a : ℤ, (a : ℝ) / N ≤ ((a : ℝ) + 1) / N := fun a => by gcongr; linarith
    have hmem0 : ∀ k ∈ S, ∀ x ∈ cell N k, complexPoint x 0 ∈ U := fun k hk x hx => by
      simpa using hmem k hk x hx 0 0 (by simpa using (hY 0).le)
    set G : (Fin (n + 1) → ℝ) → ℂ := fun x => F (complexPoint x 0) with hG
    have hGcons : ∀ (a : ℝ) (x : Fin n → ℝ),
        G (Fin.cons a x) = F (Fin.cons (a : ℂ) (complexPoint x 0)) := fun a x => by
      simp only [hG, complexPoint_cons]
    set Φ : (Fin (n + 1) → ℤ) → ℝ → ℂ := fun k a =>
      F (Fin.cons (a : ℂ) (complexPoint (cellCenter N (Fin.tail k)) 0))
    set Ψ : (Fin (n + 1) → ℤ) → ℝ → ℂ := fun k a =>
      ∫ x in cell N (Fin.tail k), F (Fin.cons (a : ℂ) (complexPoint x 0))
    set J : (Fin (n + 1) → ℤ) → ℂ := fun k =>
      ∫ a : ℝ in (k 0 : ℝ) / N..((k 0 : ℝ) + 1) / N, Φ k a
    have hW : 4 + 4 * N * Y 0 ≤ 4 + 4 * N * Ym := by gcongr; exact hYm 0
    have hfub : ∀ k ∈ S, IntegrableOn (Φ k) (Icc ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N)) ∧
        IntegrableOn (Ψ k) (Icc ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N)) ∧
        ∫ x in cell N k, G x =
          ∫ a in Icc ((k 0 : ℝ) / N) (((k 0 : ℝ) + 1) / N), Ψ k a := fun k hk => by
      refine ⟨ContinuousOn.integrableOn_Icc (hF.continuousOn.comp
        ((differentiable_cons_left _).continuous.comp continuous_ofReal).continuousOn
        fun a ha => ?_), ?_⟩
      · rw [← complexPoint_cons]
        exact hmem0 k hk _ (cons_mem_cell_iff.2 ⟨ha, cellCenter_mem_cell _ _⟩)
      · simpa only [Ψ, hGcons] using setIntegral_cell_succ (G := G)
          (hF.continuousOn.comp (by fun_prop) (hmem0 k hk))
    have h1 : ‖(∑ k ∈ S, F (complexPoint (cellCenter N k) 0)) - (N : ℂ) * ∑ k ∈ S, J k‖ ≤
        S.card * (4 + 4 * N * Y 0) * B :=
      norm_sum_sub_sum_intervalIntegral_le hU hF hN (hY 0) (hexp 0)
        (fun k hk x hx => hmem k hk x hx 0) (fun k hk x hx => hline k hk x hx 0) (hside 0)
    have h2 : ‖∑ k ∈ S, (J k - (N : ℂ) ^ n * ∫ x in cell N k, G x)‖ ≤
        n * S.card * (4 + 4 * N * Ym) * B / N := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => k 0) (t := S.image fun k => k 0)
          fun k hk => Finset.mem_image_of_mem _ hk,
        show (n : ℝ) * S.card * (4 + 4 * N * Ym) * B / N =
          ∑ a ∈ S.image (fun k => k 0), (n : ℝ) * (S.filter fun k => k 0 = a).card *
            (4 + 4 * N * Ym) * B / N by
          rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.card_eq_sum_card_image (fun k => k 0) S]
          push_cast
          rfl]
      refine norm_sum_le_of_le _ fun a _ => ?_
      set Q := Icc ((a : ℝ) / N) (((a : ℝ) + 1) / N)
      have hint : ∀ k ∈ S.filter (fun k => k 0 = a), IntegrableOn (Φ k) Q ∧
          IntegrableOn (fun x => (N : ℂ) ^ n * Ψ k x) Q := fun k hk => by
        obtain ⟨hk', rfl⟩ := Finset.mem_filter.1 hk
        exact ⟨(hfub k hk').1, (hfub k hk').2.1.const_mul _⟩
      rw [show ∑ k ∈ S.filter (fun k => k 0 = a),
          (J k - (N : ℂ) ^ n * ∫ x in cell N k, G x) =
          ∫ x in Q, ∑ k ∈ S.filter (fun k => k 0 = a), (Φ k x - (N : ℂ) ^ n * Ψ k x) by
        rw [integral_finsetSum _ fun k hk => (hint k hk).1.sub' (hint k hk).2]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [integral_sub (hint k hk).1 (hint k hk).2, integral_const_mul,
          (hfub k (Finset.mem_filter.1 hk).1).2.2]
        obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hk
        simp only [J, intervalIntegral.integral_of_le (hle (k 0)), integral_Icc_eq_integral_Ioc, Q]]
      refine le_of_le_of_eq (norm_setIntegral_le_of_norm_le_const
        (C := (n : ℝ) * (S.filter fun k => k 0 = a).card * (4 + 4 * N * Ym) * B)
        measure_Icc_lt_top fun x hx => ?_) (by simp [Q, ← sub_div]; ring)
      set S' := (S.filter fun k => k 0 = a).image Fin.tail
      have hinj : InjOn (Fin.tail : (Fin (n + 1) → ℤ) → Fin n → ℤ)
          (S.filter fun k => k 0 = a) := fun k hk l hl h => by
        rw [← Fin.cons_self_tail k, ← Fin.cons_self_tail l, (Finset.mem_filter.1 hk).2,
          (Finset.mem_filter.1 hl).2, h]
      have hmemS : ∀ {k' : Fin n → ℤ}, k' ∈ S' ↔ Fin.cons a k' ∈ S := fun {k'} => by
        simp only [S', Finset.mem_image, Finset.mem_filter]
        refine ⟨?_, fun h => ⟨_, ⟨h, Fin.cons_zero _ _⟩, Fin.tail_cons _ _⟩⟩
        rintro ⟨k, ⟨hk, rfl⟩, rfl⟩
        rwa [Fin.cons_self_tail]
      have hcell : ∀ {k' : Fin n → ℤ}, ∀ x' ∈ cell N k',
          Fin.cons x x' ∈ cell N (Fin.cons a k' : Fin (n + 1) → ℤ) := fun x' hx' =>
        cons_mem_cell_iff.2 ⟨by simpa [Q] using hx, by simpa using hx'⟩
      simp only [Φ, Ψ]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_image (f := fun k' => F (Fin.cons (x : ℂ) (complexPoint (cellCenter N k') 0)))
          hinj,
        ← Finset.sum_image (f := fun k' => ∫ x' in cell N k',
          F (Fin.cons (x : ℂ) (complexPoint x' 0))) hinj, ← Finset.card_image_of_injOn hinj]
      refine ih (F := fun z => F (Fin.cons (x : ℂ) z)) (hU.preimage
          (differentiable_cons_right (x : ℂ)).continuous)
        (hF.comp (differentiable_cons_right _).differentiableOn fun z hz => hz)
        (fun j => hY j.succ) (fun j => hYm j.succ) (fun j => hexp j.succ) S'
        (fun k' hk' x' hx' j y hy => ?_) (fun k' hk' x' hx' j y hy => ?_)
        fun j x' hx' y hy => ?_
      · rw [mem_preimage, ← complexPoint_cons_succ]
        exact hmem _ (hmemS.1 hk') _ (hcell x' hx') _ y hy
      · rw [← complexPoint_cons_succ]
        exact hline _ (hmemS.1 hk') _ (hcell x' hx') _ y hy
      · rw [← complexPoint_cons_succ]
        obtain ⟨k', hk', hx', hend⟩ := hx'
        refine hside _ _ ⟨_, hmemS.1 hk', hcell x' hx', ?_⟩ y hy
        refine hend.imp (And.imp (fun h => by simpa using h) ?_)
          (And.imp (fun h => by simpa using h) ?_)
          <;> intro h h' <;> refine h (hmemS.2 ?_) <;> convert h' using 1 <;>
          ext i <;> cases i using Fin.cases <;>
          simp [Pi.single_apply, Fin.succ_ne_zero, eq_comm]
    rw [show (∑ k ∈ S, F (complexPoint (cellCenter N k) 0)) -
        (N : ℂ) ^ (n + 1) * ∑ k ∈ S, ∫ x in cell N k, G x =
        ((∑ k ∈ S, F (complexPoint (cellCenter N k) 0)) - (N : ℂ) * ∑ k ∈ S, J k) +
          N * ∑ k ∈ S, (J k - (N : ℂ) ^ n * ∫ x in cell N k, G x) by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast]
    refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hN'.le)).trans ?_
    rcases S.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
    · simp
    have hB : 0 ≤ B := le_trans (by positivity)
      (hline k₀ hk₀ _ (cellCenter_mem_cell N k₀) 0 (Y 0) (abs_of_pos (hY 0)))
    rw [mul_div_cancel₀ _ hN'.ne', Nat.cast_succ, add_one_mul, add_mul, add_mul,
      add_comm ((n : ℝ) * S.card * _ * B)]
    gcongr

end VolumeConjecture.Expansion

end
