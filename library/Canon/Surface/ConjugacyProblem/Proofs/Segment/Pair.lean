/-
The loop along two curves between two crossings.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Outcome
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Params

/-!
# Two crossings of two short arcs

Two arcs of curves `c` and `d` with common ends and no other common point form a loop without
double points.  When their weights add to less than the short bound, the deck transformation
which carries the lift of `d` through the first end to the one through the second is trivial or
keeps a preconnected set over the
complement of `K`.

## Main results

* `NormalSurfaces.Conjugacy.exists_move_of_pair`: the transformation.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology Interval

namespace NormalSurfaces.Conjugacy

/-- A lift which agrees with a lift of a path at one time agrees with it on the interval. -/
theorem lift_eq_of_eq {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}
    (hp : IsCoveringMap p) {L M : ℝ → E} {u v : ℝ} (hL : Continuous L) (hM : Continuous M)
    (he : ∀ t ∈ Icc u v, p (L t) = p (M t)) {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc u v)
    (h₀ : L t₀ = M t₀) (ht : t ∈ Icc u v) : L t = M t :=
  hp.eqOn_of_comp_eqOn isPreconnected_Icc hL.continuousOn hM.continuousOn he ht₀ h₀ ht

/-- The parameter of the second half of the loop through two crossings is between them. -/
theorem pair_param_mem {y₀ y₁ t : ℝ} (hy : y₀ ≠ y₁) (ht2 : 1 / 2 < t) (ht : t < 1) :
    y₁ + (2 * t - 1) * (y₀ - y₁) ∈ Ioo (min y₀ y₁) (max y₀ y₁) := by
  rcases hy.lt_or_gt with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    constructor <;> nlinarith
  · rw [min_eq_right h.le, max_eq_left h.le]
    constructor <;> nlinarith

/-- A deck transformation which carries one lift to another at one time does so at all times. -/
theorem smul_lift_eq_of_apply_eq {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : E → X} (hp : IsCoveringMap p) {g : deckTransformations p} {β β' : C(ℝ, E)} {f : ℝ → X}
    (hβ : ∀ t, p (β t) = f t) (hβ' : ∀ t, p (β' t) = f t) {s : ℝ} (h : g • β s = β' s) (t : ℝ) :
    g • β t = β' t :=
  congrFun (hp.eq_of_comp_eq (g.1.continuous.comp β.continuous) β'.continuous
    (funext fun u => show p (g • β u) = p (β' u) by
      rw [show p (g • β u) = p (β u) from g.2 _, hβ, hβ']) s h) t

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {ι κ : Type} [Fintype ι]
  [Finite κ] {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → F}

/-- **Two crossings.**  The move along the loop through two crossings of two short arcs which
meet at their ends only. -/
theorem exists_move_of_pair {a : ι → SimpleClosedCurve (𝓡 2) F} {w : ι → ℕ}
    {C : κ → SimpleClosedCurve (𝓡 2) F} {c d : SimpleClosedCurve (𝓡 2) F} {σ : ℕ∞} {K : Set F}
    (hshort : IsShortBoundOff a w C c K σ) (hp : IsCoveringMap p)
    (hcC : ∀ j, Disjoint c.range (C j).range)
    {γ β β' : C(ℝ, E)} (hγ : ∀ t, p (γ t) = c t) (hβ : ∀ t, p (β t) = d t)
    (hβ' : ∀ t, p (β' t) = d t) {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hx' : x₁ < x₀ + 1)
    (hdC : ∀ j, ∀ y ∈ Ioo (min y₀ y₁) (max y₀ y₁), d y ∉ (C j).range)
    (hy : y₀ ≠ y₁) (hy' : |y₁ - y₀| < 1) (h₀ : β y₀ = γ x₀) (h₁ : β' y₁ = γ x₁)
    (hfree : ∀ x ∈ Icc x₀ x₁, ∀ y ∈ [[y₀, y₁]], c x = d y →
      (x = x₀ ∧ y = y₀) ∨ (x = x₁ ∧ y = y₁))
    (hend₀ : ∀ i, c x₀ ∉ (a i).range) (hend₁ : ∀ i, c x₁ ∉ (a i).range)
    (hwt : arcWeight a w c.toFun (Ioo x₀ x₁) + arcWeight a w d.toFun (Ioo (min y₀ y₁) (max y₀ y₁))
      < σ) :
    ∃ g : deckTransformations p, (∀ t, g • β t = β' t) ∧
      (g = 1 ∨ ∃ (Z : Set E) (z : E), IsPreconnected Z ∧ z ∈ Z ∧
        (∀ x ∈ Z, p x ∉ K) ∧ ∀ k : ℤ, ∀ x ∈ Z, g ^ k • x ∈ Z) := by
  set P : ℝ → ℝ := fun t => x₀ + 2 * t * (x₁ - x₀) with hP
  set Q : ℝ → ℝ := fun t => y₁ + (2 * t - 1) * (y₀ - y₁) with hQ
  set f : ℝ → F := fun t => if t ≤ 1 / 2 then c (P t) else d (Q t) with hf
  have hcd₀ : c x₀ = d y₀ := by rw [← hγ, ← h₀, hβ]
  have hcd₁ : c x₁ = d y₁ := by rw [← hγ, ← h₁, hβ']
  have hjoin : c (P (1 / 2)) = d (Q (1 / 2)) := by
    simp only [hP, hQ]
    norm_num [hcd₁]
  have hfc : Continuous f := Continuous.if_le (c.contMDiff_toFun.continuous.comp (by fun_prop))
    (d.contMDiff_toFun.continuous.comp (by fun_prop)) continuous_id continuous_const
    fun t ht => by rw [show t = 1 / 2 from ht, hjoin]
  have hf0 : f 0 = c x₀ := by
    simp only [hf, hP]
    norm_num
  have hf1 : f 1 = c x₀ := by
    simp only [hf, hQ]
    norm_num [hcd₀]
  set ψ := f ∘ Int.fract with hψdef
  have hψ : Continuous ψ := hfc.continuousOn.comp_fract'' (hf0.trans hf1.symm)
  have hψp : Periodic ψ 1 := periodic_comp_fract f
  have hS : ∀ t ∈ Ico (0 : ℝ) 1 ∩ Iic (1 / 2), f t = c (P t) := fun t ht => if_pos ht.2
  have hD : ∀ t ∈ Ico (0 : ℝ) 1 \ Iic (1 / 2), f t = d (Q t) := fun t ht => if_neg ht.2
  have hPmem : ∀ t ∈ Ico (0 : ℝ) 1 ∩ Iic (1 / 2), P t ∈ Icc x₀ x₁ := fun t ⟨ht, ht'⟩ =>
    ⟨by simp only [hP]; nlinarith [ht.1], by
      simp only [hP]; nlinarith [(show t ≤ 1 / 2 from ht')]⟩
  have hQmem : ∀ t ∈ Ico (0 : ℝ) 1 \ Iic (1 / 2), Q t ∈ Ioo (min y₀ y₁) (max y₀ y₁) :=
    fun t ⟨ht, ht'⟩ => pair_param_mem hy (not_le.1 ht') ht.2
  have hPi : InjOn P (Ico (0 : ℝ) 1 ∩ Iic (1 / 2)) := fun t _ t' _ e => by
    simp only [hP] at e
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (sub_ne_zero.2 hx.ne')) (by linarith)
  have hQi : InjOn Q (Ico (0 : ℝ) 1 \ Iic (1 / 2)) := fun t _ t' _ e => by
    simp only [hQ] at e
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (sub_ne_zero.2 hy)) (by linarith)
  have hinj : InjOn f (Ico 0 1) := by
    refine injOn_of_params hS hD hPi hQi ?_ ?_ fun t ht t' ht' e => ?_
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ e
      exact eq_of_abs_sub_lt c.injective_mod e (abs_sub_lt_iff.2
        ⟨by linarith [(hPmem t' ht').2, (hPmem t ht).1],
          by linarith [(hPmem t ht).2, (hPmem t' ht').1]⟩)
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ e
      refine eq_of_abs_sub_lt d.injective_mod e (lt_of_le_of_lt ?_ hy')
      rw [← max_sub_min_eq_abs y₀ y₁]
      exact abs_sub_le_iff.2 ⟨by linarith [(hQmem t' ht').2, (hQmem t ht).1],
        by linarith [(hQmem t ht).2, (hQmem t' ht').1]⟩
    · have hm := hQmem t' ht'
      rcases hfree _ (hPmem t ht) _ (Ioo_subset_Icc_self hm) e with ⟨-, h⟩ | ⟨-, h⟩ <;>
        rw [h] at hm
      · rcases hy.lt_or_gt with h' | h' <;> simp [h'.le] at hm
      · rcases hy.lt_or_gt with h' | h' <;> simp [h'.le] at hm
  have hψC : ∀ j t, ψ t ∉ (C j).range := fun j t => by
    simp only [hψdef, comp_apply, hf]
    split_ifs with h
    · exact disjoint_left.1 (hcC j) ⟨_, rfl⟩
    · exact hdC j _ (hQmem _ ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, h⟩)
  have hψ0 : ψ 0 = c x₀ := by simp [hψdef, hf0]
  have hψwt : arcWeight a w ψ (Ico 0 1) < σ := by
    refine (arcWeight_le fun i => ?_).trans_lt hwt
    rw [Ico_inter_preimage_comp_fract]
    refine encard_le_of_params hS hD hPi hQi (fun t ht hA => ?_) fun t ht _ => hQmem t ht
    exact ⟨(hPmem t ht).1.lt_of_ne fun h => hend₀ i (h ▸ hA),
      (hPmem t ht).2.lt_of_ne fun h => hend₁ i (h ▸ hA)⟩
  -- the lift
  obtain ⟨δ, g, hδ0, hδ, hδg⟩ := exists_periodic_lift hp hψ hψp
    (e₀ := γ x₀) (by rw [hγ, hψ0])
  have hψeq : ∀ t ∈ Icc (0 : ℝ) 1, ψ t = f t := fun t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    · rw [hψdef, comp_apply, Int.fract_eq_self.2 ⟨ht.1, h⟩]
    · simp [hψdef, hf0, hf1]
  have hfirst : ∀ t ∈ Icc (0 : ℝ) (1 / 2), δ t = γ (P t) := fun t ht =>
    lift_eq_of_eq hp δ.continuous (γ.continuous.comp (by fun_prop)) (fun s hs => by
      rw [hδ, comp_apply, hγ, hψeq s ⟨hs.1, by linarith [hs.2]⟩]
      exact if_pos hs.2) (left_mem_Icc.2 (by norm_num)) (by simp [hδ0, hP]) ht
  have hsecond : ∀ t ∈ Icc (1 / 2 : ℝ) 1, δ t = β' (Q t) := fun t ht =>
    lift_eq_of_eq hp δ.continuous (β'.continuous.comp (by fun_prop)) (fun s hs => by
      rw [hδ, comp_apply, hβ', hψeq s ⟨by linarith [hs.1], hs.2⟩]
      rcases hs.1.eq_or_lt with rfl | h
      · exact (if_pos le_rfl).trans hjoin
      · exact if_neg h.not_ge) (left_mem_Icc.2 (by norm_num))
      (by rw [hfirst _ (right_mem_Icc.2 (by norm_num))]; simp only [hP, hQ]; norm_num [h₁]) ht
  refine ⟨g, fun t => ?_, exists_invariant_set_of_short hshort hp
    (LoopHomotopic.refl hψ hψp) hψ hψp (injective_mod_comp_fract hinj) hψC
    (hψ0 ▸ mem_range_self _) hψwt hδ hδg⟩
  have hy₀ : g • β y₀ = β' y₀ := by
    rw [h₀, ← hδ0, ← hδg, zero_add, hsecond 1 (right_mem_Icc.2 (by norm_num))]
    simp only [hQ]
    norm_num
  exact smul_lift_eq_of_apply_eq hp hβ hβ' hy₀ t

end NormalSurfaces.Conjugacy

end
