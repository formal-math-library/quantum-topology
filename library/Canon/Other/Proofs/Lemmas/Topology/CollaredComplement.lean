import Canon.Other.Proofs.Lemmas.Manifold.Interior.Loops
import Mathlib.Analysis.Convex.Basic

/-!
# The complement of a π₁-injective set with an open collar

A closed set has a collar when an open neighbourhood of the zero section in its product with the
line, meeting each line in an interval about zero, is an open piece of the space. If loops of the set
that die in the space die in the set, then loops of the complement that die in the space die in the
complement. The set need not be compact and the collar need have no uniform width.

## Main results

* `Canon.injective_map_compl_of_collar`
-/

noncomputable section

open Set Topology Function
open scoped unitInterval

namespace Canon

universe u

variable {X : Type u} [TopologicalSpace X] {L : Set X}

/-- The complement of a closed π₁-injective set with an open collar is π₁-injective. -/
theorem injective_map_compl_of_collar (hL : IsClosed L)
    (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hinj : ∀ x : L, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(L, X)) x))
    {Ω : Set (L × ℝ)} (hΩ : IsOpen Ω) (h₀ : ∀ s : L, ((s, 0) : L × ℝ) ∈ Ω)
    (hstar : ∀ p ∈ Ω, ∀ r ∈ Icc (0 : ℝ) 1, (p.1, r * p.2) ∈ Ω)
    {k : Ω → X} (hk : IsOpenEmbedding k) (hk₀ : ∀ s, k ⟨(s, 0), h₀ s⟩ = s)
    (x : ↥Lᶜ) :
    Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Lᶜ, X)) x) := by
  have hmem : ∀ p : Ω, k p ∈ L → p.1.2 = 0 := fun p hp =>
    (congrArg (fun q : Ω => q.1.2) (hk.injective (hk₀ ⟨_, hp⟩))).symm
  let B := range k
  let ι : C(↥(Lᶜ ∩ B), X) := ⟨Subtype.val, continuous_subtype_val⟩
  suffices hι : ∀ e, Injective (FundamentalGroup.map ι e) by
    refine fundamentalGroup_map_injective_of_union hL.isOpen_compl hk.isOpen_range
      (eq_univ_of_forall fun y => ?_) hnice (fun e => fundamentalGroup_map_injective_of_comp
        (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Lᶜ, X))) (hι e))
      (fun e => fundamentalGroup_map_injective_of_comp
        (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, X))) (hι e)) x
    by_cases hy : y ∈ L
    · exact .inr ⟨_, hk₀ ⟨y, hy⟩⟩
    · exact .inl hy
  intro e
  rw [fundamentalGroup_map_injective_iff]
  intro q hq
  induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
  -- the coordinates of the loop
  let co : C(↥(Lᶜ ∩ B), Ω) :=
    ⟨fun z => hk.isEmbedding.toHomeomorph.symm ⟨z, z.2.2⟩, by fun_prop⟩
  have hco : ∀ z, k (co z) = z := fun z =>
    congrArg Subtype.val (hk.isEmbedding.toHomeomorph.apply_symm_apply ⟨(z : X), z.2.2⟩)
  have hne : ∀ z, (co z).1.2 ≠ 0 := fun z hz => z.2.1 <| by
    rw [← hco z, show co z = ⟨((co z).1.1, 0), h₀ _⟩ from Subtype.ext (Prod.ext rfl hz), hk₀]
    exact Subtype.prop _
  let r : C(↥(Lᶜ ∩ B), L) := ⟨fun z => (co z).1.1, by fun_prop⟩
  -- pushed to the middle the loop is homotopic to its shadow
  have hshadow : ((⟨Subtype.val, continuous_subtype_val⟩ : C(L, X)).comp r).Homotopic ι := ⟨
    { toFun := fun p => k ⟨((co p.2).1.1, (p.1 : ℝ) * (co p.2).1.2),
        hstar _ (co p.2).2 _ p.1.2⟩
      continuous_toFun := hk.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      map_zero_left := fun z => by simp [r, ← hk₀]
      map_one_left := fun z => by simp [hco, ι] }⟩
  have hr : (Path.Homotopic.Quotient.mk γ).map r = .refl (r e) := by
    refine (fundamentalGroup_map_injective_iff _ _).1 (hinj (r e)) _ ?_
    have h := map_eq_refl_of_homotopic hshadow _ hq
    rwa [Path.Homotopic.Quotient.map_comp] at h
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.eq] at hr
  obtain ⟨G⟩ := hr
  -- a height on the side of the loop that fits the whole homotopy
  obtain ⟨U, V, hU, hV, hGU, hzV, hUV⟩ := generalized_tube_lemma (isCompact_range G.continuous)
    (isCompact_singleton (x := (0 : ℝ))) hΩ (by
      rintro ⟨s, t⟩ ⟨-, rfl : t = 0⟩
      exact h₀ s)
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV 0 (hzV rfl)
  set a : ℝ := (co e).1.2 with ha
  set d : ℝ := if 0 < a then δ / 2 else -(δ / 2) with hd
  have hdV : d ∈ V := hδV <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, hd]
    split_ifs <;> simp only [abs_neg, abs_of_pos (half_pos hδ)] <;> linarith
  have hda : 0 < a * d := by
    rcases (hne e).lt_or_gt with h | h
    · rw [hd, if_neg (not_lt.2 h.le)]; exact mul_pos_of_neg_of_neg h (by linarith)
    · rw [hd, if_pos h]; exact mul_pos h (half_pos hδ)
  -- the part of the collar over the homotopy, on that side
  let Y : Set ↥(Lᶜ ∩ B) := {z | (co z).1.1 ∈ U ∧ 0 < a * (co z).1.2}
  have hγY : ∀ t, γ t ∈ Y := fun t => by
    refine ⟨hGU ⟨(0, t), G.apply_zero t⟩, ?_⟩
    have hc : Continuous fun s : I => a * (co (γ s)).1.2 := by fun_prop
    by_contra h
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hc
      ⟨not_lt.1 h, by simp only [γ.source, a, mul_self_nonneg]⟩
    exact mul_ne_zero (hne e) (hne _) hs
  have hcoe : ∀ p : Ω, p.1.2 ≠ 0 → k p ∈ Lᶜ ∩ B := fun p hp =>
    ⟨fun h => hp (hmem p h), mem_range_self p⟩
  have hmix : ∀ (u : I) (z : Y),
      ∃ h : ((co z.1).1.1, (1 - (u : ℝ)) * (co z.1).1.2 + u * d) ∈ Ω,
        0 < a * ((1 - (u : ℝ)) * (co z.1).1.2 + u * d) ∧ k ⟨_, h⟩ ∈ Lᶜ ∩ B := fun u z => by
    set t := (co z.1).1.2 with ht
    have hpos : 0 < a * ((1 - (u : ℝ)) * t + u * d) := by
      rw [show a * ((1 - (u : ℝ)) * t + u * d) = (1 - u) * (a * t) + u * (a * d) by ring]
      rcases eq_or_lt_of_le u.2.1 with h | h
      · rw [← h]; linarith [z.2.2]
      · linarith [mul_pos h hda, mul_nonneg (sub_nonneg.2 u.2.2) z.2.2.le]
    -- it is a shrunk copy of the larger of the two heights
    have hmemΩ : ((co z.1).1.1, (1 - (u : ℝ)) * t + u * d) ∈ Ω := by
      rcases le_or_gt |t| |d| with hle | hle
      · have hd0 : d ≠ 0 := fun h => by simp [h] at hda
        have h := hstar _ (hUV (mk_mem_prod z.2.1 hdV)) (((1 - (u : ℝ)) * t + u * d) / d) ?_
        · rwa [div_mul_cancel₀ _ hd0] at h
        have htd : 0 ≤ t / d ∧ t / d ≤ 1 := by
          refine ⟨?_, (le_abs_self _).trans ((abs_div t d).trans_le
            ((div_le_one (abs_pos.2 hd0)).2 hle))⟩
          rw [show t / d = (a * t) / (a * d) from (mul_div_mul_left t d (fun h => by
            simp [h] at hda)).symm]
          exact div_nonneg z.2.2.le hda.le
        rw [show ((1 - (u : ℝ)) * t + u * d) / d = (1 - u) * (t / d) + u by field_simp]
        constructor <;> nlinarith [u.2.1, u.2.2, htd.1, htd.2]
      · have ht0 : t ≠ 0 := hne _
        have h := hstar _ (co z.1).2 (((1 - (u : ℝ)) * t + u * d) / t) ?_
        · rwa [div_mul_cancel₀ _ ht0] at h
        have htd : 0 ≤ d / t ∧ d / t ≤ 1 := by
          refine ⟨?_, (le_abs_self _).trans ((abs_div d t).trans_le
            ((div_le_one (abs_pos.2 ht0)).2 hle.le))⟩
          rw [show d / t = (a * d) / (a * t) from (mul_div_mul_left d t (fun h => by
            simp [h] at hda)).symm]
          exact div_nonneg hda.le z.2.2.le
        rw [show ((1 - (u : ℝ)) * t + u * d) / t = (1 - u) + u * (d / t) by field_simp]
        constructor <;> nlinarith [u.2.1, u.2.2, htd.1, htd.2]
    exact ⟨hmemΩ, hpos, hcoe _ fun h => by simp only at h; rw [h, mul_zero] at hpos; linarith⟩
  have hcok : ∀ (p : Ω) (h : k p ∈ Lᶜ ∩ B), co ⟨k p, h⟩ = p := fun p h =>
    hk.injective (hco ⟨k p, h⟩)
  let push : I → Y → Y := fun u z =>
    ⟨⟨k ⟨_, (hmix u z).fst⟩, (hmix u z).snd.2⟩, by
      show (co _).1.1 ∈ U ∧ _
      rw [hcok]
      exact ⟨z.2.1, (hmix u z).snd.1⟩⟩
  have hpush : Continuous fun p : I × Y => push p.1 p.2 :=
    ((hk.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _).subtype_mk _
  let g₁ : C(Y, Y) := ⟨push 1, hpush.comp (Continuous.prodMk_right 1)⟩
  have hg : (ContinuousMap.id Y).Homotopic g₁ := ⟨
    { toFun := fun p => push p.1 p.2
      continuous_toFun := hpush
      map_zero_left := fun z => Subtype.ext (Subtype.ext (by
        show k _ = _
        simp [hco]))
      map_one_left := fun z => rfl }⟩
  -- there the loop dies
  let y : Y := ⟨e, γ.source ▸ hγY 0⟩
  let γY : Path y y := pathInSet γ hγY
  have hγY0 : (Path.Homotopic.Quotient.mk γY).map g₁ = .refl (g₁ y) := by
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.eq]
    have hG : ∀ p : I × I, ∃ h : ((G p, d) : L × ℝ) ∈ Ω, k ⟨_, h⟩ ∈ Lᶜ ∩ B := fun p =>
      ⟨hUV (mk_mem_prod (hGU ⟨p, rfl⟩) hdV),
        hcoe _ fun h => by simp only at h; rw [h, mul_zero] at hda; exact lt_irrefl _ hda⟩
    let H : I × I → Y := fun p => ⟨⟨k ⟨_, (hG p).fst⟩, (hG p).snd⟩, by
      show (co _).1.1 ∈ U ∧ _
      rw [hcok]
      exact ⟨hGU ⟨p, rfl⟩, hda⟩⟩
    have hH : Continuous H :=
      ((hk.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _).subtype_mk _
    refine ⟨
      { toFun := H
        continuous_toFun := hH
        map_zero_left := fun t => Subtype.ext (Subtype.ext (congrArg k (Subtype.ext ?_)))
        map_one_left := fun t => Subtype.ext (Subtype.ext (congrArg k (Subtype.ext ?_)))
        prop' := fun s t ht => ?_ }⟩
    · simp [G.apply_zero t, γY, pathInSet, r]
    · simp [G.apply_one t, y, r]
    · refine Subtype.ext (Subtype.ext (congrArg k (Subtype.ext ?_)))
      simp [G.eq_fst s ht, γY, pathInSet, r]
  have h := map_eq_refl_of_homotopic hg _ hγY0
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.eq] at h
  rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
  exact (h.map ⟨Subtype.val, continuous_subtype_val⟩ :)

end Canon

end
