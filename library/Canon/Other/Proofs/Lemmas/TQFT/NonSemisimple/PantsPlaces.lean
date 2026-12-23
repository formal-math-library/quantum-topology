import Canon.Other.Proofs.Lemmas.Topology.ArcWinding
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNetMotion

/-!
# The places of the upper ports of a net

Two nets in the slice of the round pants with the same free ends that have one lower and two
upper ports do not have the upper places exchanged: in the normal forms on one square the three
legs from the places would swap two of their free ends.

## Main results

* `Canon.RoundPants.IsPlaneNet.false_of_swapped`
-/

noncomputable section

open Set Function Complex
open scoped ComplexConjugate

namespace Canon.RoundPants

namespace IsPlaneNet

variable {ι : Type*} {sq sq' : ℝ × ℝ → ℂ} {arc arc' : ι → ℝ → ℂ} {port : ι → Option (Fin 2)}
  {pos pos' : ι → ℝ × ℝ}

/-- Bottom to the left upper to the right upper place is positively oriented. -/
private theorem triangle_im_pos {x₀ x₁ x₂ : ℝ} (h : x₁ < x₂) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    let p : Fin 3 → ℂ :=
      ![sliceSquare z ε (x₀, 0), sliceSquare z ε (x₁, 1), sliceSquare z ε (x₂, 1)]
    ∀ i : Fin 3, 0 < ((p i - p (i + 1)) / (p i - p (i + 2))).im := by
  intro p i
  have hd : ∀ a b : ℝ × ℝ, sliceSquare z ε a - sliceSquare z ε b =
      (ε : ℂ) * ⟨a.1 - b.1, a.2 - b.2⟩ := fun a b ↦ by
    rw [sliceSquare, sliceSquare, add_sub_add_left_eq_sub, ← mul_sub]
    rfl
  have key : ∀ a b c : ℝ × ℝ, 0 < (a.2 - b.2) * (a.1 - c.1) - (a.1 - b.1) * (a.2 - c.2) →
      0 < ((sliceSquare z ε a - sliceSquare z ε b) /
        (sliceSquare z ε a - sliceSquare z ε c)).im := fun a b c habc ↦ by
    rw [hd, hd, mul_div_mul_left _ _ (ofReal_ne_zero.2 hε.ne'), Complex.div_im, ← sub_div]
    refine div_pos habc (normSq_pos.2 fun e ↦ ?_)
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp only [zero_re, zero_im] at h1 h2
    rw [h1, h2] at habc
    simp at habc
  fin_cases i <;> refine key _ _ _ ?_ <;> norm_num <;> linarith

/-- Two nets with the same free ends and one lower and two upper ports do not exchange the upper
places. -/
theorem false_of_swapped [Finite ι] (hN : IsPlaneNet sq arc port pos)
    (hN' : IsPlaneNet sq' arc' port pos')
    (hfree : ∀ l (b : Fin 2), port l ≠ some b → arc' l (b : ℕ) = arc l (b : ℕ)) {i j₁ j₂ : ι}
    (hi : port i = some 1) (hj₁ : port j₁ = some 0) (hj₂ : port j₂ = some 0) (hne : j₁ ≠ j₂)
    (hlow : (pos i).2 = 0) (hup₁ : (pos j₁).2 = 1) (hup₂ : (pos j₂).2 = 1)
    (h0 : pos' i = pos i) (h1 : pos' j₁ = pos j₂) (h2 : pos' j₂ = pos j₁) : False := by
  classical
  wlog hx : (pos j₁).1 ≤ (pos j₂).1 generalizing j₁ j₂
  · exact this hj₂ hj₁ hne.symm hup₂ hup₁ h2 h1 (le_of_not_ge hx)
  have hz : (2 * I : ℂ) ∈ slice := mem_slice.2 (by
    refine ⟨by simp, by norm_num, ?_, ?_⟩ <;>
      rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] <;>
      norm_num)
  let v : (ι → ℝ → ℂ) → ι → Fin 2 → ℂ := fun a l b ↦
    if port l = some b then I else deriv (a l) ((b : ℕ) : ℝ)
  obtain ⟨δ, hδ, hform⟩ := hN.exists_normalForm (v := v arc)
    (fun l b hb ↦ ⟨1, one_pos, by simp [v, hb]⟩) (fun l b hb ↦ by simp [v, hb]) hz
  obtain ⟨δ', hδ', hform'⟩ := hN'.exists_normalForm (v := v arc')
    (fun l b hb ↦ ⟨1, one_pos, by simp [v, hb]⟩) (fun l b hb ↦ by simp [v, hb]) hz
  set ε : ℝ := min δ δ'
  have hε : 0 < ε := lt_min hδ hδ'
  obtain ⟨-, -, -, -, g, -, -, -, -, -, hg, -, hgfree, -⟩ := hform ε ⟨hε, min_le_left _ _⟩
  obtain ⟨-, -, -, -, g', -, -, -, -, -, hg', -, hgfree', -⟩ := hform' ε ⟨hε, min_le_right _ _⟩
  -- the legs from the places
  set k : Fin 3 → ι := ![i, j₁, j₂]
  set k' : Fin 3 → ι := fun a ↦ k (Equiv.swap 1 2 a)
  set s : Fin 3 → Fin 2 := ![1, 0, 0]
  set θ : Fin 3 → ℝ → ℝ := fun a t ↦ if a = 0 then 1 - t else t
  have hθ : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, θ a t ∈ Icc (0 : ℝ) 1 := fun a t ht ↦ by
    unfold θ; split_ifs
    exacts [⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩, ht]
  have hθ0 : ∀ a, θ a 0 = ((s a : ℕ) : ℝ) := fun a ↦ by fin_cases a <;> simp [θ, s]
  have hθ1 : ∀ a, θ a 1 = ((Equiv.swap 0 1 (s a) : Fin 2) : ℕ) := fun a ↦ by
    fin_cases a <;> simp [θ, s]
  have hk : Injective k := by
    have e₁ : i ≠ j₁ := fun e ↦ by rw [e, hj₁] at hi; simp at hi
    have e₂ : i ≠ j₂ := fun e ↦ by rw [e, hj₂] at hi; simp at hi
    intro a b
    fin_cases a <;> fin_cases b <;> simp [k, e₁, e₂, hne, e₁.symm, e₂.symm, hne.symm]
  have hsw : ∀ a, s (Equiv.swap 1 2 a) = s a := by decide +kernel
  have hport : ∀ a, port (k a) = some (s a) := fun a ↦ by fin_cases a <;> simpa [k, s]
  have hport' : ∀ a, port (k' a) = some (s a) := fun a ↦ hsw a ▸ hport _
  have hposk : ∀ a, pos' (k' a) = pos (k a) := fun a ↦ by
    fin_cases a <;> simp [k', k, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2]
  set γ : Fin 3 → ℝ → ℂ := fun a t ↦ g (k a) (θ a t)
  set γ' : Fin 3 → ℝ → ℂ := fun a t ↦ g' (k' a) (θ a t)
  have hcont : ∀ (a : Fin 3) {f : ℝ → ℂ}, Continuous f →
      ContinuousOn (fun t ↦ f (θ a t)) (Icc 0 1) := fun a f hf ↦
    (hf.comp (by unfold θ; split_ifs <;> fun_prop)).continuousOn
  have hother : ∀ a, port (k a) ≠ some (Equiv.swap 0 1 (s a)) := fun a e ↦ by
    have := Option.some_injective _ ((hport a).symm.trans e)
    revert this
    generalize s a = b
    revert b
    decide
  have hend : ∀ a, γ' a 1 = γ (Equiv.swap 1 2 a) 1 := fun a ↦ by
    simp only [γ, γ', hθ1, hsw]
    have h := hother (Equiv.swap 1 2 a)
    rw [hsw] at h
    rw [hgfree' _ _ h, hgfree _ _ h, hfree _ _ h]
  have hstart : ∀ a, γ a 0 = sliceSquare (2 * I) ε (pos (k a)) ∧ γ' a 0 = γ a 0 := fun a ↦ by
    simp only [γ, γ', hθ0]
    rw [(hg.port_end _ _ (hport a)).2.2.1, (hg'.port_end _ _ (hport' a)).2.2.1, hposk]
    exact ⟨rfl, rfl⟩
  refine false_of_legs_swapped (convex_sliceSquare_image (z₀ := 2 * I) hε) (γ := γ) (γ' := γ')
    (fun a ↦ hcont a (hg.contDiff_arc _).continuous)
    (fun a ↦ hcont a (hg'.contDiff_arc _).continuous)
    (fun a ↦ ⟨(hstart a).2.symm, (hstart a).1 ▸ ⟨_, hg.pos_mem (hport a), rfl⟩⟩) hend
    (fun a b hab x hx y hy ↦ ⟨fun e ↦ hab (hk (congrArg Prod.fst
        (hg.injOn_arc (x₁ := (_, _)) (hθ a x hx) (x₂ := (_, _)) (hθ b y hy) e))),
      fun e ↦ hab ((Equiv.swap 1 2).injective (hk (congrArg Prod.fst
        (hg'.injOn_arc (x₁ := (_, _)) (hθ a x hx) (x₂ := (_, _)) (hθ b y hy) e))))⟩)
    (fun a t ht ↦ ?_) ?_ (d := fun a ↦ outward (γ a 1)) (fun a ↦ outward_ne_zero _)
    fun a q hq hqne r hr ↦ ?_
  · have key : ∀ {f : ι → ℝ → ℂ} {P : ι → ℝ × ℝ} {l : ι},
        IsPlaneNet (sliceSquare (2 * I) ε) f port P → port l = some (s a) →
        f l (θ a t) ∈ sliceSquare (2 * I) ε '' Icc 0 1 → t = 0 := fun hf hl hm ↦ by
      by_contra h0
      refine hf.notMem_square _ (hθ a t ht) (fun b hb e ↦ h0 ?_) hm
      obtain rfl : s a = b := Option.some_injective _ (hl.symm.trans hb)
      rw [← hθ0] at e
      simp only [θ] at e
      split_ifs at e <;> linarith
    exact ⟨key hg (hport a), key hg' (hport' a)⟩
  · have h := triangle_im_pos (x₀ := (pos i).1) (lt_of_le_of_ne hx fun e ↦ hne ?_) (2 * I) hε
    · have hp : ∀ a, γ a 0 = ![sliceSquare (2 * I) ε ((pos i).1, 0),
          sliceSquare (2 * I) ε ((pos j₁).1, 1), sliceSquare (2 * I) ε ((pos j₂).1, 1)] a :=
        fun a ↦ by
          rw [(hstart a).1]
          fin_cases a
          exacts [congrArg (sliceSquare _ ε) (Prod.ext rfl hlow),
            congrArg (sliceSquare _ ε) (Prod.ext rfl hup₁),
            congrArg (sliceSquare _ ε) (Prod.ext rfl hup₂)]
      intro a
      simpa only [hp] using h a
    · refine congrArg Prod.fst (hg.injOn_arc (x₁ := (j₁, (0 : ℝ))) ?_ (x₂ := (j₂, (0 : ℝ))) ?_ ?_)
      · simp
      · simp
      · have e₁ := (hg.port_end _ _ hj₁).2.2.1
        have e₂ := (hg.port_end _ _ hj₂).2.2.1
        simp only [Fin.val_zero, Nat.cast_zero] at e₁ e₂ ⊢
        rw [e₁, e₂, show pos j₁ = pos j₂ from Prod.ext e (hup₁.trans hup₂.symm)]
  · obtain ⟨him, hD, hns, -⟩ := hg.free_end (k a) _ (hother a)
    simp only [γ, hθ1] at hqne ⊢
    suffices hq' : 0 < q.im ∧ slicePoint q ∈ region from
      ne_outward_ray him hD hns hq'.1 hq'.2 hqne hr
    rcases hq with ⟨p, hp, rfl⟩ | hq | hq
    · have := slicePoint_mem_interior (hg.mapsTo_square hp)
      exact ⟨this.2, interior_subset this.1⟩
    all_goals obtain ⟨b, x, hx, rfl⟩ := mem_iUnion.1 hq
    exacts [hg.arc_mem_or _ (hθ b x hx), hg'.arc_mem_or _ (hθ b x hx)]

end IsPlaneNet

end Canon.RoundPants

end
