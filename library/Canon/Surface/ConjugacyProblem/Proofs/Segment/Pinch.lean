/-
The loop along two curves through three crossings with the middle one in the middle on both.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Corner
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Pair

/-!
# Three crossings in one order

Let three crossings of two short arcs come in the same or in the opposite order along both.  The
loop along `c` to the middle one, along `d` to the last, back along `c` and along `d` to the first
touches itself at the middle crossing only.  A straight segment in a chart at that crossing makes
it free of double points and keeps its weight, so its deck transformation is trivial or keeps a
preconnected set over the multicurve.

## Main results

* `NormalSurfaces.Conjugacy.exists_move_of_pinch`: the transformation.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology Interval

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {ι κ : Type} [Fintype ι]
  [Finite κ] {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → F}

/-- The loop along `c` from `x₁` to `x₂`, along `d` from `y₂` to `y₃`, back along `c` to `x₂` and
along `d` from `y₂` to `y₁`. -/
def pinchLoop (c d : SimpleClosedCurve (𝓡 2) F) (x₁ x₂ x₃ y₁ y₂ y₃ t : ℝ) : F :=
  if t ≤ 1 / 4 then c (x₁ + 4 * t * (x₂ - x₁))
  else if t ≤ 1 / 2 then d (y₂ + (4 * t - 1) * (y₃ - y₂))
  else if t ≤ 3 / 4 then c (x₃ + (4 * t - 2) * (x₂ - x₃))
  else d (y₂ + (4 * t - 3) * (y₁ - y₂))

omit [CompactSpace F] [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The loop runs along the two curves. -/
theorem pinchLoop_mem (c d : SimpleClosedCurve (𝓡 2) F) (x₁ x₂ x₃ y₁ y₂ y₃ t : ℝ) :
    pinchLoop c d x₁ x₂ x₃ y₁ y₂ y₃ t ∈ c.range ∪ d.range := by
  unfold pinchLoop
  split_ifs
  exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]

omit [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The loop is continuous and closes at the first crossing. -/
theorem pinchLoop_closed {c d : SimpleClosedCurve (𝓡 2) F} {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (h₁ : c x₁ = d y₁) (h₂ : c x₂ = d y₂) (h₃ : c x₃ = d y₃) :
    Continuous (pinchLoop c d x₁ x₂ x₃ y₁ y₂ y₃) ∧
      pinchLoop c d x₁ x₂ x₃ y₁ y₂ y₃ 0 = c x₁ ∧ pinchLoop c d x₁ x₂ x₃ y₁ y₂ y₃ 1 = c x₁ := by
  have hcc := c.contMDiff_toFun.continuous
  have hdc := d.contMDiff_toFun.continuous
  refine ⟨?_, by simp [pinchLoop], by norm_num [pinchLoop, h₁]⟩
  refine Continuous.if_le (hcc.comp (by fun_prop)) (Continuous.if_le (hdc.comp (by fun_prop))
    (Continuous.if_le (hcc.comp (by fun_prop)) (hdc.comp (by fun_prop)) continuous_id
      continuous_const fun t ht => ?_) continuous_id continuous_const fun t ht => ?_)
    continuous_id continuous_const fun t ht => ?_
  all_goals obtain rfl : t = _ := ht; norm_num [h₂, h₃]

/-- Where the parameter of the loop on the second curve lies, and which pass it belongs to. -/
theorem pinch_param_spec {y₁ y₂ y₃ t : ℝ} (hy : y₁ < y₂ ∧ y₂ < y₃ ∨ y₃ < y₂ ∧ y₂ < y₁)
    (ht : 1 / 4 < t ∧ t ≤ 1 / 2 ∨ 3 / 4 < t ∧ t < 1) :
    let q := if t ≤ 1 / 2 then y₂ + (4 * t - 1) * (y₃ - y₂) else y₂ + (4 * t - 3) * (y₁ - y₂)
    q ∈ [[y₁, y₃]] ∧ q ≠ y₁ ∧ q ≠ y₂ ∧
      (y₁ < y₃ → (t ≤ 1 / 2 ↔ y₂ < q)) ∧ (y₃ < y₁ → (t ≤ 1 / 2 ↔ q < y₂)) := by
  intro q
  simp only [q]
  rcases ht with h | h
  · rw [if_pos h.2]
    simp only [h.2, true_iff]
    rcases hy with h' | h'
    · have : y₂ < y₂ + (4 * t - 1) * (y₃ - y₂) := by nlinarith
      refine ⟨mem_uIcc.2 (.inl ⟨by linarith, by nlinarith⟩), by linarith, this.ne',
        fun _ => this, fun h'' => by linarith⟩
    · have : y₂ + (4 * t - 1) * (y₃ - y₂) < y₂ := by nlinarith
      refine ⟨mem_uIcc.2 (.inr ⟨by nlinarith, by linarith⟩), by linarith, this.ne,
        fun h'' => by linarith, fun _ => this⟩
  · have hn : ¬ t ≤ 1 / 2 := by linarith
    rw [if_neg hn]
    simp only [hn, false_iff, not_lt]
    rcases hy with h' | h'
    · have h1 : y₂ + (4 * t - 3) * (y₁ - y₂) < y₂ := by nlinarith
      have h2 : y₁ < y₂ + (4 * t - 3) * (y₁ - y₂) := by nlinarith
      exact ⟨mem_uIcc.2 (.inl ⟨h2.le, by linarith⟩), h2.ne', h1.ne, fun _ => h1.le,
        fun h'' => by linarith⟩
    · have h1 : y₂ < y₂ + (4 * t - 3) * (y₁ - y₂) := by nlinarith
      have h2 : y₂ + (4 * t - 3) * (y₁ - y₂) < y₁ := by nlinarith
      exact ⟨mem_uIcc.2 (.inr ⟨by linarith, h2.le⟩), h2.ne, h1.ne', fun h'' => by linarith,
        fun _ => h1.le⟩

omit [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Off a short interval about the first pass of the middle crossing the loop has no double point
and meets a set as often at most as the two arcs. -/
theorem pinchLoop_params {c d : SimpleClosedCurve (𝓡 2) F} {x₁ x₂ x₃ y₁ y₂ y₃ η : ℝ}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (hx : x₃ < x₁ + 1)
    (hy : y₁ < y₂ ∧ y₂ < y₃ ∨ y₃ < y₂ ∧ y₂ < y₁) (hy' : |y₃ - y₁| < 1) (h₃ : c x₃ = d y₃)
    (hfree : ∀ x ∈ Icc x₁ x₃, ∀ y ∈ [[y₁, y₃]], c x = d y →
      (x = x₁ ∧ y = y₁) ∨ (x = x₂ ∧ y = y₂) ∨ (x = x₃ ∧ y = y₃))
    (hη : 0 < η) :
    InjOn (pinchLoop c d x₁ x₂ x₃ y₁ y₂ y₃) (Ico 0 1 \ Ioo (1 / 4 - η) (1 / 4 + η)) ∧
      ∀ A : Set F, c x₁ ∉ A → c x₃ ∉ A →
        ((Ico 0 1 \ Ioo (1 / 4 - η) (1 / 4 + η)) ∩
            pinchLoop c d x₁ x₂ x₃ y₁ y₂ y₃ ⁻¹' A).encard ≤
          (Ioo x₁ x₃ ∩ c.toFun ⁻¹' A).encard +
            (Ioo (min y₁ y₃) (max y₁ y₃) ∩ d.toFun ⁻¹' A).encard := by
  set M : Set ℝ := Ioo (1 / 4 - η) (1 / 4 + η) with hM
  set T : Set ℝ := Ico (0 : ℝ) 1 \ M with hT
  set A₁ : ℝ → ℝ := fun t => x₁ + 4 * t * (x₂ - x₁) with hA
  set B : ℝ → ℝ := fun t => y₂ + (4 * t - 1) * (y₃ - y₂) with hB
  set A' : ℝ → ℝ := fun t => x₃ + (4 * t - 2) * (x₂ - x₃) with hA'
  set B' : ℝ → ℝ := fun t => y₂ + (4 * t - 3) * (y₁ - y₂) with hB'
  set e : ℝ → F := pinchLoop c d x₁ x₂ x₃ y₁ y₂ y₃ with he
  set S : Set ℝ := Iic (1 / 4) ∪ Ioc (1 / 2) (3 / 4) with hS
  set P : ℝ → ℝ := fun t => if t ≤ 1 / 4 then A₁ t else A' t with hP
  set Q : ℝ → ℝ := fun t => if t ≤ 1 / 2 then B t else B' t with hQ
  have hfS : ∀ t ∈ T ∩ S, e t = c (P t) := by
    rintro t ⟨htT, h | h⟩
    · simp only [mem_Iic] at h
      simp only [he, pinchLoop, A₁, A', hP, if_pos h]
    · simp only [mem_Ioc] at h
      simp only [he, pinchLoop, A₁, A', hP, if_neg (by linarith [h.1] : ¬ t ≤ 1 / 4),
        if_neg (by linarith [h.1] : ¬ t ≤ 1 / 2), if_pos h.2]
  have hnS : ∀ {t}, t ∈ T \ S → 1 / 4 < t ∧ t ≤ 1 / 2 ∨ 3 / 4 < t ∧ t < 1 := by
    rintro t ⟨htT, hn⟩
    simp only [hS, mem_union, mem_Iic, mem_Ioc, not_or, not_and_or, not_le, not_lt] at hn
    rcases hn.2 with h | h
    · exact .inl ⟨hn.1, h⟩
    · exact .inr ⟨h, htT.1.2⟩
  have hfD : ∀ t ∈ T \ S, e t = d (Q t) := by
    intro t ht
    rcases hnS ht with h | h
    · simp only [he, pinchLoop, B, B', hQ, if_neg (by linarith [h.1] : ¬ t ≤ 1 / 4), if_pos h.2]
    · simp only [he, pinchLoop, B, B', hQ, if_neg (by linarith [h.1] : ¬ t ≤ 1 / 4),
        if_neg (by linarith [h.1] : ¬ t ≤ 1 / 2), if_neg (by linarith [h.1] : ¬ t ≤ 3 / 4)]
  have hT4 : ∀ {t}, t ∈ T → t ≠ 1 / 4 := fun {t} ht h =>
    ht.2 (h.symm ▸ ⟨by linarith, by linarith⟩)
  have hPmem : ∀ t ∈ T ∩ S, t < 1 / 4 ∧ P t = A₁ t ∧ x₁ ≤ A₁ t ∧ A₁ t < x₂ ∨
      1 / 2 < t ∧ P t = A' t ∧ x₂ ≤ A' t ∧ A' t < x₃ := by
    rintro t ⟨htT, h | h⟩
    · have h4 : t < 1 / 4 := h.lt_of_ne (hT4 htT)
      refine .inl ⟨h4, if_pos h, ?_, ?_⟩ <;> simp only [hA] <;> nlinarith [htT.1.1]
    · refine .inr ⟨h.1, if_neg (by linarith [h.1] : ¬ t ≤ 1 / 4), ?_, ?_⟩ <;>
        simp only [hA'] <;> nlinarith [h.1, h.2]
  have hPI : ∀ t ∈ T ∩ S, P t ∈ Ico x₁ x₃ := fun t ht => by
    rcases hPmem t ht with ⟨-, h, h1, h2⟩ | ⟨-, h, h1, h2⟩ <;> rw [h] <;>
      constructor <;> linarith
  have hPi : InjOn P (T ∩ S) := fun t ht t' ht' eq => by
    rcases hPmem t ht with ⟨-, h, h1, h2⟩ | ⟨-, h, h1, h2⟩ <;>
      rcases hPmem t' ht' with ⟨-, h', h1', h2'⟩ | ⟨-, h', h1', h2'⟩ <;> rw [h, h'] at eq
    · simp only [hA] at eq
      exact mul_right_cancel₀ (sub_ne_zero.2 hx₁₂.ne') (by linarith)
    · linarith
    · linarith
    · simp only [hA'] at eq
      exact mul_right_cancel₀ (sub_ne_zero.2 hx₂₃.ne) (by linarith)
  have hy₁₂ : y₁ ≠ y₂ ∧ y₂ ≠ y₃ := by
    rcases hy with h | h
    exacts [⟨h.1.ne, h.2.ne⟩, ⟨h.2.ne', h.1.ne'⟩]
  have hQmem : ∀ t ∈ T \ S, Q t ∈ [[y₁, y₃]] ∧ Q t ≠ y₁ ∧ Q t ≠ y₂ ∧
      (y₁ < y₃ → (t ≤ 1 / 2 ↔ y₂ < Q t)) ∧ (y₃ < y₁ → (t ≤ 1 / 2 ↔ Q t < y₂)) := fun t ht =>
    pinch_param_spec hy (hnS ht)
  have hQi : InjOn Q (T \ S) := by
    intro t ht t' ht' eq
    have hiff : t ≤ 1 / 2 ↔ t' ≤ 1 / 2 := by
      rcases hy with h | h
      · rw [(hQmem t ht).2.2.2.1 (by linarith), (hQmem t' ht').2.2.2.1 (by linarith), eq]
      · rw [(hQmem t ht).2.2.2.2 (by linarith), (hQmem t' ht').2.2.2.2 (by linarith), eq]
    by_cases h : t ≤ 1 / 2
    · simp only [hQ, if_pos h, if_pos (hiff.1 h), hB] at eq
      exact mul_right_cancel₀ (sub_ne_zero.2 hy₁₂.2.symm) (by linarith)
    · simp only [hQ, if_neg h, if_neg (fun h' => h (hiff.2 h')), hB'] at eq
      exact mul_right_cancel₀ (sub_ne_zero.2 hy₁₂.1) (by linarith)
  have hrest : InjOn e T := by
    refine injOn_of_params hfS hfD hPi hQi ?_ ?_ fun t ht t' ht' eq => ?_
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ eq
      exact eq_of_abs_sub_lt c.injective_mod eq (abs_sub_lt_iff.2
        ⟨by linarith [(hPI t' ht').2, (hPI t ht).1],
          by linarith [(hPI t ht).2, (hPI t' ht').1]⟩)
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ eq
      exact eq_of_abs_sub_lt d.injective_mod eq
        ((abs_sub_le_of_uIcc_subset_uIcc
          (uIcc_subset_uIcc (hQmem t ht).1 (hQmem t' ht').1)).trans_lt hy')
    · rcases hfree _ (Ico_subset_Icc_self (hPI t ht)) _ (hQmem t' ht').1 eq with
        ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
      exacts [(hQmem t' ht').2.1 h, (hQmem t' ht').2.2.1 h, (hPI t ht).2.ne h]
  refine ⟨hrest, fun A hA₁ hA₃ => encard_le_of_params hfS hfD hPi hQi (fun t ht h => ?_)
    fun t ht h => ?_⟩
  · exact ⟨(hPI t ht).1.lt_of_ne fun e => hA₁ (e ▸ h), (hPI t ht).2⟩
  · obtain ⟨hm, hne, -⟩ := hQmem t ht
    refine ⟨hm.1.lt_of_ne fun e => ?_, hm.2.lt_of_ne fun e => ?_⟩
    · rcases min_choice y₁ y₃ with h' | h' <;> rw [h'] at e
      exacts [hne e.symm, hA₃ (by rw [h₃, e]; exact h)]
    · rcases max_choice y₁ y₃ with h' | h' <;> rw [h'] at e
      exacts [hne e, hA₃ (by rw [h₃, ← e]; exact h)]

omit [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The lift of the loop, arc by arc. -/
theorem pinchLoop_lift {c d : SimpleClosedCurve (𝓡 2) F} (hp : IsCoveringMap p)
    {γ β : C(ℝ, E)} (hγ : ∀ t, p (γ t) = c t) (hβ : ∀ t, p (β t) = d t)
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (h₁ : c x₁ = d y₁) (h₂ : β y₂ = γ x₂)
    {g' : deckTransformations p} (h₃ : g' • β y₃ = γ x₃) :
    ∃ (δ : C(ℝ, E)) (g : deckTransformations p),
      (∀ t, p (δ t) = (pinchLoop c d x₁ x₂ x₃ y₁ y₂ y₃ ∘ Int.fract) t) ∧
      (∀ t, δ (t + 1) = g • δ t) ∧ g • γ x₁ = g'⁻¹ • β y₁ := by
  have hcd₂ : c x₂ = d y₂ := by rw [← hγ, ← h₂, hβ]
  have hcd₃ : c x₃ = d y₃ := by rw [← hγ, ← h₃, show p (g' • β y₃) = p (β y₃) from g'.2 _, hβ]
  obtain ⟨hec, he0, he1⟩ := pinchLoop_closed h₁ hcd₂ hcd₃
  set e := pinchLoop c d x₁ x₂ x₃ y₁ y₂ y₃ with he
  set ψ := e ∘ Int.fract with hψdef
  have hψ : Continuous ψ := hec.continuousOn.comp_fract'' (he0.trans he1.symm)
  set A : ℝ → ℝ := fun t => x₁ + 4 * t * (x₂ - x₁) with hA
  set B : ℝ → ℝ := fun t => y₂ + (4 * t - 1) * (y₃ - y₂) with hB
  set A' : ℝ → ℝ := fun t => x₃ + (4 * t - 2) * (x₂ - x₃) with hA'
  set B' : ℝ → ℝ := fun t => y₂ + (4 * t - 3) * (y₁ - y₂) with hB'
  -- the lift, arc by arc
  obtain ⟨δ, g, hδ0, hδ, hδg⟩ := exists_periodic_lift hp hψ (periodic_comp_fract e)
    (e₀ := γ x₁) (by rw [hγ, hψdef, comp_apply, Int.fract_zero, he0])
  have hψeq : ∀ t ∈ Icc (0 : ℝ) 1, ψ t = e t := fun t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    · rw [hψdef, comp_apply, Int.fract_eq_self.2 ⟨ht.1, h⟩]
    · simp [hψdef, he0, he1]
  have hsmul : ∀ {L : C(ℝ, E)}, Continuous fun t => g'⁻¹ • L t := fun {L} =>
    (g'⁻¹).1.continuous.comp L.continuous
  have hp' : ∀ x, p (g'⁻¹ • x) = p x := (g'⁻¹).2
  have l1 : δ (1 / 4) = β y₂ := by
    rw [lift_eq_of_eq hp δ.continuous (γ.continuous.comp (by fun_prop : Continuous A))
      (fun s hs => by
        rw [hδ, comp_apply, hγ, hψeq s ⟨hs.1, by linarith [hs.2]⟩]
        simp only [he, pinchLoop, if_pos hs.2, hA])
      (left_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)) (by simp [hδ0, hA])
      (right_mem_Icc.2 (by norm_num)), comp_apply, h₂]
    congr 1
    simp only [hA]
    ring
  have l2 : δ (1 / 2) = g'⁻¹ • γ x₃ := by
    rw [lift_eq_of_eq hp δ.continuous (β.continuous.comp (by fun_prop : Continuous B))
      (fun s hs => by
        rw [hδ, comp_apply, hβ, hψeq s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
        rcases hs.1.eq_or_lt with rfl | h
        · simp only [he, pinchLoop, hB]
          norm_num [hcd₂]
        · simp only [he, pinchLoop, if_neg h.not_ge, if_pos hs.2, hB])
      (left_mem_Icc.2 (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)) (by rw [l1]; simp [hB])
      (right_mem_Icc.2 (by norm_num)), comp_apply, ← h₃, inv_smul_smul]
    congr 1
    simp only [hB]
    ring
  have l3 : δ (3 / 4) = g'⁻¹ • β y₂ := by
    rw [lift_eq_of_eq hp δ.continuous
      (show Continuous fun t => g'⁻¹ • γ (A' t) from
        hsmul.comp (by fun_prop : Continuous A'))
      (fun s hs => by
        rw [hδ, hp', hγ, hψeq s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
        rcases hs.1.eq_or_lt with rfl | h
        · simp only [he, pinchLoop, hA']
          norm_num [hcd₃]
        · simp only [he, pinchLoop, if_neg (by linarith : ¬ s ≤ 1 / 4), if_neg h.not_ge,
            if_pos hs.2, hA'])
      (left_mem_Icc.2 (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)) (by rw [l2]; simp only [hA']; norm_num)
      (right_mem_Icc.2 (by norm_num)), h₂]
    congr 2
    simp only [hA']
    ring
  have l4 : δ 1 = g'⁻¹ • β y₁ := by
    rw [lift_eq_of_eq hp δ.continuous
      (show Continuous fun t => g'⁻¹ • β (B' t) from
        hsmul.comp (by fun_prop : Continuous B'))
      (fun s hs => by
        rw [hδ, hp', hβ, hψeq s ⟨by linarith [hs.1], hs.2⟩]
        rcases hs.1.eq_or_lt with rfl | h
        · simp only [he, pinchLoop, hB']
          norm_num [hcd₂]
        · simp only [he, pinchLoop, if_neg (by linarith : ¬ s ≤ 1 / 4),
            if_neg (by linarith : ¬ s ≤ 1 / 2), if_neg h.not_ge, hB'])
      (left_mem_Icc.2 (by norm_num : (3 / 4 : ℝ) ≤ 1)) (by rw [l3]; simp only [hB']; norm_num)
      (right_mem_Icc.2 (by norm_num))]
    congr 2
    simp only [hB']
    ring
  exact ⟨δ, g, hδ, hδg, by rw [← hδ0, ← hδg, zero_add, l4]⟩

/-- **Three crossings in one order.**  The move along the loop through them. -/
theorem exists_move_of_pinch (o : ManifoldOrientation (𝓡 2) F)
    {a : ι → SimpleClosedCurve (𝓡 2) F} {w : ι → ℕ} {C : κ → SimpleClosedCurve (𝓡 2) F}
    {c d : SimpleClosedCurve (𝓡 2) F} {σ : ℕ∞} {K : Set F} (ht : c.IsTransverse d)
    (hshort : IsShortBoundOff a w C c K σ) (hp : IsCoveringMap p)
    (hcC : ∀ j, Disjoint c.range (C j).range) (hdC : ∀ j, Disjoint d.range (C j).range)
    {γ β : C(ℝ, E)} (hγ : ∀ t, p (γ t) = c t) (hβ : ∀ t, p (β t) = d t)
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (hx : x₃ < x₁ + 1)
    (hy : y₁ < y₂ ∧ y₂ < y₃ ∨ y₃ < y₂ ∧ y₂ < y₁) (hy' : |y₃ - y₁| < 1)
    (h₁ : c x₁ = d y₁) (h₂ : β y₂ = γ x₂) {g' : deckTransformations p}
    (h₃ : g' • β y₃ = γ x₃)
    (hfree : ∀ x ∈ Icc x₁ x₃, ∀ y ∈ [[y₁, y₃]], c x = d y →
      (x = x₁ ∧ y = y₁) ∨ (x = x₂ ∧ y = y₂) ∨ (x = x₃ ∧ y = y₃))
    (hend₁ : ∀ i, c x₁ ∉ (a i).range) (hend₂ : ∀ i, c x₂ ∉ (a i).range)
    (hend₃ : ∀ i, c x₃ ∉ (a i).range)
    (hwt : arcWeight a w c.toFun (Ioo x₁ x₃) + arcWeight a w d.toFun (Ioo (min y₁ y₃) (max y₁ y₃))
      < σ) :
    ∃ g : deckTransformations p, g • γ x₁ = g'⁻¹ • β y₁ ∧
      (g = 1 ∨ ∃ (Z : Set E) (z : E), IsPreconnected Z ∧ z ∈ Z ∧
        (∀ x ∈ Z, p x ∉ K) ∧ ∀ k : ℤ, ∀ x ∈ Z, g ^ k • x ∈ Z) := by
  have hcd₂ : c x₂ = d y₂ := by rw [← hγ, ← h₂, hβ]
  have hcd₃ : c x₃ = d y₃ := by rw [← hγ, ← h₃, show p (g' • β y₃) = p (β y₃) from g'.2 _, hβ]
  obtain ⟨hec, he0, he1⟩ := pinchLoop_closed h₁ hcd₂ hcd₃
  set e := pinchLoop c d x₁ x₂ x₃ y₁ y₂ y₃ with he
  have hl : y₃ - y₂ ≠ 0 := by rcases hy with h | h <;> intro h' <;> linarith [h.1, h.2]
  set V : Set F := ((⋃ j, (C j).range) ∪ ⋃ i, (a i).range)ᶜ with hV
  have hV₂ : c x₂ ∈ V := by
    simp only [hV, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨fun j => disjoint_left.1 (hcC j) ⟨_, rfl⟩, hend₂⟩
  obtain ⟨η, f, hη, hη8, hφ, hψφ, hout, hmidinj, hmid⟩ := exists_cutCorner o ht
    (sub_ne_zero.2 hx₁₂.ne') hl hcd₂
    (((isClosed_iUnion_of_finite fun j => (C j).isCompact_range.isClosed).union
      (isClosed_iUnion_of_finite fun i => (a i).isCompact_range.isClosed)).isOpen_compl) hV₂ hec
    (he0.trans he1.symm)
    (fun u hu => by
      simp only [he, pinchLoop, if_pos (by linarith [hu.2] : 1 / 4 + u ≤ 1 / 4)]
      congr 1
      ring)
    (fun u hu => by
      rcases hu.1.eq_or_lt with rfl | h
      · simp only [he, pinchLoop]
        norm_num [hcd₂]
      · simp only [he, pinchLoop, if_neg (by linarith : ¬ 1 / 4 + u ≤ 1 / 4),
          if_pos (by linarith [hu.2] : 1 / 4 + u ≤ 1 / 2)]
        congr 1
        ring)
  obtain ⟨hrest, hcount⟩ := pinchLoop_params hx₁₂ hx₂₃ hx hy hy' hcd₃ hfree hη
  set M : Set ℝ := Ioo (1 / 4 - η) (1 / 4 + η) with hM
  have hne : ∀ {t t'}, t ∈ M → t' ∉ M → f t ≠ f t' := fun {t t'} hm hm' eq => by
    rw [hout t' hm'] at eq
    rcases pinchLoop_mem c d x₁ x₂ x₃ y₁ y₂ y₃ t' with h | h
    exacts [(hmid t hm).1 (eq.symm ▸ h), (hmid t hm).2.1 (eq.symm ▸ h)]
  have hinj : InjOn f (Ico 0 1) := by
    intro t ht t' ht' eq
    by_cases hm : t ∈ M <;> by_cases hm' : t' ∈ M
    · exact hmidinj hm hm' eq
    · exact absurd eq (hne hm hm')
    · exact absurd eq.symm (hne hm' hm)
    · rw [hout t hm, hout t' hm'] at eq
      exact hrest ⟨ht, hm⟩ ⟨ht', hm'⟩ eq
  have hfC : ∀ j t, f t ∉ (C j).range := fun j t hj => by
    by_cases hm : t ∈ M
    · exact (hmid t hm).2.2 (.inl (mem_iUnion.2 ⟨j, hj⟩))
    · rw [hout t hm] at hj
      rcases pinchLoop_mem c d x₁ x₂ x₃ y₁ y₂ y₃ t with h | h
      exacts [disjoint_left.1 (hcC j) h hj, disjoint_left.1 (hdC j) h hj]
  have hφwt : arcWeight a w (f ∘ Int.fract) (Ico 0 1) < σ := by
    refine (arcWeight_le fun i => ?_).trans_lt hwt
    rw [Ico_inter_preimage_comp_fract]
    refine (encard_le_encard fun t ht => ?_).trans (hcount _ (hend₁ i) (hend₃ i))
    have hm : t ∉ M := fun hm => (hmid t hm).2.2 (.inr (mem_iUnion.2 ⟨i, ht.2⟩))
    have hf : f t ∈ (a i).range := ht.2
    rw [hout t hm] at hf
    exact ⟨⟨ht.1, hm⟩, hf⟩
  obtain ⟨δ, g, hδ, hδg, hg⟩ := pinchLoop_lift hp hγ hβ h₁ h₂ h₃
  refine ⟨g, hg, exists_invariant_set_of_short hshort hp hψφ hφ (periodic_comp_fract f)
    (injective_mod_comp_fract hinj) (fun j t => hfC j _) ?_ hφwt hδ hδg⟩
  rw [comp_apply, Int.fract_zero, hout 0 fun h => by linarith [h.1], he0]
  exact mem_range_self _

end NormalSurfaces.Conjugacy

end
