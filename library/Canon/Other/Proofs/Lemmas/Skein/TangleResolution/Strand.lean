import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Cuts
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.TwoArcLink
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two strands of a tangle as pieces

An embedded path in a tangle over the interior of the surface is the image of an interval of times
of one component. Two disjoint such intervals are two of the pieces of one way to cut the tangle.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

/-- An interval of times of a component, shorter than a period and over the interior. -/
structure IsStrandInterval (T : Tangle F) (k : T.Comp) (a b : ℝ) : Prop where
  lt : a < b
  short : b < a + 1
  inner : Icc a b ⊆ T.innerTimes k

/-- An embedded path in the tangle over the interior runs over an interval of one component. -/
theorem exists_strandInterval [T2Space F] {δ : ℝ → F × ℝ} (hc : Continuous δ)
    (hinj : InjOn δ (Icc 0 1)) (hsub : ∀ u ∈ Icc (0 : ℝ) 1, δ u ∈ T.image)
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (δ u).1) :
    ∃ k a b, T.IsStrandInterval k a b ∧
      (fun t => (T.compPath k t).proj) '' Icc a b = δ '' Icc 0 1 ∧
      ((T.compPath k a).proj = δ 0 ∧ (T.compPath k b).proj = δ 1 ∨
        (T.compPath k a).proj = δ 1 ∧ (T.compPath k b).proj = δ 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨k, hk⟩ := mem_image_iff_componentImage.1 (hsub 0 h0)
  have hall := T.exists_componentImage_of_preconnected isPreconnected_Icc hc.continuousOn
    (fun u hu => mem_image_iff_componentImage.1 (hsub u hu)) h0 hk
  -- the parameter of the path on the component
  obtain ⟨θ, hθ, himg, hne, hin, hlt⟩ : ∃ θ : ℝ → ℝ,
      (∀ u ∈ Icc (0 : ℝ) 1, (T.compPath k (θ u)).proj = δ u) ∧
      θ '' Icc 0 1 = uIcc (θ 0) (θ 1) ∧ θ 0 ≠ θ 1 ∧ uIcc (θ 0) (θ 1) ⊆ T.innerTimes k ∧
      |θ 1 - θ 0| < 1 := by
    rcases k with i | i
    · obtain ⟨a₀, ha₀⟩ := hk
      obtain ⟨θ, hθ0, hθ, himg, hne, hlo, hhi⟩ :=
          (isCircuit_curveMap T.closedPart i).exists_lift_arc
        ⟨δ, hc⟩ hinj (by rintro _ ⟨u, hu, rfl⟩; exact hall u hu) (a := a₀) ha₀
      exact ⟨θ, hθ, hθ0.symm ▸ himg, fun e => hne (e.symm.trans hθ0), fun _ _ => trivial,
        abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · obtain ⟨g, hgc, hg⟩ := exists_continuous_parameter i (X := Icc (0 : ℝ) 1)
        (γ := fun u => δ u) (hc.comp continuous_subtype_val) fun u => hall u u.2
      let θ : ℝ → ℝ := fun u => g (projIcc 0 1 zero_le_one u)
      have hθ : ∀ u ∈ Icc (0 : ℝ) 1, θ u ∈ Icc (0 : ℝ) 1 ∧ T.arcCurve i (θ u) = δ u :=
        fun u hu => by simpa [θ, projIcc_of_mem zero_le_one hu] using hg ⟨u, hu⟩
      have hθc : Continuous θ := hgc.comp continuous_projIcc
      have hθi : InjOn θ (Icc 0 1) := fun u hu v hv e =>
        hinj hu hv ((hθ u hu).2.symm.trans ((congrArg _ e).trans (hθ v hv).2))
      have hinner : ∀ u ∈ Icc (0 : ℝ) 1, θ u ∈ Ioo (0 : ℝ) 1 := fun u hu => by
        refine (exists_endTime_eq (hθ u hu).1).resolve_right ?_
        rintro ⟨b, hb⟩
        refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint u hu) ?_
        rw [← (hθ u hu).2, ← hb]
        exact T.isTangleBand.end_boundary i b
      have himg : θ '' Icc 0 1 = uIcc (θ 0) (θ 1) := by
        rw [← uIcc_of_le (zero_le_one' ℝ)]
        rcases hθc.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hθi with hm | hm
        · exact hθc.continuousOn.image_uIcc_of_monotoneOn
            (by rw [uIcc_of_le (zero_le_one' ℝ)]; exact hm.monotoneOn)
        · exact hθc.continuousOn.image_uIcc_of_antitoneOn
            (by rw [uIcc_of_le (zero_le_one' ℝ)]; exact hm.antitoneOn)
      refine ⟨θ, fun u hu => (hθ u hu).2, himg, fun e => zero_ne_one (hθi h0 h1 e), ?_, ?_⟩
      · rw [← himg]
        rintro _ ⟨u, hu, rfl⟩
        exact hinner u hu
      · have := hinner 0 h0
        have := hinner 1 h1
        exact abs_lt.2 ⟨by linarith [this.1, (hinner 0 h0).2], by
          linarith [this.2, (hinner 0 h0).1]⟩
  have himage : (fun t => (T.compPath k t).proj) '' uIcc (θ 0) (θ 1) = δ '' Icc 0 1 := by
    rw [← himg, image_image]
    exact image_congr hθ
  obtain ⟨hl, hr⟩ := abs_lt.1 hlt
  rcases lt_or_gt_of_ne hne with h | h
  · rw [uIcc_of_le h.le] at himage hin
    exact ⟨k, θ 0, θ 1, ⟨h, by linarith, hin⟩, himage, .inl ⟨hθ 0 h0, hθ 1 h1⟩⟩
  · rw [uIcc_of_ge h.le] at himage hin
    exact ⟨k, θ 1, θ 0, ⟨h, by linarith, hin⟩, himage, .inr ⟨hθ 1 h1, hθ 0 h0⟩⟩

/-- A piece of a cutting that is a given interval, up to a whole number of periods. -/
structure IsPieceAt (c : T.Comp → Fin 6 → ℝ) (k : T.Comp) (j : Fin 5) (a b : ℝ) : Prop where
  start : ∀ τ, T.compPath k (c k j.castSucc + τ) = T.compPath k (a + τ)
  finish : ∀ τ, T.compPath k (c k j.succ + τ) = T.compPath k (b + τ)
  length : c k j.succ - c k j.castSucc = b - a

/-- The six cuts of a component around two intervals in a period. -/
def sixCuts (L a b a' b' : ℝ) : Fin 6 → ℝ := ![L, a, b, a', b', L + 1]

lemma strictMono_sixCuts {L a b a' b' : ℝ} (h1 : L < a) (h2 : a < b) (h3 : b < a') (h4 : a' < b')
    (h5 : b' < L + 1) : StrictMono (sixCuts L a b a' b') := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;> simp [sixCuts] <;> linarith

/-- An interval over the interior lies in an open period of its component that can be cut. -/
lemma exists_period {k : T.Comp} {a b : ℝ} (h : b < a + 1) (hle : a ≤ b)
    (hin : Icc a b ⊆ T.innerTimes k) :
    ∃ L, L < a ∧ b < L + 1 ∧ ∀ i, k = .inr i → L = 0 := by
  rcases k with i | i
  · exact ⟨(a + b + 1) / 2 - 1, by linarith, by linarith, fun j hj => by simp at hj⟩
  · refine ⟨0, (hin ⟨le_rfl, hle⟩).1, ?_, fun _ _ => rfl⟩
    simpa using (hin ⟨hle, le_rfl⟩).2

/-- Cuts on two components around one interval on each. -/
lemma exists_cuts_of_ne {k k' : T.Comp} (hne : k ≠ k') {a b a' b' : ℝ}
    (h : T.IsStrandInterval k a b) (h' : T.IsStrandInterval k' a' b') :
    ∃ c : T.Comp → Fin 6 → ℝ, T.IsCutting c ∧ IsPieceAt c k 1 a b ∧ IsPieceAt c k' 1 a' b' := by
  classical
  obtain ⟨L, hLa, hbL, hL0⟩ := exists_period h.short h.lt.le h.inner
  obtain ⟨L', hLa', hbL', hL0'⟩ := exists_period h'.short h'.lt.le h'.inner
  let c : T.Comp → Fin 6 → ℝ := fun l =>
    if l = k then sixCuts L a b ((2 * b + (L + 1)) / 3) ((b + 2 * (L + 1)) / 3)
    else if l = k' then sixCuts L' a' b' ((2 * b' + (L' + 1)) / 3) ((b' + 2 * (L' + 1)) / 3)
    else fun i => (i : ℝ) / 5
  refine ⟨c, ⟨fun l => ?_, fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
  · simp only [c]; split_ifs
    · exact strictMono_sixCuts hLa h.lt (by linarith) (by linarith) (by linarith)
    · exact strictMono_sixCuts hLa' h'.lt (by linarith) (by linarith) (by linarith)
    · exact fun i j hij => div_lt_div_of_pos_right (by exact_mod_cast hij) (by norm_num)
  · simp only [c]; split_ifs <;> norm_num [sixCuts, show (Fin.last (4 + 1)) = (5 : Fin 6) from rfl]
        <;> rfl
  · simp only [c]; split_ifs with e e'
    · simp [sixCuts, hL0 i e.symm]
    · simp [sixCuts, hL0' i e'.symm]
    · norm_num
  · exact ⟨fun τ => by simp [c, sixCuts], fun τ => by simp [c, sixCuts], by simp [c, sixCuts]⟩
  · exact ⟨fun τ => by simp [c, sixCuts, hne.symm], fun τ => by simp [c, sixCuts, hne.symm],
      by simp [c, sixCuts, hne.symm]⟩

/-- Cuts on one component around two intervals in order. -/
lemma exists_cuts_of_lt {k : T.Comp} {a b a' b' : ℝ} (hab : a < b) (hba : b < a')
    (hab' : a' < b') (hlt : b' < a + 1) (hin : Icc a b' ⊆ T.innerTimes k) :
    ∃ c : T.Comp → Fin 6 → ℝ, T.IsCutting c ∧ IsPieceAt c k 1 a b ∧ IsPieceAt c k 3 a' b' := by
  classical
  obtain ⟨L, hLa, hbL, hL0⟩ := exists_period hlt (by linarith) hin
  let c : T.Comp → Fin 6 → ℝ := fun l =>
    if l = k then sixCuts L a b a' b' else fun i => (i : ℝ) / 5
  refine ⟨c, ⟨fun l => ?_, fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
  · simp only [c]; split_ifs
    · exact strictMono_sixCuts hLa hab hba hab' hbL
    · exact fun i j hij => div_lt_div_of_pos_right (by exact_mod_cast hij) (by norm_num)
  · simp only [c]; split_ifs
    · norm_num [sixCuts, show (Fin.last (4 + 1)) = (5 : Fin 6) from rfl]; rfl
    · norm_num [show (Fin.last (4 + 1)) = (5 : Fin 6) from rfl]
  · simp only [c]; split_ifs with e
    · simp [sixCuts, hL0 i e.symm]
    · norm_num
  · exact ⟨fun τ => by simp [c, sixCuts], fun τ => by simp [c, sixCuts], by simp [c, sixCuts]⟩
  · exact ⟨fun τ => by simp [c, sixCuts], fun τ => by simp [c, sixCuts], by simp [c, sixCuts]⟩

/-- Two disjoint intervals of components are two pieces of one cutting. -/
theorem exists_cuts {k k' : T.Comp} {a b a' b' : ℝ} (h : T.IsStrandInterval k a b)
    (h' : T.IsStrandInterval k' a' b')
    (hdisj : ∀ s ∈ Icc a b, ∀ t ∈ Icc a' b', (T.compPath k s).proj ≠ (T.compPath k' t).proj) :
    ∃ (c : T.Comp → Fin 6 → ℝ) (j j' : Fin 5), T.IsCutting c ∧ (k, j) ≠ (k', j') ∧
      IsPieceAt c k j a b ∧ IsPieceAt c k' j' a' b' := by
  by_cases hkk : k = k'
  · subst hkk
    rcases k with i | i
    · set z := ⌊a' - a⌋ with hz
      have hper : ∀ t, T.compPath (.inl i) (t - z) = T.compPath (.inl i) t := fun t => by
        simpa [compPath] using
          ((T.isTangleBand.loops.periodic i).sub_int_mul_eq (x := t) z)
      have h1 : a ≤ a' - z := by linarith [Int.floor_le (a' - a)]
      have h2 : a' - z < a + 1 := by linarith [Int.lt_floor_add_one (a' - a)]
      have h3 : b < a' - z := lt_of_not_ge fun hle =>
        hdisj (a' - z) ⟨h1, hle⟩ a' ⟨le_rfl, h'.lt.le⟩ (by rw [hper])
      have h4 : b' - z < a + 1 := lt_of_not_ge fun hle => by
        refine hdisj a ⟨le_rfl, h.lt.le⟩ (a + 1 + z) ⟨by linarith, by linarith⟩ ?_
        rw [← hper (a + 1 + z), add_sub_cancel_right]
        simpa [compPath] using congrArg Bundle.TotalSpace.proj
          (T.isTangleBand.loops.periodic i a).symm
      obtain ⟨c, hc, hp, hp'⟩ := exists_cuts_of_lt (k := (.inl i : T.Comp)) h.lt h3
        (by linarith [h'.lt] : a' - z < b' - z) h4 fun _ _ => trivial
      refine ⟨c, 1, 3, hc, by simp, hp, ⟨fun τ => ?_, fun τ => ?_, by rw [hp'.length]; ring⟩⟩
      · rw [hp'.start, sub_add_eq_add_sub, hper]
      · rw [hp'.finish, sub_add_eq_add_sub, hper]
    · have ha := h.inner ⟨le_rfl, h.lt.le⟩
      have hb := h.inner ⟨h.lt.le, le_rfl⟩
      have ha' := h'.inner ⟨le_rfl, h'.lt.le⟩
      have hb' := h'.inner ⟨h'.lt.le, le_rfl⟩
      simp only [innerTimes, Sum.elim_inr] at ha hb ha' hb'
      rcases lt_or_ge b a' with hlt | hge
      · obtain ⟨c, hc, hp, hp'⟩ := exists_cuts_of_lt (k := (.inr i : T.Comp)) h.lt hlt h'.lt
          (by linarith [ha.1, hb'.2]) fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb'.2⟩
        exact ⟨c, 1, 3, hc, by simp, hp, hp'⟩
      · have hlt : b' < a := lt_of_not_ge fun hle =>
          hdisj (max a a') ⟨le_max_left _ _, max_le h.lt.le hge⟩ _
            ⟨le_max_right _ _, max_le hle h'.lt.le⟩ rfl
        obtain ⟨c, hc, hp, hp'⟩ := exists_cuts_of_lt (k := (.inr i : T.Comp)) h'.lt hlt h.lt
          (by linarith [ha'.1, hb.2]) fun t ht => ⟨ha'.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
        exact ⟨c, 3, 1, hc, by simp, hp', hp⟩
  · obtain ⟨c, hc, hp, hp'⟩ := exists_cuts_of_ne hkk h h'
    exact ⟨c, 1, 1, hc, fun e => hkk (congrArg Prod.fst e), hp, hp'⟩

end Canon.Skein.Tangle

end
