import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.WindowSlide

/-!
# Moving windows

Along a family of tight windows with one cut of the legs the word of the window slides along the
two edges, also through the times at which the two events are level.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsFamily.wordIsotopic_windowWord`: moving windows.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon} {ι : Type}

namespace Layout

variable [Fintype ι] {f : ι → Fin S.numSegments} {a b : S.EventNode} {p q δ : ℝ}

section Family

variable {L : ℝ → Layout S} (hF : IsFamily L) (hL : ∀ t, (L t).IsAdmissible)
  (hcut : ∀ t, (L t).IsWindowCut a b p q δ) (hf : ∀ t, (L t).IsPassing f p q)
include hF hL hcut hf

/-- The word of a moving window slides along its two edges. -/
theorem IsFamily.wordIsotopic_windowWord :
    WordIsotopic ((L 0).endsAt p) ((L 1).endsAt q)
      ((L 0).windowWord f a b ((L 0).eventAt a) ((L 0).eventAt b) p q δ ++ edgeWord L fun _ => q)
      (edgeWord L (fun _ => p) ++
        (L 1).windowWord f a b ((L 1).eventAt a) ((L 1).eventAt b) p q δ) := by
  have ha : ∀ t, (L t).IsSloped a := fun t => (hcut t).isSloped (hL t) (.inl rfl)
  have hb : ∀ t, (L t).IsSloped b := fun t => (hcut t).isSloped (hL t) (.inr rfl)
  rw [hF.eventAt_eq ha 1, hF.eventAt_eq hb 1]
  set Ea := (L 0).eventAt a with hEa
  set Eb := (L 0).eventAt b with hEb
  have Ea' : ∀ t, (L t).eventAt a = Ea := hF.eventAt_eq ha
  have Eb' : ∀ t, (L t).eventAt b = Eb := hF.eventAt_eq hb
  have hk : ∀ i t, (L t).dir (f i) 1 ≠ 0 := fun i t =>
    ((hcut t).through_reaches (((hf t).through_iff _).2 ⟨i, rfl⟩)
      (left_mem_Icc.2 (hcut t).lt.le)).2
  have ha₀ : ∀ j t, (L t).dir (Ea.below j) 1 ≠ 0 := fun j t =>
    ((L 0).exists_end_below a j).elim fun i hi => ha t _ i hi
  have ha₁ : ∀ j t, (L t).dir (Ea.above j) 1 ≠ 0 := fun j t =>
    ((L 0).exists_end_above a j).elim fun i hi => ha t _ i hi
  have hb₀ : ∀ j t, (L t).dir (Eb.below j) 1 ≠ 0 := fun j t =>
    ((L 0).exists_end_below b j).elim fun i hi => hb t _ i hi
  have hb₁ : ∀ j t, (L t).dir (Eb.above j) 1 ≠ 0 := fun j t =>
    ((L 0).exists_end_above b j).elim fun i hi => hb t _ i hi
  have he : ∀ t, (L t).namedEnd f = (L 0).namedEnd f := fun t => funext fun i =>
    hF.segmentEnd_eq (hk i) t
  set e := (L 0).namedEnd f with hen
  set x := fun t => (L t).height a with hx
  set y := fun t => (L t).height b with hy
  have cx : Continuous x := hF.continuous_height a
  have cy : Continuous y := hF.continuous_height b
  let B : ℝ × ℝ → Level ((ι ⊕ Fin Eb.event.src.length) ⊕ Fin Ea.event.src.length) := fun z =>
    (L z.1).windowBelow f a b Ea Eb δ (p + z.2 * (x z.1 - p))
  let M : ℝ × ℝ → Level ((ι ⊕ Fin Eb.event.src.length) ⊕ Fin Ea.event.tgt.length) := fun z =>
    (L z.1).windowMid f a b Ea Eb δ (x z.1 + z.2 * (y z.1 - x z.1))
  let A : ℝ × ℝ → Level ((ι ⊕ Fin Ea.event.tgt.length) ⊕ Fin Eb.event.tgt.length) := fun z =>
    (L z.1).windowAbove f a b Ea Eb δ (y z.1 + z.2 * (q - y z.1))
  let C : ℝ → Cluster Ea.event (ι ⊕ Fin Eb.event.src.length) := fun t =>
    (L t).windowFst f a b Ea Eb δ
  let C' : ℝ → Cluster Eb.event (ι ⊕ Fin Ea.event.tgt.length) := fun t =>
    (L t).windowSnd f a b Ea Eb δ
  have hx₁ : Continuous fun z : ℝ × ℝ => x z.1 := cx.comp continuous_fst
  have hy₁ : Continuous fun z : ℝ × ℝ => y z.1 := cy.comp continuous_fst
  have hτ : Continuous fun z : ℝ × ℝ => z.1 := continuous_fst
  have sB : Continuous fun z : ℝ × ℝ => p + z.2 * (x z.1 - p) := by fun_prop
  have sM : Continuous fun z : ℝ × ℝ => x z.1 + z.2 * (y z.1 - x z.1) := by fun_prop
  have sA : Continuous fun z : ℝ × ℝ => y z.1 + z.2 * (q - y z.1) := by fun_prop
  have cB : Continuous B := by
    refine continuous_pi fun i => ?_
    rcases i with (i | j) | j
    exacts [hF.continuous_levelPoint (hk i) hτ sB sB,
      hF.continuous_levelPoint (hb₀ j) hτ (sB.min (hy₁.sub continuous_const)) sB,
      hF.continuous_levelPoint (ha₀ j) hτ (sB.min (hx₁.sub continuous_const)) sB]
  have cM : Continuous M := by
    refine continuous_pi fun i => ?_
    rcases i with (i | j) | j
    exacts [hF.continuous_levelPoint (hk i) hτ sM sM,
      hF.continuous_levelPoint (hb₀ j) hτ (sM.min (hy₁.sub continuous_const)) sM,
      hF.continuous_levelPoint (ha₁ j) hτ (sM.max (hx₁.add continuous_const)) sM]
  have cA : Continuous A := by
    refine continuous_pi fun i => ?_
    rcases i with (i | j) | j
    exacts [hF.continuous_levelPoint (hk i) hτ sA sA,
      hF.continuous_levelPoint (ha₁ j) hτ (sA.max (hx₁.add continuous_const)) sA,
      hF.continuous_levelPoint (hb₁ j) hτ (sA.max (hy₁.add continuous_const)) sA]
  have centre : ∀ c, Continuous fun t => planeCoords ((L t).pos (Shape.eventNode c)) := fun c =>
    continuous_planeCoords.comp (hF.continuous_pos _)
  have cC : Continuous C := by
    refine (continuous_pi fun i => ?_).prodMk ((centre a).prodMk
      ((continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)))
    · rcases i with i | j
      exacts [hF.continuous_levelPoint (hk i) continuous_id cx cx,
        hF.continuous_levelPoint (hb₀ j) continuous_id (cx.min (cy.sub continuous_const)) cx]
    · have := hF.continuous_levelPoint (ha₀ j) continuous_id (cx.sub (continuous_const (y := δ))) cx
      exact (this.fst.sub (centre a)).prodMk this.snd
    · have := hF.continuous_levelPoint (ha₁ j) continuous_id (cx.add (continuous_const (y := δ))) cx
      exact (this.fst.sub (centre a)).prodMk this.snd
  have cC' : Continuous C' := by
    refine (continuous_pi fun i => ?_).prodMk ((centre b).prodMk
      ((continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)))
    · rcases i with i | j
      exacts [hF.continuous_levelPoint (hk i) continuous_id cy cy,
        hF.continuous_levelPoint (ha₁ j) continuous_id (cy.max (cx.add continuous_const)) cy]
    · have := hF.continuous_levelPoint (hb₀ j) continuous_id (cy.sub (continuous_const (y := δ))) cy
      exact (this.fst.sub (centre b)).prodMk this.snd
    · have := hF.continuous_levelPoint (hb₁ j) continuous_id (cy.add (continuous_const (y := δ))) cy
      exact (this.fst.sub (centre b)).prodMk this.snd
  have lB : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (B z) := fun z hz => by
    have := (hcut z.1).isLevel_windowBelow (hL z.1) (hf z.1)
      (mem_Icc_of_mem_unit (hcut z.1).bounds.1.le hz.2)
    rwa [Ea', Eb'] at this
  have lM : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (M z) := fun z hz => by
    have := (hcut z.1).isLevel_windowMid (hL z.1) (hf z.1)
      (mem_Icc_of_mem_unit (hcut z.1).bounds.2.1 hz.2)
    rwa [Ea', Eb'] at this
  have lA : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (A z) := fun z hz => by
    have := (hcut z.1).isLevel_windowAbove (hL z.1) (hf z.1)
      (mem_Icc_of_mem_unit (hcut z.1).bounds.2.2.1.le hz.2)
    rwa [Ea', Eb'] at this
  have vC : ∀ t ∈ Icc (0 : ℝ) 1, (C t).IsValid := fun t _ => by
    have := (hcut t).isValid_windowFst (hL t) (hf t)
    rwa [Ea', Eb'] at this
  have vC' : ∀ t ∈ Icc (0 : ℝ) 1, (C' t).IsValid := fun t _ => by
    have := (hcut t).isValid_windowSnd (hL t) (hf t)
    rwa [Ea', Eb'] at this
  have hδ := (hcut 0).pos.le
  let M' : ℝ × ℝ → Level ((ι ⊕ Fin Ea.event.tgt.length) ⊕ Fin Eb.event.src.length) := fun z =>
    fun i => M (z.1, 1) (swapGroups ι _ _ i)
  have cM' : Continuous M' := continuous_pi fun i =>
    (continuous_apply _).comp (cM.comp (continuous_fst.prodMk continuous_const))
  have lM' : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (M' z) := fun z hz =>
    have hl := lM (z.1, 1) ⟨hz.1, right_mem_Icc.2 zero_le_one⟩
    ⟨fun i j e' => (swapGroups ι _ _).injective (hl.1 e'), fun i => hl.2 _⟩
  have sq₁ := wordIsotopic_event_square (Coupon := Coupon) (g := Ea.event)
    (e := Cluster.belowEnd e Eb.event) cB.continuousOn lB cM.continuousOn lM cC.continuousOn vC
    (fun t _ => by simp [B, C, x, windowFst_belowLevel hδ])
    (fun t _ => by simp [M, C, x, windowFst_aboveLevel hδ])
  have sq₂ := wordIsotopic_event_square (Coupon := Coupon) (g := Eb.event)
    (e := Cluster.aboveEnd e Ea.event) cM'.continuousOn lM' cA.continuousOn lA cC'.continuousOn vC'
    (fun t _ => by simp [M', M, C', y, x, windowSnd_belowLevel hδ])
    (fun t _ => by simp [A, C', y, windowSnd_aboveLevel hδ])
  have o : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the level that does not move inside
  have rel := wordIsotopic_levelWord_relabel (Coupon := Coupon)
    (Cluster.aboveEnd (Cluster.belowEnd e Eb.event) Ea.event)
    (swapGroups ι (Fin Ea.event.tgt.length) (Fin Eb.event.src.length)) zero_le_one
    (γ := fun t => M (t, 1)) (cM.comp (continuous_id.prodMk continuous_const)).continuousOn
    fun t ht => lM _ ⟨ht, i₁⟩
  have swapEnd : (fun i => Cluster.aboveEnd (Cluster.belowEnd e Eb.event) Ea.event
      (swapGroups ι _ _ i)) = Cluster.belowEnd (Cluster.aboveEnd e Ea.event) Eb.event :=
    sumElim_swapGroups _ _ _
  rw [swapEnd] at rel
  have still : ∀ t ∈ Icc (0 : ℝ) 1, WordIsotopic (Coupon := Coupon)
      (levelEnds (Cluster.aboveEnd (Cluster.belowEnd e Eb.event) Ea.event) (M (t, 1)))
      (levelEnds (Cluster.aboveEnd (Cluster.belowEnd e Eb.event) Ea.event) (M (t, 1)))
      (levelWord (Cluster.belowEnd (Cluster.aboveEnd e Ea.event) Eb.event)
        (fun u => M' (t, u)) 0 1) [] := fun t ht => by
    have hl := lM' (t, 0) ⟨ht, o⟩
    have := wordIsotopic_nil_of_const (γ := fun u => M' (t, u))
      (isLevelWord_levelWord (Coupon := Coupon)
        (e := Cluster.belowEnd (Cluster.aboveEnd e Ea.event) Eb.event) zero_le_one
        (cM'.comp (Continuous.prodMk_right t)).continuousOn fun u hu => lM' _ ⟨ht, hu⟩)
      hl fun _ _ => rfl
    have e' : levelEnds (Cluster.belowEnd (Cluster.aboveEnd e Ea.event) Eb.event) (M' (t, 0)) =
        levelEnds (Cluster.aboveEnd (Cluster.belowEnd e Eb.event) Ea.event) (M (t, 1)) := by
      rw [← swapEnd]
      exact levelEnds_comp _ _ (lM _ ⟨ht, i₁⟩)
    exact this.cast e' e'
  -- the edges
  have hset : ∀ {s}, (s = p ∨ s = q) → ∀ k t,
      ((L 0).pos ((L 0).lowNode k) 1 ≤ s ∧ s < (L 0).pos ((L 0).highNode k) 1) ↔
        ((L t).pos ((L t).lowNode k) 1 ≤ s ∧
          s < (L t).pos ((L t).highNode k) 1) := fun {s} hs k t =>
    hF.across_iff_of_free
      (by rcases hs with rfl | rfl <;> linarith [(hcut 0).neg_one_le, (hcut 0).lt])
      (by rcases hs with rfl | rfl <;> linarith [(hcut 0).lt_one, (hcut 0).lt])
      (fun t c hc => (hcut t).height_ne hs c (le_antisymm hc.2 hc.1)) (left_mem_Icc.2 le_rfl) k t
  obtain ⟨ρ, hρ⟩ := (hcut 0).exists_acrossEquiv_below (hL 0) (hf 0)
  obtain ⟨η, hη⟩ := (hcut 0).exists_acrossEquiv_above (hL 0) (hf 0)
  obtain ⟨bp, ep⟩ := hF.wordIsotopic_edge hL (p := fun _ => p) continuous_const ρ
    (e := Cluster.belowEnd (Cluster.belowEnd e Eb.event) Ea.event)
    (funext fun i => by
      rw [acrossEnd, hρ]
      rcases i with (i | j) | j
      exacts [rfl, (hL 0).segmentEnd_below b j, (hL 0).segmentEnd_below a j])
    (γ := fun t => B (t, 0)) (fun t _ i => by
      rw [hρ]
      have h₁ := (hcut t).le_below
      have h₂ := (hcut t).height_le
      rcases i with (i | j) | j <;> simp [B, windowBelow, x,
        min_eq_left (by linarith : p ≤ (L t).height a - δ),
        min_eq_left (by linarith : p ≤ (L t).height b - δ)] <;> rfl)
    (hset (.inl rfl)) fun t => (hcut t).height_ne (.inl rfl)
  obtain ⟨bq, eq⟩ := hF.wordIsotopic_edge hL (p := fun _ => q) continuous_const η
    (e := Cluster.aboveEnd (Cluster.aboveEnd e Ea.event) Eb.event)
    (funext fun i => by
      rw [acrossEnd, hη]
      rcases i with (i | j) | j
      exacts [rfl, (hL 0).segmentEnd_above a j, (hL 0).segmentEnd_above b j])
    (γ := fun t => A (t, 1)) (fun t _ i => by
      rw [hη]
      have h₁ := (hcut t).le_above
      have h₂ := (hcut t).height_le
      rcases i with (i | j) | j <;> simp [A, windowAbove, y,
        max_eq_left (by linarith : (L t).height a + δ ≤ q),
        max_eq_left (by linarith : (L t).height b + δ ≤ q)] <;> rfl)
    (hset (.inr rfl)) fun t => (hcut t).height_ne (.inr rfl)
  -- put together
  have hb₂ : ∀ t ∈ Icc (0 : ℝ) 1, levelEnds (Cluster.belowEnd
      (Cluster.aboveEnd e Ea.event) Eb.event)
      (M' (t, 0)) =
        levelEnds (Cluster.aboveEnd (Cluster.belowEnd e Eb.event) Ea.event) (M (t, 1)) :=
    fun t ht => by
    rw [← swapEnd]
    exact levelEnds_comp _ _ (lM _ ⟨ht, i₁⟩)
  have pB₁ := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.belowEnd (Cluster.belowEnd e Eb.event) Ea.event) (γ := fun t => B (t, 0))
    zero_le_one (cB.comp (continuous_id.prodMk continuous_const)).continuousOn
    fun t ht => lB _ ⟨ht, o⟩
  have pA₀ := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (Cluster.aboveEnd e Ea.event) Eb.event) (γ := fun u => A (0, u))
    zero_le_one (cA.comp (Continuous.prodMk_right 0)).continuousOn fun u hu => lA _ ⟨o, hu⟩
  have pA₁ := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (Cluster.aboveEnd e Ea.event) Eb.event) (γ := fun u => A (1, u))
    zero_le_one (cA.comp (Continuous.prodMk_right 1)).continuousOn fun u hu => lA _ ⟨i₁, hu⟩
  have pA := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (Cluster.aboveEnd e Ea.event) Eb.event) (γ := fun t => A (t, 1))
    zero_le_one (cA.comp (continuous_id.prodMk continuous_const)).continuousOn
    fun t ht => lA _ ⟨ht, i₁⟩
  have q₀ := ((vC' 0 o).isPath_word (e := Cluster.aboveEnd e Ea.event))
  have q₁ := ((vC' 1 i₁).isPath_word (e := Cluster.aboveEnd e Ea.event))
  simp only [C', windowSnd_belowLevel hδ, windowSnd_aboveLevel hδ] at q₀ q₁
  rw [← swapEnd] at q₀ q₁
  have hMy : ∀ t, M (t, 1) = (L t).windowMid f a b Ea Eb δ ((L t).height b) := fun t => by
    simp [M, x, y]
  have hAy : ∀ t, A (t, 0) = (L t).windowAbove f a b Ea Eb δ ((L t).height b) := fun t => by
    simp [A, y]
  rw [levelEnds_comp _ _ (hMy 0 ▸ lM _ ⟨o, i₁⟩), ← hMy, ← hAy] at q₀
  rw [levelEnds_comp _ _ (hMy 1 ▸ lM _ ⟨i₁, i₁⟩), ← hMy, ← hAy] at q₁
  have k₀ := ((still 0 o).appendRight (q₀.append pA₀)).appendRight pA
  have k₁ := ((still 1 i₁).appendRight (q₁.append pA₁))
  rw [hb₂ 0 o] at sq₂
  have p₁ := sq₁.isPath_left
  have s₂ := (k₀.symm.trans (by simpa only [List.append_assoc] using sq₂)).trans
    (by simpa only [List.append_assoc] using (rel.append k₁))
  have pre := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.belowEnd (Cluster.belowEnd e Eb.event) Ea.event) (γ := fun u => B (0, u))
    zero_le_one (cB.comp (Continuous.prodMk_right 0)).continuousOn fun u hu => lB _ ⟨o, hu⟩
  have pm := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (Cluster.belowEnd e Eb.event) Ea.event) (γ := fun u => M (0, u))
    zero_le_one (cM.comp (Continuous.prodMk_right 0)).continuousOn fun u hu => lM _ ⟨o, hu⟩
  have pc := (vC 0 o).isPath_word (e := Cluster.belowEnd e Eb.event)
  simp only [C, windowFst_belowLevel hδ, windowFst_aboveLevel hδ] at pc
  have hB₁ : ∀ t, B (t, 1) = (L t).windowBelow f a b Ea Eb δ ((L t).height a) := fun t => by
    simp [B, x]
  have hM₀ : ∀ t, M (t, 0) = (L t).windowMid f a b Ea Eb δ ((L t).height a) := fun t => by
    simp [M, x]
  rw [← hB₁, ← hM₀] at pc
  have all₁ := s₂.appendLeft ((pre.append pc).append pm)
  have all₂ := sq₁.appendRight (q₁.append pA₁)
  simp only [List.nil_append, List.append_assoc] at all₁ all₂
  have all := (all₁.trans all₂).cast (bp 0 o) (bq 1 i₁)
  rw [bp 0 o, bp 1 i₁] at ep
  rw [bq 0 o, bq 1 i₁] at eq
  have pre₁ := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.belowEnd (Cluster.belowEnd e Eb.event) Ea.event) (γ := fun u => B (1, u))
    zero_le_one (cB.comp (Continuous.prodMk_right 1)).continuousOn fun u hu => lB _ ⟨i₁, hu⟩
  have pm₁ := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (Cluster.belowEnd e Eb.event) Ea.event) (γ := fun u => M (1, u))
    zero_le_one (cM.comp (Continuous.prodMk_right 1)).continuousOn fun u hu => lM _ ⟨i₁, hu⟩
  have pc₁ := (vC 1 i₁).isPath_word (e := Cluster.belowEnd e Eb.event)
  simp only [C, windowFst_belowLevel hδ, windowFst_aboveLevel hδ] at pc₁
  rw [← hB₁, ← hM₀] at pc₁
  have w₀ := ((pre.append pc).append pm).append (q₀.append pA₀)
  have w₁ := ((pre₁.append pc₁).append pm₁).append (q₁.append pA₁)
  rw [bp 0 o, bq 0 o] at w₀
  rw [bp 1 i₁, bq 1 i₁] at w₁
  have key := ((eq.symm.appendLeft w₀).trans (by simpa only [List.append_assoc] using all)).trans
    (ep.appendRight w₁)
  simpa [windowWord, B, M, A, C, C', x, y, he 1, List.append_assoc] using key

end Family

end Layout

end Canon.Skein.RibbonLevel

end
