import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.WindowWord

/-!
# Windows of two slabs and windows with level events

The word of a tight window is that of its two slabs when the events differ in height; when they
are level the two orders give one word.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsWindowCut.wordIsotopic_pairWord`: the word of two slabs.
* `Canon.Skein.RibbonLevel.Layout.IsWindowCut.wordIsotopic_windowWord_swap`: level events in
  either order.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon} {ι : Type}

namespace Layout

variable [Fintype ι] {L : Layout S} {f : ι → Fin S.numSegments} {a b : S.EventNode} {p q δ : ℝ}

omit [Fintype ι] in
theorem continuous_windowBelow (E E' : S.NodeEvent) :
    Continuous (L.windowBelow f a b E E' δ) := by
  refine continuous_pi fun i => ?_
  rcases i with (i | j) | j <;> simp only [windowBelow, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

omit [Fintype ι] in
theorem continuous_windowMid (E E' : S.NodeEvent) :
    Continuous (L.windowMid f a b E E' δ) := by
  refine continuous_pi fun i => ?_
  rcases i with (i | j) | j <;> simp only [windowMid, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

omit [Fintype ι] in
theorem continuous_windowAbove (E E' : S.NodeEvent) :
    Continuous (L.windowAbove f a b E E' δ) := by
  refine continuous_pi fun i => ?_
  rcases i with (i | j) | j <;> simp only [windowAbove, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

namespace IsWindowCut

variable (h : L.IsWindowCut a b p q δ) (hL : L.IsAdmissible) (hf : L.IsPassing f p q)
include h

omit [Fintype ι] in
theorem height_ne {s : ℝ} (hs : s = p ∨ s = q) (c : S.EventNode) : L.height c ≠ s := by
  intro e
  rcases h.eq_or c (by rcases hs with rfl | rfl <;> simp [e, h.lt.le]) with rfl | rfl <;>
    rcases hs with rfl | rfl <;> linarith [h.mem_fst.1, h.mem_fst.2, h.mem_snd.1, h.mem_snd.2]

include hL hf

/-- The ends at the bottom of a window. -/
theorem levelEnds_windowBelow :
    levelEnds (Cluster.belowEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event)
        (L.eventAt a).event) (L.windowBelow f a b (L.eventAt a) (L.eventAt b) δ p) =
      L.endsAt p := by
  obtain ⟨ρ, hρ⟩ := h.exists_acrossEquiv_below hL hf
  obtain ⟨-, h₂, -, h₄, -⟩ := h.bounds
  have hp : p ≤ L.height b - δ := by linarith
  have hp' : p ≤ L.height a - δ := by linarith [h.le_below]
  rw [endsAt, ← levelEnds_comp _ ρ (hL.isLevel_acrossLevel (h.height_ne (.inl rfl)))]
  congr 1
  · funext i
    rw [acrossEnd, hρ]
    rcases i with (i | j) | j
    exacts [rfl, (hL.segmentEnd_below b j).symm, (hL.segmentEnd_below a j).symm]
  · funext i
    rw [acrossLevel, hρ]
    rcases i with (i | j) | j <;> simp [windowBelow, min_eq_left hp, min_eq_left hp']

/-- The ends at the top of a window. -/
theorem levelEnds_windowAbove :
    levelEnds (Cluster.aboveEnd (Cluster.aboveEnd (L.namedEnd f) (L.eventAt a).event)
        (L.eventAt b).event) (L.windowAbove f a b (L.eventAt a) (L.eventAt b) δ q) =
      L.endsAt q := by
  obtain ⟨ρ, hρ⟩ := h.exists_acrossEquiv_above hL hf
  obtain ⟨-, h₂, -, -, h₅⟩ := h.bounds
  have hq : L.height a + δ ≤ q := by linarith
  have hq' : L.height b + δ ≤ q := by linarith [h.le_above]
  rw [endsAt, ← levelEnds_comp _ ρ (hL.isLevel_acrossLevel (h.height_ne (.inr rfl)))]
  congr 1
  · funext i
    rw [acrossEnd, hρ]
    rcases i with (i | j) | j
    exacts [rfl, (hL.segmentEnd_above a j).symm, (hL.segmentEnd_above b j).symm]
  · funext i
    rw [acrossLevel, hρ]
    rcases i with (i | j) | j <;> simp [windowAbove, max_eq_left hq, max_eq_left hq']

/-- A window with level events is a pair of clusters between two paths. -/
theorem wordIsotopic_windowWord_level (he : L.height a = L.height b) :
    WordIsotopic (L.endsAt p) (L.endsAt q)
      (L.windowWord f a b (L.eventAt a) (L.eventAt b) p q δ)
      (levelWord (Cluster.belowEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event)
          (L.eventAt a).event)
          (fun u => L.windowBelow f a b (L.eventAt a) (L.eventAt b) δ (p + u * (L.height a - p)))
          0 1 ++
        Cluster.pairWord (L.namedEnd f) (L.eventCluster f a (L.eventAt a) δ)
          (L.eventCluster f b (L.eventAt b) δ) ++
        levelWord (Cluster.aboveEnd (Cluster.aboveEnd (L.namedEnd f) (L.eventAt a).event)
          (L.eventAt b).event)
          (fun u => L.windowAbove f a b (L.eventAt a) (L.eventAt b) δ
            (L.height b + u * (q - L.height b))) 0 1) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.bounds
  have lB := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.belowEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event)
        (L.eventAt a).event)
    (γ := fun u => L.windowBelow f a b (L.eventAt a) (L.eventAt b) δ (p + u *
        (L.height a - p))) zero_le_one
    ((continuous_windowBelow _ _).comp (by fun_prop)).continuousOn
    fun u hu => h.isLevel_windowBelow hL hf (mem_Icc_of_mem_unit h₁.le hu)
  have lA := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (Cluster.aboveEnd (L.namedEnd f) (L.eventAt a).event)
        (L.eventAt b).event)
    (γ := fun u => L.windowAbove f a b (L.eventAt a) (L.eventAt b) δ (L.height b + u *
        (q - L.height b))) zero_le_one
    ((continuous_windowAbove _ _).comp (by fun_prop)).continuousOn
    fun u hu => h.isLevel_windowAbove hL hf (mem_Icc_of_mem_unit h₃.le hu)
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at lB lA
  rw [h.levelEnds_windowBelow hL hf] at lB
  rw [h.levelEnds_windowAbove hL hf] at lA
  have hl := h.isLevel_windowMid hL hf (left_mem_Icc.2 h₂)
  have m : WordIsotopic (Coupon := Coupon)
      (levelEnds (Cluster.aboveEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event)
          (L.eventAt a).event)
        (L.windowMid f a b (L.eventAt a) (L.eventAt b) δ (L.height a)))
      (levelEnds (Cluster.aboveEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event)
          (L.eventAt a).event)
        (L.windowMid f a b (L.eventAt a) (L.eventAt b) δ (L.height a)))
      (levelWord (Cluster.aboveEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event)
          (L.eventAt a).event)
        (fun u => L.windowMid f a b (L.eventAt a) (L.eventAt b) δ (L.height a + u *
            (L.height b - L.height a))) 0 1)
      [] := by
    rw [show (fun u => L.windowMid f a b (L.eventAt a) (L.eventAt b) δ
        (L.height a + u * (L.height b - L.height a))) =
      fun _ => L.windowMid f a b (L.eventAt a) (L.eventAt b) δ (L.height a) from
      funext fun u => by simp [← he]]
    exact wordIsotopic_nil_of_const (γ := fun _ => L.windowMid f a b (L.eventAt a) (L.eventAt b) δ
      (L.height a)) (isLevelWord_levelWord (Coupon := Coupon) zero_le_one
      (γ := fun _ => L.windowMid f a b (L.eventAt a) (L.eventAt b) δ (L.height a))
      continuousOn_const fun _ _ => hl) hl fun _ _ => rfl
  have pA := (h.isValid_windowFst hL hf).isPath_word (e := Cluster.belowEnd (L.namedEnd f)
      (L.eventAt b).event)
  have pB := (h.isValid_windowSnd hL hf).isPath_word (e := Cluster.aboveEnd (L.namedEnd f)
      (L.eventAt a).event)
  rw [windowFst_belowLevel h.pos.le, windowFst_aboveLevel h.pos.le] at pA
  rw [windowSnd_aboveLevel h.pos.le, windowSnd_belowLevel h.pos.le,
    ← namedEnd_swap (L.eventAt a) (L.eventAt b), levelEnds_comp _ _ (h.isLevel_windowMid hL hf
        (right_mem_Icc.2 h₂))]
    at pB
  simp only [← he] at pB lA
  have k := (m.appendLeft (lB.append pA)).appendRight (pB.append lA)
  rw [windowFst_eq h.pos.le he, windowSnd_eq h.pos.le he] at k
  simpa [windowWord, Cluster.pairWord, List.append_assoc, ← he, windowFst_eq h.pos.le he,
      windowSnd_eq h.pos.le he] using k

omit [Fintype ι] in
/-- The clusters of two level events are apart. -/
theorem isApart_eventCluster (he : L.height a = L.height b) :
    Cluster.IsApart (L.eventCluster f a (L.eventAt a) δ) (L.eventCluster f b (L.eventAt b) δ) := by
  have va := h.isValid_windowFst hL hf
  have vb := (h.symm he).isValid_windowFst hL hf
  have small : ∀ {c : S.EventNode}, (c = a ∨ c = b) → ∀ {k i}, S.node k i = Shape.eventNode c →
      ∀ y : ℝ, |y| = δ → 8 * ‖y • slope (L.dir k)‖ <
        ‖planeCoords (L.pos (Shape.eventNode a)) - planeCoords (L.pos (Shape.eventNode b))‖ := by
    intro c hc k i hk y hy
    have := h.far_centres k i c hc hk
    rw [norm_smul, Real.norm_eq_abs, hy]
    have hδ : δ ≤ q - p := by linarith [h.le_below, h.mem_fst.2]
    nlinarith [mul_le_mul_of_nonneg_right hδ (norm_nonneg (slope (L.dir k))), h.lt,
      norm_nonneg (slope (L.dir k))]
  have hsa := h.isSloped hL (.inl rfl)
  have hsb := h.isSloped hL (.inr rfl)
  refine ⟨⟨va.isLevel_others.inl, fun i => va.ne_centre (.inl i), fun i => va.near_below (.inl i),
      fun i => va.near_above (.inl i), va.shaped⟩,
    ⟨vb.isLevel_others.inl, fun i => vb.ne_centre (.inl i), fun i => vb.near_below (.inl i),
      fun i => vb.near_above (.inl i), vb.shaped⟩,
    by simp [eventCluster, Cluster.among, Cluster.others, he], h.centre_ne,
    fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · obtain ⟨i, hi⟩ := L.exists_end_below a j
    have e := hsa.clusterAt_below_fst δ j
    change 8 * ‖((L.clusterAt a (L.eventAt a) δ).below j).1‖ < _
    rw [e]
    exact small (.inl rfl) hi _ (by rw [abs_neg, abs_of_pos h.pos])
  · obtain ⟨i, hi⟩ := L.exists_end_above a j
    change 8 * ‖((L.clusterAt a (L.eventAt a) δ).above j).1‖ < _
    rw [hsa.clusterAt_above_fst δ j]
    exact small (.inl rfl) hi _ (abs_of_pos h.pos)
  · obtain ⟨i, hi⟩ := L.exists_end_below b j
    change 8 * ‖((L.clusterAt b (L.eventAt b) δ).below j).1‖ < _
    rw [hsb.clusterAt_below_fst δ j]
    exact small (.inr rfl) hi _ (by rw [abs_neg, abs_of_pos h.pos])
  · obtain ⟨i, hi⟩ := L.exists_end_above b j
    change 8 * ‖((L.clusterAt b (L.eventAt b) δ).above j).1‖ < _
    rw [hsb.clusterAt_above_fst δ j]
    exact small (.inr rfl) hi _ (abs_of_pos h.pos)

/-- Two events at one height may be taken in either order. -/
theorem wordIsotopic_windowWord_swap (he : L.height a = L.height b) :
    WordIsotopic (L.endsAt p) (L.endsAt q)
      (L.windowWord f a b (L.eventAt a) (L.eventAt b) p q δ)
      (L.windowWord f b a (L.eventAt b) (L.eventAt a) p q δ) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.bounds
  have cB := ((continuous_windowBelow (L := L) (f := f) (a := a) (b := b) (δ := δ)
    (L.eventAt a) (L.eventAt b)).comp
    (by fun_prop : Continuous fun u : ℝ => p + u * (L.height a - p))).continuousOn (s := Icc 0 1)
  have cA := ((continuous_windowAbove (L := L) (f := f) (a := a) (b := b) (δ := δ)
    (L.eventAt a) (L.eventAt b)).comp
    (by fun_prop : Continuous fun u : ℝ => L.height b + u * (q - L.height b))).continuousOn
      (s := Icc 0 1)
  have sB := wordIsotopic_levelWord_relabel (Coupon := Coupon)
    (Cluster.belowEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event) (L.eventAt a).event)
    (swapGroups ι (Fin (L.eventAt a).event.src.length) (Fin
        (L.eventAt b).event.src.length)) zero_le_one cB
    fun u hu => h.isLevel_windowBelow hL hf (mem_Icc_of_mem_unit h₁.le hu)
  have sA := wordIsotopic_levelWord_relabel (Coupon := Coupon)
    (Cluster.aboveEnd (Cluster.aboveEnd (L.namedEnd f) (L.eventAt a).event) (L.eventAt b).event)
    (swapGroups ι (Fin (L.eventAt b).event.tgt.length) (Fin
        (L.eventAt a).event.tgt.length)) zero_le_one cA
    fun u hu => h.isLevel_windowAbove hL hf (mem_Icc_of_mem_unit h₃.le hu)
  have e₁ : (fun i => Cluster.belowEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event)
      (L.eventAt a).event
      (swapGroups ι _ _ i)) = Cluster.belowEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt a).event)
          (L.eventAt b).event :=
    sumElim_swapGroups _ _ _
  have e₂ : (fun i => Cluster.aboveEnd (Cluster.aboveEnd (L.namedEnd f) (L.eventAt a).event)
      (L.eventAt b).event
      (swapGroups ι _ _ i)) = Cluster.aboveEnd (Cluster.aboveEnd (L.namedEnd f) (L.eventAt b).event)
          (L.eventAt a).event :=
    sumElim_swapGroups _ _ _
  have e₃ : ∀ s, (fun i => L.windowBelow f a b (L.eventAt a) (L.eventAt b) δ s
      (swapGroups ι _ _ i)) =
      L.windowBelow f b a (L.eventAt b) (L.eventAt a) δ s := fun s => sumElim_swapGroups _ _ _
  have e₄ : ∀ s, (fun i => L.windowAbove f a b (L.eventAt a) (L.eventAt b) δ s
      (swapGroups ι _ _ i)) =
      L.windowAbove f b a (L.eventAt b) (L.eventAt a) δ s := fun s => sumElim_swapGroups _ _ _
  simp only [Function.comp_def, e₁, e₂, zero_mul, add_zero, one_mul, add_sub_cancel] at sB sA
  rw [show (fun s i => L.windowBelow f a b (L.eventAt a) (L.eventAt b) δ
      (p + s * (L.height a - p)) (swapGroups ι (Fin (L.eventAt a).event.src.length)
        (Fin (L.eventAt b).event.src.length) i)) =
    fun s => L.windowBelow f b a (L.eventAt b) (L.eventAt a) δ (p + s * (L.height a - p)) from
    funext fun s => e₃ _] at sB
  rw [show (fun s i => L.windowAbove f a b (L.eventAt a) (L.eventAt b) δ
      (L.height b + s * (q - L.height b)) (swapGroups ι (Fin (L.eventAt b).event.tgt.length)
        (Fin (L.eventAt a).event.tgt.length) i)) =
    fun s => L.windowAbove f b a (L.eventAt b) (L.eventAt a) δ (L.height b + s * (q - L.height b))
      from funext fun s => e₄ _] at sA
  have k₁ := h.wordIsotopic_windowWord_level hL hf he
  have k₂ := (h.symm he).wordIsotopic_windowWord_level hL hf he.symm
  have pw := (h.isApart_eventCluster hL hf he).wordIsotopic_pairWord (e := L.namedEnd f)
  rw [← windowFst_eq h.pos.le he, ← windowSnd_eq h.pos.le he, windowFst_belowLevel h.pos.le,
    windowSnd_aboveLevel h.pos.le] at pw
  rw [h.levelEnds_windowBelow hL hf] at sB
  rw [h.levelEnds_windowAbove hL hf] at sA
  simp only [← he] at k₁ k₂ sA pw
  exact k₁.trans (((sB.symm.append pw).append sA.symm).trans k₂.symm)

/-- A window whose events differ in height has the word of its two slabs, for every cut that is
small enough for these and against the gap. -/
theorem wordIsotopic_pairWord (hlt : L.height a < L.height b)
    (hgap : 2 * δ ≤ L.height b - L.height a)
    (hsa : L.IsSlabSize a (L.eventAt a) p ((L.height a + L.height b) / 2) δ)
    (hsb : L.IsSlabSize b (L.eventAt b) ((L.height a + L.height b) / 2) q δ) :
    WordIsotopic (L.endsAt p) (L.endsAt q)
      (L.windowWord f a b (L.eventAt a) (L.eventAt b) p q δ) (L.pairWord a b p q) := by
  set m := (L.height a + L.height b) / 2 with hm
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.bounds
  have hSa : L.IsSlab a p m := h.isSlab_fst hlt
  have hSb : L.IsSlab b m q := h.isSlab_snd hlt
  have hm1 : m < 1 := by linarith [h.lt_one]
  obtain ⟨σ, hσ⟩ := h.exists_crossingEquiv_fst hL hf hlt
  obtain ⟨τ, hτ⟩ := h.exists_crossingEquiv_snd hL hf hlt
  have hsla := h.isSloped hL (.inl rfl)
  have hslb := h.isSloped hL (.inr rfl)
  have ka := (hsa.2 δ ⟨h.pos, le_rfl⟩).wordIsotopic_renamed
    (fun j => (L.exists_end_below a j).elim fun i hi => hsla _ i hi)
    (fun j => (L.exists_end_above a j).elim fun i hi => hsla _ i hi) σ
  have kb := (hsb.2 δ ⟨h.pos, le_rfl⟩).wordIsotopic_renamed
    (fun j => (L.exists_end_below b j).elim fun i hi => hslb _ i hi)
    (fun j => (L.exists_end_above b j).elim fun i hi => hslb _ i hi) τ
  have ea : (fun i => L.crossingEnd (L.height a) (σ i)) =
      Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event := funext fun i => by
    rw [crossingEnd, hσ]
    rcases i with i | j
    exacts [rfl, hL.segmentEnd_below b j]
  have eb : (fun i => L.crossingEnd (L.height b) (τ i)) =
      Cluster.aboveEnd (L.namedEnd f) (L.eventAt a).event := funext fun i => by
    rw [crossingEnd, hτ]
    rcases i with i | j
    exacts [rfl, hL.segmentEnd_above a j]
  have fst : (L.clusterAt a (L.eventAt a) δ).relabel σ =
      L.windowFst f a b (L.eventAt a) (L.eventAt b) δ := by
    refine Prod.ext (funext fun i => ?_) rfl
    rcases i with i | j <;> simp [windowFst, Cluster.relabel, Cluster.among, Cluster.others,
      clusterAt, levelAt, hσ, min_eq_left (by linarith : L.height a ≤ L.height b - δ)]
  have snd : (L.clusterAt b (L.eventAt b) δ).relabel τ =
      L.windowSnd f a b (L.eventAt a) (L.eventAt b) δ := by
    refine Prod.ext (funext fun i => ?_) rfl
    rcases i with i | j <;> simp [windowSnd, Cluster.relabel, Cluster.among, Cluster.others,
      clusterAt, levelAt, hτ, max_eq_left (by linarith : L.height a + δ ≤ L.height b)]
  have ba : ∀ u ∈ Icc (0 : ℝ) 1, (fun i => L.belowPath a (L.eventAt a) δ (p + u * (L.height a - p))
      (Equiv.sumCongr σ (Equiv.refl _) i)) =
      L.windowBelow f a b (L.eventAt a) (L.eventAt b) δ (p + u * (L.height a - p)) := fun u hu => by
    have hs := mem_Icc_of_mem_unit h₁.le hu
    funext i
    rcases i with (i | j) | j <;> simp [belowPath, windowBelow, hσ,
      min_eq_left (by linarith [hs.2] : p + u * (L.height a - p) ≤ L.height b - δ)]
  have ca : ∀ u ∈ Icc (0 : ℝ) 1, (fun i => L.abovePath a (L.eventAt a) δ
      (L.height a + u * (m - L.height a)) (Equiv.sumCongr σ (Equiv.refl _) i)) =
      L.windowMid f a b (L.eventAt a) (L.eventAt b) δ (L.height a + u * (m - L.height a)) :=
    fun u hu => by
    have hs := mem_Icc_of_mem_unit (by linarith : L.height a ≤ m) hu
    funext i
    rcases i with (i | j) | j <;> simp [abovePath, windowMid, hσ,
      min_eq_left (by linarith [hs.2] : L.height a + u * (m - L.height a) ≤ L.height b - δ)]
  have bb : ∀ u ∈ Icc (0 : ℝ) 1, (fun i => L.belowPath b (L.eventAt b) δ
      (m + u * (L.height b - m)) (Equiv.sumCongr τ (Equiv.refl _) i)) =
      fun i => L.windowMid f a b (L.eventAt a) (L.eventAt b) δ (m + u * (L.height b - m))
        (swapGroups ι _ _ i) := fun u hu => by
    have hs := mem_Icc_of_mem_unit (by linarith : m ≤ L.height b) hu
    funext i
    rcases i with (i | j) | j <;> simp [belowPath, windowMid, swapGroups, hτ,
      max_eq_left (by linarith [hs.1] : L.height a + δ ≤ m + u * (L.height b - m))]
  have cb : ∀ u ∈ Icc (0 : ℝ) 1, (fun i => L.abovePath b (L.eventAt b) δ
      (L.height b + u * (q - L.height b)) (Equiv.sumCongr τ (Equiv.refl _) i)) =
      L.windowAbove f a b (L.eventAt a) (L.eventAt b) δ (L.height b + u * (q - L.height b)) :=
    fun u hu => by
    have hs := mem_Icc_of_mem_unit h₃.le hu
    funext i
    rcases i with (i | j) | j <;> simp [abovePath, windowAbove, hτ,
      max_eq_left (by linarith [hs.1] : L.height a + δ ≤ L.height b + u * (q - L.height b))]
  have o : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the two slabs
  have hmid : m ∈ Icc (L.height a) (L.height b) := ⟨by linarith, by linarith⟩
  have lM := h.isLevel_windowMid hL hf hmid
  have sa : WordIsotopic (L.endsAt p) (L.endsAt m)
      (levelWord (Cluster.belowEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event)
          (L.eventAt a).event)
          (fun u => L.windowBelow f a b (L.eventAt a) (L.eventAt b) δ (p + u * (L.height a - p)))
          0 1 ++
        (L.windowFst f a b (L.eventAt a) (L.eventAt b) δ).word
          (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event) ++
        levelWord (Cluster.aboveEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event)
          (L.eventAt a).event)
          (fun u => L.windowMid f a b (L.eventAt a) (L.eventAt b) δ
            (L.height a + u * (m - L.height a))) 0 1)
      (L.slabWord p m a) ∧
      L.endsAt m = levelEnds (Cluster.aboveEnd (Cluster.belowEnd (L.namedEnd f)
        (L.eventAt b).event) (L.eventAt a).event)
        (L.windowMid f a b (L.eventAt a) (L.eventAt b) δ m) := by
    have b₀ := ba 0 o
    have c₁ := ca 1 i
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at b₀ c₁
    simp only [fst, ea, zero_mul, add_zero, one_mul, add_sub_cancel] at ka
    rw [b₀, c₁] at ka
    rw [levelWord_congr (Coupon := Coupon) ba, levelWord_congr (Coupon := Coupon) ca] at ka
    have e₀ := h.levelEnds_windowBelow hL hf
    have ka' := ka.cast e₀ rfl
    have et := ((hsa.2 δ ⟨h.pos, le_rfl⟩).isPath_cutWord hL hSa hm1).tgt_unique ka'.isPath_right
    exact ⟨(ka'.cast rfl et.symm).trans (hL.wordIsotopic_slabWord hSa hm1 hsa).symm, et⟩
  obtain ⟨sa, em⟩ := sa
  have sb : WordIsotopic (L.endsAt m) (L.endsAt q)
      (levelWord (Cluster.belowEnd (Cluster.aboveEnd (L.namedEnd f) (L.eventAt a).event)
          (L.eventAt b).event)
          (fun u i => L.windowMid f a b (L.eventAt a) (L.eventAt b) δ (m + u * (L.height b - m))
            (swapGroups ι _ _ i)) 0 1 ++
        (L.windowSnd f a b (L.eventAt a) (L.eventAt b) δ).word
          (Cluster.aboveEnd (L.namedEnd f) (L.eventAt a).event) ++
        levelWord (Cluster.aboveEnd (Cluster.aboveEnd (L.namedEnd f) (L.eventAt a).event)
          (L.eventAt b).event)
          (fun u => L.windowAbove f a b (L.eventAt a) (L.eventAt b) δ
            (L.height b + u * (q - L.height b))) 0 1)
      (L.slabWord m q b) := by
    have b₀ := bb 0 o
    have c₁ := cb 1 i
    simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at b₀ c₁
    simp only [snd, eb, zero_mul, add_zero, one_mul, add_sub_cancel] at kb
    rw [b₀, c₁] at kb
    rw [levelWord_congr (Coupon := Coupon) bb, levelWord_congr (Coupon := Coupon) cb] at kb
    rw [← namedEnd_swap, levelEnds_comp _ _ lM, ← em, h.levelEnds_windowAbove hL hf] at kb
    exact (namedEnd_swap (L := L) (f := f) (L.eventAt a) (L.eventAt b) ▸ kb).trans
      (hL.wordIsotopic_slabWord hSb h.lt_one hsb).symm
  -- the levels between the events
  have cM := fun {x y : ℝ} => ((continuous_windowMid (L := L) (f := f) (a := a) (b := b) (δ := δ)
    (L.eventAt a) (L.eventAt b)).comp
      (by fun_prop : Continuous fun u : ℝ => x + u * (y - x))).continuousOn (s := Icc 0 1)
  have lM' : ∀ {x y : ℝ}, x ∈ Icc (L.height a) (L.height b) → y ∈ Icc (L.height a) (L.height b) →
      x ≤ y → ∀ u ∈ Icc (0 : ℝ) 1,
        IsLevel (L.windowMid f a b (L.eventAt a) (L.eventAt b) δ (x + u * (y - x))) :=
    fun hx hy hxy u hu => h.isLevel_windowMid hL hf
      ⟨hx.1.trans (mem_Icc_of_mem_unit hxy hu).1, (mem_Icc_of_mem_unit hxy hu).2.trans hy.2⟩
  have halves := wordIsotopic_levelWord_halves (Coupon := Coupon)
    (Cluster.aboveEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event) (L.eventAt a).event)
    (ζ := fun u => L.windowMid f a b (L.eventAt a) (L.eventAt b) δ
      (L.height a + u * (L.height b - L.height a)))
    (cM (x := L.height a) (y := m)) (lM' (left_mem_Icc.2 h₂) hmid (by linarith))
    (cM (x := m) (y := L.height b)) (lM' hmid (right_mem_Icc.2 h₂) (by linarith))
    (fun u _ => by simp only [Function.comp_apply, hm]; ring_nf)
    (fun u _ => by simp only [Function.comp_apply, hm]; ring_nf)
  have rel := wordIsotopic_levelWord_relabel (Coupon := Coupon)
    (Cluster.aboveEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event) (L.eventAt a).event)
    (swapGroups ι (Fin (L.eventAt a).event.tgt.length) (Fin (L.eventAt b).event.src.length))
    zero_le_one (cM (x := m) (y := L.height b)) (lM' hmid (right_mem_Icc.2 h₂) (by linarith))
  simp only [Function.comp_def, namedEnd_swap, zero_mul, add_zero, one_mul, add_sub_cancel]
      at halves rel
  have lB := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.belowEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event)
        (L.eventAt a).event)
    (γ := fun u => L.windowBelow f a b (L.eventAt a) (L.eventAt b) δ (p + u * (L.height a - p)))
    zero_le_one ((continuous_windowBelow _ _).comp (by fun_prop)).continuousOn
    fun u hu => h.isLevel_windowBelow hL hf (mem_Icc_of_mem_unit h₁.le hu)
  have lA := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (Cluster.aboveEnd (L.namedEnd f) (L.eventAt a).event)
        (L.eventAt b).event)
    (γ := fun u => L.windowAbove f a b (L.eventAt a) (L.eventAt b) δ
      (L.height b + u * (q - L.height b)))
    zero_le_one ((continuous_windowAbove _ _).comp (by fun_prop)).continuousOn
    fun u hu => h.isLevel_windowAbove hL hf (mem_Icc_of_mem_unit h₃.le hu)
  have pA := (h.isValid_windowFst hL hf).isPath_word
    (e := Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event)
  have pB := (h.isValid_windowSnd hL hf).isPath_word
    (e := Cluster.aboveEnd (L.namedEnd f) (L.eventAt a).event)
  simp only [windowFst_belowLevel h.pos.le, windowFst_aboveLevel h.pos.le] at pA
  simp only [windowSnd_aboveLevel h.pos.le, windowSnd_belowLevel h.pos.le, ← namedEnd_swap,
    levelEnds_comp _ _ (h.isLevel_windowMid hL hf (right_mem_Icc.2 h₂))] at pB
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel, h.levelEnds_windowBelow hL hf] at lB
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel, h.levelEnds_windowAbove hL hf] at lA
  have lC := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (Cluster.belowEnd (L.namedEnd f) (L.eventAt b).event)
        (L.eventAt a).event)
    zero_le_one (cM (x := L.height a) (y := m)) (lM' (left_mem_Icc.2 h₂) hmid (by linarith))
  simp only [Function.comp_def, zero_mul, add_zero, one_mul, add_sub_cancel] at lC
  have k := ((halves.trans (rel.symm.appendLeft lC)).appendLeft
    (lB.append pA)).appendRight (pB.append lA)
  have k' := sa.append sb
  simp only [List.append_assoc] at k k'
  simpa [windowWord, pairWord, List.append_assoc] using k.trans k'

end IsWindowCut

end Layout

end Canon.Skein.RibbonLevel

end
