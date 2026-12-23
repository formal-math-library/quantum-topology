import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventNaturality

/-!
# Two events at one height

Two small clusters apart from each other among the same points give one word in either order: the
pair moves through such pairs to two standard clusters on one line, where their slices are
distant and commute.

## Main definitions

* `Canon.Skein.RibbonLevel.Cluster.IsApart`: two clusters small against their distance.
* `Canon.Skein.RibbonLevel.Cluster.pairWord`: the word of one cluster, then that of the other.

## Main results

* `Canon.Skein.RibbonLevel.Cluster.IsApart.wordIsotopic_pairWord`: the two orders are isotopic.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}

section Swap

variable {α : Type*} {β : Type*}

/-- The two last groups of three exchanged. -/
def swapGroups (ι α β : Type*) : (ι ⊕ α) ⊕ β ≃ (ι ⊕ β) ⊕ α :=
  (Equiv.sumAssoc ι α β).trans
    (((Equiv.refl ι).sumCongr (Equiv.sumComm α β)).trans (Equiv.sumAssoc ι β α).symm)

theorem sumElim_swapGroups {M : Type*} (f : ι → M) (g : α → M) (h : β → M) :
    (fun i => Sum.elim (Sum.elim f h) g (swapGroups ι α β i)) = Sum.elim (Sum.elim f g) h := by
  funext i
  rcases i with (i | i) | i <;> rfl

variable [Fintype ι] [Fintype α] [Fintype β] (e : ι → TangleEnd κ) (f : α → TangleEnd κ)
  (h : β → TangleEnd κ)

private theorem levelEnds_swapGroups {o : Level ι} {p : Level α} {q : Level β}
    (hl : IsLevel (Sum.elim (Sum.elim o q) p)) :
    levelEnds (Sum.elim (Sum.elim e f) h) (Sum.elim (Sum.elim o p) q) =
      levelEnds (Sum.elim (Sum.elim e h) f) (Sum.elim (Sum.elim o q) p) := by
  rw [← levelEnds_comp (Sum.elim (Sum.elim e h) f) (swapGroups ι α β) hl, sumElim_swapGroups,
    sumElim_swapGroups]

private theorem wordIsotopic_levelWord_swapGroups {o : ℝ → Level ι} {p : ℝ → Level α}
    {q : ℝ → Level β}
    (hc : ContinuousOn (fun s => Sum.elim (Sum.elim (o s) (q s)) (p s)) (Icc 0 1))
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, IsLevel (Sum.elim (Sum.elim (o s) (q s)) (p s))) :
    WordIsotopic (Coupon := Coupon)
      (levelEnds (Sum.elim (Sum.elim e h) f) (Sum.elim (Sum.elim (o 0) (q 0)) (p 0)))
      (levelEnds (Sum.elim (Sum.elim e h) f) (Sum.elim (Sum.elim (o 1) (q 1)) (p 1)))
      (levelWord (Sum.elim (Sum.elim e f) h) (fun s => Sum.elim (Sum.elim (o s) (p s)) (q s)) 0 1)
      (levelWord (Sum.elim (Sum.elim e h) f) (fun s => Sum.elim (Sum.elim (o s) (q s)) (p s))
        0 1) := by
  have := wordIsotopic_levelWord_relabel (Coupon := Coupon) (Sum.elim (Sum.elim e h) f)
    (swapGroups ι α β) zero_le_one hc hl
  simp only [sumElim_swapGroups] at this
  rwa [show (fun s i => Sum.elim (Sum.elim (o s) (q s)) (p s) (swapGroups ι α β i)) =
    fun s => Sum.elim (Sum.elim (o s) (p s)) (q s) from funext fun s =>
      sumElim_swapGroups (o s) (p s) (q s)] at this

end Swap

namespace Cluster

variable {ι' : Type w'} {g g' : Event κ Coupon} {C : Cluster g ι} {C' : Cluster g' ι}

/-- The cluster among other points. -/
def among (C : Cluster g ι) (o : Level ι') : Cluster g ι' := (o, C.2)

theorem continuous_among : Continuous fun x : Cluster g ι × Level ι' => x.1.among x.2 := by
  unfold among
  fun_prop

/-- Two clusters among the same points, small against their distance. -/
structure IsApart (C : Cluster g ι) (C' : Cluster g' ι) : Prop where
  isValid : C.IsValid
  isValid' : C'.IsValid
  others_eq : C'.others = C.others
  centre_ne : C.centre ≠ C'.centre
  near_below : ∀ j, 8 * ‖(C.below j).1‖ < ‖C.centre - C'.centre‖
  near_above : ∀ j, 8 * ‖(C.above j).1‖ < ‖C.centre - C'.centre‖
  near_below' : ∀ j, 8 * ‖(C'.below j).1‖ < ‖C.centre - C'.centre‖
  near_above' : ∀ j, 8 * ‖(C'.above j).1‖ < ‖C.centre - C'.centre‖

namespace IsApart

/-- The order of the two clusters does not matter. -/
protected theorem symm (h : IsApart C C') : IsApart C' C :=
  ⟨h.isValid', h.isValid, h.others_eq.symm, h.centre_ne.symm,
    fun j => norm_sub_rev C.centre C'.centre ▸ h.near_below' j,
    fun j => norm_sub_rev C.centre C'.centre ▸ h.near_above' j,
    fun j => norm_sub_rev C.centre C'.centre ▸ h.near_below j,
    fun j => norm_sub_rev C.centre C'.centre ▸ h.near_above j⟩

private theorem isValid_amongLegs {n : ℕ} {b : Level (Fin n)} (h : IsApart C C')
    (hl : IsLevel (Sum.elim C.others (placed C'.centre b)))
    (hb : ∀ j, 8 * ‖(b j).1‖ < ‖C.centre - C'.centre‖) :
    (C.among (Sum.elim C.others (placed C'.centre b))).IsValid := by
  have far : ∀ j, ‖C.centre - C'.centre‖ - ‖(b j).1‖ ≤ ‖C'.centre + (b j).1 - C.centre‖ :=
    fun j => by
      rw [show C'.centre + (b j).1 - C.centre = (b j).1 - (C.centre - C'.centre) by abel,
        norm_sub_rev (b j).1]
      exact norm_sub_norm_le _ _
  refine ⟨hl, Sum.forall.2 ⟨fun i => h.isValid.ne_centre i, fun j he => ?_⟩,
    Sum.forall.2 ⟨fun i => h.isValid.near_below i, fun k j => ?_⟩,
    Sum.forall.2 ⟨fun i => h.isValid.near_above i, fun k j => ?_⟩, h.isValid.shaped⟩
  · replace he : C'.centre + (b j).1 = C.centre := he
    have := far j
    rw [he, sub_self, norm_zero] at this
    linarith [hb j, norm_nonneg (b j).1]
  · show 4 * ‖(C.below j).1‖ < ‖C'.centre + (b k).1 - C.centre‖
    linarith [far k, hb k, h.near_below j, norm_nonneg (C.centre - C'.centre)]
  · show 4 * ‖(C.above j).1‖ < ‖C'.centre + (b k).1 - C.centre‖
    linarith [far k, hb k, h.near_above j, norm_nonneg (C.centre - C'.centre)]

theorem belowLevel_eq (h : IsApart C C') :
    C'.belowLevel = Sum.elim C.others (placed C'.centre C'.below) := by
  rw [← h.others_eq]
  rfl

theorem aboveLevel_eq (h : IsApart C C') :
    C'.aboveLevel = Sum.elim C.others (placed C'.centre C'.above) := by
  rw [← h.others_eq]
  rfl

/-- The first cluster is valid among the others and the legs below the second one. -/
theorem isValid_among_below (h : IsApart C C') : (C.among C'.belowLevel).IsValid := by
  rw [h.belowLevel_eq]
  exact h.isValid_amongLegs (h.belowLevel_eq ▸ h.isValid'.isLevel_belowLevel) h.near_below'

/-- The first cluster is valid among the others and the legs above the second one. -/
theorem isValid_among_above (h : IsApart C C') : (C.among C'.aboveLevel).IsValid := by
  rw [h.aboveLevel_eq]
  exact h.isValid_amongLegs (h.aboveLevel_eq ▸ h.isValid'.isLevel_aboveLevel) h.near_above'

end IsApart

variable [Fintype ι] (e : ι → TangleEnd κ)

/-- Of two clusters at one height the first, then the second. -/
def pairWord (C : Cluster g ι) (C' : Cluster g' ι) : List (Slice κ Coupon) :=
  (C.among C'.belowLevel).word (belowEnd e g') ++ (C'.among C.aboveLevel).word (aboveEnd e g)

/-- A standard cluster has its padded word. -/
theorem IsStandard.wordIsotopic_word {e : ι → TangleEnd κ} (h : C.IsStandard e) :
    WordIsotopic (levelEnds (belowEnd e g) C.belowLevel) (levelEnds (aboveEnd e g) C.aboveLevel)
      (C.word e) (C.paddedWord e) := by
  have hw : C.IsWord e (levelWord (belowEnd e g) (fun _ => C.belowLevel) 0 1 ++ C.paddedWord e ++
      levelWord (aboveEnd e g) (fun _ => C.aboveLevel) 0 1) :=
    ⟨fun _ => C, continuousOn_const, fun _ _ => h.toIsValid, rfl, h, rfl⟩
  have nB := wordIsotopic_nil_of_const (isLevelWord_levelWord (Coupon := Coupon)
    (e := belowEnd e g) zero_le_one (γ := fun _ : ℝ => C.belowLevel) continuousOn_const
      fun _ _ => h.isLevel_belowLevel) h.isLevel_belowLevel fun _ _ => rfl
  have nA := wordIsotopic_nil_of_const (isLevelWord_levelWord (Coupon := Coupon)
    (e := aboveEnd e g) zero_le_one (γ := fun _ : ℝ => C.aboveLevel) continuousOn_const
      fun _ _ => h.isLevel_aboveLevel) h.isLevel_aboveLevel fun _ _ => rfl
  have := (h.toIsValid.isWord_word.wordIsotopic hw).trans
    ((nB.appendRight h.isPath_paddedWord).append nA)
  simpa using this

namespace IsApart

variable {e}

/-- The ends just below two clusters do not depend on their order. -/
theorem levelEnds_below_comm (h : IsApart C C') :
    levelEnds (belowEnd (belowEnd e g') g) (C.among C'.belowLevel).belowLevel =
      levelEnds (belowEnd (belowEnd e g) g') (C'.among C.belowLevel).belowLevel := by
  show levelEnds (Sum.elim (Sum.elim e g'.src.get) g.src.get)
      (Sum.elim (Sum.elim C'.others (placed C'.centre C'.below)) (placed C.centre C.below)) =
    levelEnds (Sum.elim (Sum.elim e g.src.get) g'.src.get)
      (Sum.elim (Sum.elim C.others (placed C.centre C.below)) (placed C'.centre C'.below))
  rw [h.others_eq]
  exact levelEnds_swapGroups _ _ _ h.symm.isValid_among_below.isLevel_belowLevel

/-- The ends just above two clusters do not depend on their order. -/
theorem levelEnds_above_comm (h : IsApart C C') :
    levelEnds (aboveEnd (aboveEnd e g') g) (C.among C'.aboveLevel).aboveLevel =
      levelEnds (aboveEnd (aboveEnd e g) g') (C'.among C.aboveLevel).aboveLevel := by
  show levelEnds (Sum.elim (Sum.elim e g'.tgt.get) g.tgt.get)
      (Sum.elim (Sum.elim C'.others (placed C'.centre C'.above)) (placed C.centre C.above)) =
    levelEnds (Sum.elim (Sum.elim e g.tgt.get) g'.tgt.get)
      (Sum.elim (Sum.elim C.others (placed C.centre C.above)) (placed C'.centre C'.above))
  rw [h.others_eq]
  exact levelEnds_swapGroups _ _ _ h.symm.isValid_among_above.isLevel_aboveLevel

/-- Between the two clusters the ends agree. -/
theorem levelEnds_middle (h : IsApart C C') :
    levelEnds (aboveEnd (belowEnd e g') g) (C.among C'.belowLevel).aboveLevel =
      levelEnds (belowEnd (aboveEnd e g) g') (C'.among C.aboveLevel).belowLevel := by
  show levelEnds (Sum.elim (Sum.elim e g'.src.get) g.tgt.get)
      (Sum.elim (Sum.elim C'.others (placed C'.centre C'.below)) (placed C.centre C.above)) =
    levelEnds (Sum.elim (Sum.elim e g.tgt.get) g'.src.get)
      (Sum.elim (Sum.elim C.others (placed C.centre C.above)) (placed C'.centre C'.below))
  rw [h.others_eq]
  exact levelEnds_swapGroups _ _ _ h.symm.isValid_among_above.isLevel_belowLevel

/-- The word of two clusters leads from the ends below both to those above both. -/
theorem isPath_pairWord (h : IsApart C C') :
    IsPath (levelEnds (belowEnd (belowEnd e g') g) (C.among C'.belowLevel).belowLevel)
      (pairWord e C C')
      (levelEnds (aboveEnd (aboveEnd e g) g') (C'.among C.aboveLevel).aboveLevel) :=
  (h.levelEnds_middle ▸ h.isValid_among_below.isPath_word).append
    h.symm.isValid_among_above.isPath_word

end IsApart

section Path

variable {e} {γ : ℝ → Cluster g ι} {γ' : ℝ → Cluster g' ι}

/-- The word of two clusters slides along a path of pairs apart. -/
theorem wordIsotopic_pairWord_natural (hγ : ContinuousOn γ (Icc 0 1))
    (hγ' : ContinuousOn γ' (Icc 0 1)) (h : ∀ s ∈ Icc (0 : ℝ) 1, IsApart (γ s) (γ' s)) :
    WordIsotopic
      (levelEnds (belowEnd (belowEnd e g') g) ((γ 0).among (γ' 0).belowLevel).belowLevel)
      (levelEnds (aboveEnd (aboveEnd e g) g') ((γ' 1).among (γ 1).aboveLevel).aboveLevel)
      (levelWord (belowEnd (belowEnd e g') g)
          (fun s => ((γ s).among (γ' s).belowLevel).belowLevel) 0 1 ++ pairWord e (γ 1) (γ' 1))
      (pairWord e (γ 0) (γ' 0) ++ levelWord (aboveEnd (aboveEnd e g) g')
          (fun s => ((γ' s).among (γ s).aboveLevel).aboveLevel) 0 1) := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have c₁ : ContinuousOn (fun s => (γ s).among (γ' s).belowLevel) (Icc 0 1) :=
    continuous_among.comp_continuousOn (hγ.prodMk (continuous_belowLevel.comp_continuousOn hγ'))
  have c₂ : ContinuousOn (fun s => (γ' s).among (γ s).aboveLevel) (Icc 0 1) :=
    continuous_among.comp_continuousOn (hγ'.prodMk (continuous_aboveLevel.comp_continuousOn hγ))
  have n₁ := wordIsotopic_word_natural (e := belowEnd e g') c₁ fun s hs =>
    (h s hs).isValid_among_below
  have n₂ := wordIsotopic_word_natural (e := aboveEnd e g) c₂ fun s hs =>
    (h s hs).symm.isValid_among_above
  have hmid : EqOn (fun s => ((γ s).among (γ' s).belowLevel).aboveLevel)
      (fun s => Sum.elim (Sum.elim (γ s).others (placed (γ' s).centre (γ' s).below))
        (placed (γ s).centre (γ s).above)) (Icc 0 1) := fun s hs => by
    show Sum.elim (Sum.elim (γ' s).others _) _ = _
    rw [(h s hs).others_eq]
    rfl
  have mid : WordIsotopic (Coupon := Coupon)
      (levelEnds (belowEnd (aboveEnd e g) g') ((γ' 0).among (γ 0).aboveLevel).belowLevel)
      (levelEnds (belowEnd (aboveEnd e g) g') ((γ' 1).among (γ 1).aboveLevel).belowLevel)
      (levelWord (aboveEnd (belowEnd e g') g)
        (fun s => ((γ s).among (γ' s).belowLevel).aboveLevel) 0 1)
      (levelWord (belowEnd (aboveEnd e g) g')
        (fun s => ((γ' s).among (γ s).aboveLevel).belowLevel) 0 1) := by
    rw [levelWord_congr hmid]
    exact wordIsotopic_levelWord_swapGroups (o := fun s => (γ s).others)
      (p := fun s => placed (γ' s).centre (γ' s).below)
      (q := fun s => placed (γ s).centre (γ s).above) e g'.src.get g.tgt.get
      (continuous_belowLevel.comp_continuousOn c₂)
      fun s hs => (h s hs).symm.isValid_among_above.isLevel_belowLevel
  have n₁' := n₁.cast rfl (h 1 h1m).levelEnds_middle
  have pw₁ : IsPath (levelEnds (belowEnd (belowEnd e g') g)
      ((γ 0).among (γ' 0).belowLevel).belowLevel)
      (((γ 0).among (γ' 0).belowLevel).word (belowEnd e g'))
      (levelEnds (belowEnd (aboveEnd e g) g') ((γ' 0).among (γ 0).aboveLevel).belowLevel) :=
    (h 0 h0m).levelEnds_middle ▸ (h 0 h0m).isValid_among_below.isPath_word
  have t₁ := n₁'.appendRight ((h 1 h1m).symm.isValid_among_above.isPath_word (e := aboveEnd e g))
  have t₂ := (mid.appendLeft pw₁).appendRight
    ((h 1 h1m).symm.isValid_among_above.isPath_word (e := aboveEnd e g))
  have t₃ := n₂.appendLeft pw₁
  simp only [pairWord, List.append_assoc] at t₁ t₂ t₃ ⊢
  exact t₁.trans (t₂.trans t₃)

end Path

namespace IsApart

variable {e}

/-- Two standard clusters on one line commute. -/
private theorem wordIsotopic_pairWord_standard (h : IsApart C C') (hC : C.IsStandard e)
    (hC' : C'.IsStandard e) (hlt : C.centre.1 < C'.centre.1) :
    WordIsotopic (levelEnds (belowEnd (belowEnd e g') g) (C.among C'.belowLevel).belowLevel)
      (levelEnds (aboveEnd (aboveEnd e g) g') (C'.among C.aboveLevel).aboveLevel)
      (pairWord e C C') (pairWord e C' C) := by
  have hd : ‖C.centre - C'.centre‖ = C'.centre.1 - C.centre.1 := by
    rw [Prod.norm_def, Prod.snd_sub, hC.centre_axis, hC'.centre_axis, sub_self, norm_zero,
      max_eq_left (norm_nonneg _), Prod.fst_sub, Real.norm_eq_abs, abs_sub_comm,
      abs_of_pos (sub_pos.2 hlt)]
  have hx : ∀ {g₀ : Event κ Coupon} {D : Cluster g₀ ι}, D.IsStandard e → ∀ {n : ℕ}
      {b : Level (Fin n)}, (∀ i j, 4 * ‖(b j).1‖ < ‖(D.others i).1 - D.centre‖) →
      IsBeside D.others D.centre.1 (placed D.centre b) := by
    intro g₀ D hD n b hb
    refine isBeside_of_lt (fun i he => hD.ne_centre i
      (Prod.ext he ((hD.others_axis i).1.trans hD.centre_axis.symm))) fun i j => ?_
    have hi : ‖(D.others i).1 - D.centre‖ = |(D.others i).1.1 - D.centre.1| := by
      rw [Prod.norm_def, Prod.snd_sub, (hD.others_axis i).1, hD.centre_axis, sub_self, norm_zero,
        max_eq_left (norm_nonneg _), Prod.fst_sub, Real.norm_eq_abs]
    have hj := norm_fst_le (b j).1
    rw [Real.norm_eq_abs] at hj
    simp only [placed, Prod.fst_add, add_sub_cancel_left]
    linarith [hb i j, abs_nonneg (b j).1.1]
  set o := C.others with ho
  set c := C.centre.1
  set c' := C'.centre.1
  set L := (leftPart o c).map e with hL
  set M := (((leftPart o c').filter fun i => decide (c < (o i).1.1))).map e with hM
  set R := (rightPart o c').map e with hR
  -- the other points and the legs of the second cluster, cut at the centre of the first
  have second : ∀ {n : ℕ} {b : Level (Fin n)} (f : Fin n → TangleEnd κ),
      (∀ i j, 4 * ‖(b j).1‖ < ‖(o i).1 - C'.centre‖) →
      (∀ j, 8 * ‖(b j).1‖ < ‖C.centre - C'.centre‖) → StrictMono (fun j => (b j).1.1) →
      IsLevel (Sum.elim o (placed C'.centre b)) →
      (leftPart (Sum.elim o (placed C'.centre b)) c).map (Sum.elim e f) = L ∧
        (rightPart (Sum.elim o (placed C'.centre b)) c).map (Sum.elim e f) =
          M ++ (List.ofFn f ++ R) := by
    intro n b f hb hb8 hmono hl
    have hbe : IsBeside o c' (placed C'.centre b) := by
      have := hx hC' (b := b) (by rwa [h.others_eq])
      rwa [h.others_eq] at this
    have hleg : ∀ j, c < (placed C'.centre b j).1.1 := fun j => by
      have h' := norm_fst_le (b j).1
      rw [Real.norm_eq_abs] at h'
      show c < C'.centre.1 + (b j).1.1
      linarith [hb8 j, (abs_le.1 h').1, norm_nonneg (b j).1]
    have hfin : listing (placed C'.centre b) = List.finRange n :=
      listing_eq_finRange hl.inr fun i j hij => by simpa [placed] using hmono hij
    have e₁ : (leftPart o c').filter (fun i => decide ((o i).1.1 < c)) = leftPart o c := by
      simp only [leftPart, List.filter_filter]
      refine List.filter_congr fun i _ => ?_
      rw [← Bool.decide_and]
      exact decide_eq_decide.2 ⟨fun h' => h'.1, fun h' => ⟨h', h'.trans hlt⟩⟩
    have e₂ : (rightPart o c').filter (fun i => decide ((o i).1.1 < c)) = [] :=
      List.filter_eq_nil_iff.2 fun i hi => by simpa using (hlt.trans (mem_rightPart.1 hi)).le
    have e₃ : (rightPart o c').filter (fun i => decide (c < (o i).1.1)) = rightPart o c' :=
      List.filter_eq_self.2 fun i hi => by simpa using hlt.trans (mem_rightPart.1 hi)
    have e₄ : (List.finRange n).filter
        (fun j => decide ((placed C'.centre b j).1.1 < c)) = [] :=
      List.filter_eq_nil_iff.2 fun j _ => by simpa using (hleg j).le
    have e₅ : (List.finRange n).filter
        (fun j => decide (c < (placed C'.centre b j).1.1)) = List.finRange n :=
      List.filter_eq_self.2 fun j _ => by simpa using hleg j
    constructor
    · show ((listing (Sum.elim o (placed C'.centre b))).filter _).map _ = _
      rw [listing_sumElim hl hbe, hfin]
      simp only [List.filter_append, List.filter_map, List.map_append, List.map_map]
      erw [e₁, e₂, e₄]
      simp [hL, Function.comp_def]
    · show ((listing (Sum.elim o (placed C'.centre b))).filter _).map _ = _
      rw [listing_sumElim hl hbe, hfin]
      simp only [List.filter_append, List.filter_map, List.map_append, List.map_map]
      erw [e₃, e₅]
      simp [hM, hR, List.ofFn_eq_map, Function.comp_def]
      rfl
  -- the other points and the legs of the first cluster, cut at the centre of the second
  have first : ∀ {n : ℕ} {b : Level (Fin n)} (f : Fin n → TangleEnd κ),
      (∀ i j, 4 * ‖(b j).1‖ < ‖(o i).1 - C.centre‖) →
      (∀ j, 8 * ‖(b j).1‖ < ‖C.centre - C'.centre‖) → StrictMono (fun j => (b j).1.1) →
      IsLevel (Sum.elim o (placed C.centre b)) →
      (leftPart (Sum.elim o (placed C.centre b)) c').map (Sum.elim e f) =
          L ++ (List.ofFn f ++ M) ∧
        (rightPart (Sum.elim o (placed C.centre b)) c').map (Sum.elim e f) = R := by
    intro n b f hb hb8 hmono hl
    have hbe : IsBeside o c (placed C.centre b) := hx hC hb
    have hleg : ∀ j, (placed C.centre b j).1.1 < c' := fun j => by
      have h' := norm_fst_le (b j).1
      rw [Real.norm_eq_abs] at h'
      show C.centre.1 + (b j).1.1 < c'
      linarith [hb8 j, (abs_le.1 h').2, norm_nonneg (b j).1]
    have hfin : listing (placed C.centre b) = List.finRange n :=
      listing_eq_finRange hl.inr fun i j hij => by simpa [placed] using hmono hij
    have e₁ : (leftPart o c).filter (fun i => decide ((o i).1.1 < c')) = leftPart o c :=
      List.filter_eq_self.2 fun i hi => by simpa using (mem_leftPart.1 hi).trans hlt
    have e₂ : (rightPart o c).filter (fun i => decide ((o i).1.1 < c')) =
        (leftPart o c').filter (fun i => decide (c < (o i).1.1)) := by
      simp only [leftPart, rightPart, List.filter_filter]
      exact List.filter_congr fun i _ => Bool.and_comm _ _
    have e₃ : (leftPart o c).filter (fun i => decide (c' < (o i).1.1)) = [] :=
      List.filter_eq_nil_iff.2 fun i hi => by simpa using ((mem_leftPart.1 hi).trans hlt).le
    have e₆ : (rightPart o c).filter (fun i => decide (c' < (o i).1.1)) = rightPart o c' := by
      simp only [rightPart, List.filter_filter]
      refine List.filter_congr fun i _ => ?_
      rw [← Bool.decide_and]
      exact decide_eq_decide.2 ⟨fun h' => h'.1, fun h' => ⟨h', hlt.trans h'⟩⟩
    have e₄ : (List.finRange n).filter
        (fun j => decide (c' < (placed C.centre b j).1.1)) = [] :=
      List.filter_eq_nil_iff.2 fun j _ => by simpa using (hleg j).le
    have e₅ : (List.finRange n).filter
        (fun j => decide ((placed C.centre b j).1.1 < c')) = List.finRange n :=
      List.filter_eq_self.2 fun j _ => by simpa using hleg j
    constructor
    · show ((listing (Sum.elim o (placed C.centre b))).filter _).map _ = _
      rw [listing_sumElim hl hbe, hfin]
      simp only [List.filter_append, List.filter_map, List.map_append, List.map_map]
      erw [e₁, e₂, e₅]
      simp [hL, hM, List.ofFn_eq_map, Function.comp_def]
    · show ((listing (Sum.elim o (placed C.centre b))).filter _).map _ = _
      rw [listing_sumElim hl hbe, hfin]
      simp only [List.filter_append, List.filter_map, List.map_append, List.map_map]
      erw [e₃, e₄, e₆]
      simp [hR, Function.comp_def]
  have s₁ : (C.among C'.belowLevel).IsStandard (belowEnd e g') :=
    { toIsValid := h.isValid_among_below
      others_axis := Sum.forall.2 ⟨fun i => hC'.others_axis i, fun j =>
        ⟨show C'.centre.2 + (C'.below j).1.2 = 0 by rw [hC'.centre_axis, (hC'.below_axis j).1,
          add_zero], (hC'.below_axis j).2⟩⟩
      centre_axis := hC.centre_axis, below_axis := hC.below_axis, above_axis := hC.above_axis
      strictMono_below := hC.strictMono_below, strictMono_above := hC.strictMono_above }
  have s₂ : (C'.among C.aboveLevel).IsStandard (aboveEnd e g) :=
    { toIsValid := h.symm.isValid_among_above
      others_axis := Sum.forall.2 ⟨fun i => hC.others_axis i, fun j =>
        ⟨show C.centre.2 + (C.above j).1.2 = 0 by rw [hC.centre_axis, (hC.above_axis j).1,
          add_zero], (hC.above_axis j).2⟩⟩
      centre_axis := hC'.centre_axis, below_axis := hC'.below_axis, above_axis := hC'.above_axis
      strictMono_below := hC'.strictMono_below, strictMono_above := hC'.strictMono_above }
  have s₃ : (C'.among C.belowLevel).IsStandard (belowEnd e g) :=
    { toIsValid := h.symm.isValid_among_below
      others_axis := Sum.forall.2 ⟨fun i => hC.others_axis i, fun j =>
        ⟨show C.centre.2 + (C.below j).1.2 = 0 by rw [hC.centre_axis, (hC.below_axis j).1,
          add_zero], (hC.below_axis j).2⟩⟩
      centre_axis := hC'.centre_axis, below_axis := hC'.below_axis, above_axis := hC'.above_axis
      strictMono_below := hC'.strictMono_below, strictMono_above := hC'.strictMono_above }
  have s₄ : (C.among C'.aboveLevel).IsStandard (aboveEnd e g') :=
    { toIsValid := h.isValid_among_above
      others_axis := Sum.forall.2 ⟨fun i => hC'.others_axis i, fun j =>
        ⟨show C'.centre.2 + (C'.above j).1.2 = 0 by rw [hC'.centre_axis, (hC'.above_axis j).1,
          add_zero], (hC'.above_axis j).2⟩⟩
      centre_axis := hC.centre_axis, below_axis := hC.below_axis, above_axis := hC.above_axis
      strictMono_below := hC.strictMono_below, strictMono_above := hC.strictMono_above }
  obtain ⟨p₁, q₁⟩ := second g'.src.get
    (fun i j => by rw [ho, ← h.others_eq]; exact hC'.near_below i j)
    h.near_below' hC'.strictMono_below (h.belowLevel_eq ▸ hC'.isLevel_belowLevel)
  obtain ⟨p₄, q₄⟩ := second g'.tgt.get
    (fun i j => by rw [ho, ← h.others_eq]; exact hC'.near_above i j)
    h.near_above' hC'.strictMono_above (h.aboveLevel_eq ▸ hC'.isLevel_aboveLevel)
  obtain ⟨p₂, q₂⟩ := first g.tgt.get hC.near_above h.near_above hC.strictMono_above
    hC.isLevel_aboveLevel
  obtain ⟨p₃, q₃⟩ := first g.src.get hC.near_below h.near_below hC.strictMono_below
    hC.isLevel_belowLevel
  rw [List.ofFn_get] at q₁ p₂ p₃ q₄
  rw [← h.belowLevel_eq] at p₁ q₁
  rw [← h.aboveLevel_eq] at p₄ q₄
  have l₁ : (C.among C'.belowLevel).leftEnds (belowEnd e g') = L := p₁
  have r₁ : (C.among C'.belowLevel).rightEnds (belowEnd e g') = M ++ (g'.src ++ R) := q₁
  have l₄ : (C.among C'.aboveLevel).leftEnds (aboveEnd e g') = L := p₄
  have r₄ : (C.among C'.aboveLevel).rightEnds (aboveEnd e g') = M ++ (g'.tgt ++ R) := q₄
  have l₂ : (C'.among C.aboveLevel).leftEnds (aboveEnd e g) = L ++ (g.tgt ++ M) := p₂
  have r₂ : (C'.among C.aboveLevel).rightEnds (aboveEnd e g) = R := q₂
  have l₃ : (C'.among C.belowLevel).leftEnds (belowEnd e g) = L ++ (g.src ++ M) := p₃
  have r₃ : (C'.among C.belowLevel).rightEnds (belowEnd e g) = R := q₃
  have w₁ := s₁.wordIsotopic_word.cast rfl h.levelEnds_middle
  have w₃ := s₃.wordIsotopic_word.cast rfl h.symm.levelEnds_middle
  have left := w₁.append s₂.wordIsotopic_word
  have right := (w₃.append s₄.wordIsotopic_word).cast h.levelEnds_below_comm.symm
    h.levelEnds_above_comm
  refine left.trans (WordIsotopic.trans ?_ right.symm)
  have comm := ((wordIsotopic_comm g.isPath_drawnWord g'.isPath_drawnWord M).whisker L R).cast
    (s' := levelEnds (belowEnd (belowEnd e g') g) (C.among C'.belowLevel).belowLevel)
    (t' := levelEnds (aboveEnd (aboveEnd e g) g') (C'.among C.aboveLevel).aboveLevel)
    (by rw [s₁.levelEnds_belowLevel, l₁, r₁]; simp [List.append_assoc])
    (by rw [s₂.levelEnds_aboveLevel, l₂, r₂]; simp [List.append_assoc])
  simp only [paddedWord, l₁, r₁, l₂, r₂, l₃, r₃, l₄, r₄]
  simpa [List.append_assoc, List.map_map, Function.comp_def, Slice.whisker_whisker] using comm

omit [Fintype ι] in
/-- The legs of a shaped event alone are led to standard ones. -/
private theorem exists_legs {g₀ : Event κ Coupon} {D : Cluster g₀ ι} (hD : D.IsValid) :
    ∃ b : ℝ → Level (Fin g₀.src.length), ∃ t : ℝ → Level (Fin g₀.tgt.length),
      Continuous b ∧ Continuous t ∧ b 0 = D.below ∧ t 0 = D.above ∧
      (∀ s, g₀.IsShaped (b s) (t s)) ∧
      (∀ j, (b 1 j).1.2 = 0 ∧ (b 1 j).2 = drawnFrame (g₀.src.get j)) ∧
      (∀ j, (t 1 j).1.2 = 0 ∧ (t 1 j).2 = drawnFrame (g₀.tgt.get j)) ∧
      (StrictMono fun j => (b 1 j).1.1) ∧ StrictMono fun j => (t 1 j).1.1 := by
  have hv : (D.among (fun i : PEmpty.{w + 1} => i.elim)).IsValid :=
    ⟨⟨fun i => i.elim, fun i => i.elim⟩, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      hD.shaped⟩
  obtain ⟨_, γ, hγ, hγv, hγ0, hγ1, -⟩ := hv.exists_isWord (e := fun i => i.elim)
  set φ : ℝ → ℝ := fun s => max 0 (min s 1) with hφ
  have hm : ∀ s, φ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hc : Continuous fun s => γ (φ s) := hγ.comp_continuous (by fun_prop) hm
  refine ⟨fun s => (γ (φ s)).below, fun s => (γ (φ s)).above,
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hc))),
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hc))), ?_, ?_,
    fun s => (hγv _ (hm s)).shaped, ?_, ?_, ?_, ?_⟩ <;> simp only [hφ, min_eq_left zero_le_one,
      min_self, max_self, max_eq_right zero_le_one]
  · rw [hγ0]; rfl
  · rw [hγ0]; rfl
  exacts [hγ1.below_axis, hγ1.above_axis, hγ1.strictMono_below, hγ1.strictMono_above]

omit [Fintype ι] in
private theorem eventually_small {n : ℕ} {b : ℝ → Level (Fin n)} (hb : Continuous b) {d : ℝ → ℝ}
    (hd : Continuous d) (hpos : ∀ s, 0 < d s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, 8 * r * ‖(b s j).1‖ < d s := by
  refine (isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_).filter_mono
    nhdsWithin_le_nhds
  refine eventually_all.2 fun j => ContinuousAt.eventually_lt ?_ ?_ (by simpa using hpos s)
  · exact ((continuous_const.mul continuous_fst).mul
      ((continuous_fst.comp
        ((continuous_apply j).comp (hb.comp continuous_snd))).norm)).continuousAt
  · exact (hd.comp continuous_snd).continuousAt

/-- Two clusters apart move through such pairs to standard ones. -/
private theorem exists_path_isStandard (h : IsApart C C') :
    ∃ γ : ℝ → Cluster g ι, ∃ γ' : ℝ → Cluster g' ι, Continuous γ ∧ Continuous γ' ∧
      γ 0 = C ∧ γ' 0 = C' ∧ (∀ s ∈ Icc (0 : ℝ) 1, IsApart (γ s) (γ' s)) ∧
      (γ 1).IsStandard e ∧ (γ' 1).IsStandard e := by
  obtain ⟨b, t, hb, ht, hb0, ht0, hbt, hb1, ht1, hbm, htm⟩ := exists_legs h.isValid
  obtain ⟨b', t', hb', ht', hb0', ht0', hbt', hb1', ht1', hbm', htm'⟩ := exists_legs h.isValid'
  have hq : IsLevel (Sum.elim C.others fun x : Bool =>
      ((bif x then C'.centre else C.centre), ((1, 0) : ℝ × ℝ))) := by
    refine h.isValid.isLevel_others.sumElim_of_ne ⟨?_, fun _ => by simp⟩ ?_
    · rintro (_ | _) (_ | _) he
      exacts [rfl, absurd he h.centre_ne, absurd he h.centre_ne.symm, rfl]
    · rintro i (_ | _)
      exacts [h.isValid.ne_centre i, h.others_eq ▸ h.isValid'.ne_centre i]
  obtain ⟨q, hqc, hq0, hql, hq1⟩ := hq.exists_path_axis
    (f := Sum.elim (fun i => drawnFrame (e i)) fun _ => (1, 0)) <| by
      rintro (i | i)
      exacts [drawnFrame_ne_zero _, by simp]
  set d : ι ⊕ Bool → ι ⊕ Bool → ℝ → ℝ := fun x y s => ‖(q s x).1 - (q s y).1‖ with hd
  have hdc : ∀ x y, Continuous (d x y) := fun x y => by simp only [hd]; fun_prop
  have hdp : ∀ {x y}, x ≠ y → ∀ s, 0 < d x y s := fun hxy s =>
    norm_pos_iff.2 (sub_ne_zero.2 ((hql s).1.ne hxy))
  have small : ∀ {n : ℕ} {l : ℝ → Level (Fin n)}, Continuous l → ∀ k : Bool,
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, x ≠ Sum.inr k → ∀ s ∈ Icc (0 : ℝ) 1, ∀ j,
        8 * r * ‖(l s j).1‖ < d x (Sum.inr k) s := fun {n l} hl k =>
    eventually_all.2 fun x => by
      rcases eq_or_ne x (Sum.inr k) with rfl | hx
      · exact .of_forall fun r hne => absurd rfl hne
      · filter_upwards [eventually_small hl (hdc x (.inr k)) (hdp hx)] with r hr _ using hr
  obtain ⟨ρ, hρ, hρ1, sb, st, sb', st'⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ))
    (((eventually_le_nhds (zero_lt_one (α := ℝ))).filter_mono nhdsWithin_le_nhds).and
      ((small hb false).and ((small ht false).and
        ((small hb' true).and (small ht' true)))))).exists
  replace hρ : 0 < ρ := hρ
  set u : ℝ → ℝ := fun s => max (2 * s - 1) 0 with hu
  set r : ℝ → ℝ := fun s => 1 - min (2 * s) 1 + min (2 * s) 1 * ρ with hr
  set o : ℝ → Level ι := fun s i => q (u s) (.inl i) with ho
  let γ : ℝ → Cluster g ι := fun s => (o s, (q (u s) (.inr false)).1,
    fun j => (r s • (b (u s) j).1, (b (u s) j).2), fun j => (r s • (t (u s) j).1, (t (u s) j).2))
  let γ' : ℝ → Cluster g' ι := fun s => (o s, (q (u s) (.inr true)).1,
    fun j => (r s • (b' (u s) j).1, (b' (u s) j).2),
    fun j => (r s • (t' (u s) j).1, (t' (u s) j).2))
  have huc : Continuous u := by simp only [hu]; fun_prop
  have hrc : Continuous r := by simp only [hr]; fun_prop
  have hu0 : u 0 = 0 := by simp [hu]
  have hu1 : u 1 = 1 := by norm_num [hu]
  have hr0 : r 0 = 1 := by simp [hr]
  have hr1 : r 1 = ρ := by norm_num [hr]
  have hrm : ∀ s ∈ Icc (0 : ℝ) 1, 0 < r s ∧ r s ≤ 1 := fun s hs => by
    have h₁ : min (2 * s) 1 ≤ 1 := min_le_right _ _
    have h₂ : 0 ≤ min (2 * s) 1 := le_min (by linarith [hs.1]) zero_le_one
    simp only [hr]
    constructor <;> nlinarith
  -- every leg is short against its distances to the other points
  have key : ∀ {n : ℕ} {l : ℝ → Level (Fin n)} {k : Bool},
      (∀ x, x ≠ Sum.inr k → ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, 8 * ρ * ‖(l s j).1‖ < d x (Sum.inr k) s) →
      ∀ x, x ≠ Sum.inr k → ∀ m : ℝ, (∀ j, m * ‖(l 0 j).1‖ < d x (Sum.inr k) 0) → 0 ≤ m → m ≤ 8 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, m * ‖r s • (l (u s) j).1‖ < d x (Sum.inr k) (u s) := by
    intro n l k hs' x hx m h0 hm0 hm8 s hs j
    obtain ⟨hr0', hr1'⟩ := hrm s hs
    rw [norm_smul, Real.norm_of_nonneg hr0'.le, ← mul_assoc]
    rcases le_total (2 * s) 1 with h2 | h2
    · rw [show u s = 0 from max_eq_right (by linarith)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm0 hr1')
        (norm_nonneg _)) (h0 j)
    · rw [show r s = ρ by simp [hr, min_eq_right h2]]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm8 hρ.le) (norm_nonneg _))
        (hs' x hx _ ⟨le_max_right _ _, max_le (by linarith [hs.2]) zero_le_one⟩ j)
  have c0 : ∀ i, (q 0 (.inl i)) = C.others i := fun i => congrFun hq0 (.inl i)
  have k0 : ∀ k : Bool, (q 0 (.inr k)).1 = bif k then C'.centre else C.centre :=
    fun k => congrArg Prod.fst (congrFun hq0 (.inr k))
  have dc : d (.inr true) (.inr false) 0 = ‖C.centre - C'.centre‖ := by
    simp [hd, k0, norm_sub_rev]
  have dc' : d (.inr false) (.inr true) 0 = ‖C.centre - C'.centre‖ := by simp [hd, k0]
  have di : ∀ i, d (.inl i) (.inr false) 0 = ‖(C.others i).1 - C.centre‖ := fun i => by
    simp [hd, k0, c0]
  have di' : ∀ i, d (.inl i) (.inr true) 0 = ‖(C'.others i).1 - C'.centre‖ := fun i => by
    simp [hd, k0, c0, h.others_eq]
  have hol : ∀ s, IsLevel (o s) := fun s =>
    ⟨fun i j hij => Sum.inl_injective ((hql _).1 hij), fun i => (hql _).2 _⟩
  refine ⟨γ, γ', by simp only [γ, ho]; fun_prop, by simp only [γ', ho]; fun_prop, ?_, ?_,
    fun s hs => ?_, ?_, ?_⟩
  · simp [γ, ho, hu0, hr0, c0, k0, hb0, ht0]
    rfl
  · simp [γ', ho, hu0, hr0, c0, k0, hb0', ht0', ← h.others_eq]
    rfl
  · have n4 : (0 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 8 := by norm_num
    have n8 : (0 : ℝ) ≤ 8 ∧ (8 : ℝ) ≤ 8 := by norm_num
    have hdist : d (.inr true) (.inr false) (u s) = ‖(γ s).centre - (γ' s).centre‖ :=
      norm_sub_rev _ _
    refine
      { isValid := ⟨hol s, fun i hi => Sum.inl_ne_inr ((hql (u s)).1 hi),
          fun i => key sb (.inl i) (by simp) 4 (fun j => ?_) n4.1 n4.2 s hs,
          fun i => key st (.inl i) (by simp) 4 (fun j => ?_) n4.1 n4.2 s hs,
          (hbt (u s)).smul (hrm s hs).1⟩
        isValid' := ⟨hol s, fun i hi => Sum.inl_ne_inr ((hql (u s)).1 hi),
          fun i => key sb' (.inl i) (by simp) 4 (fun j => ?_) n4.1 n4.2 s hs,
          fun i => key st' (.inl i) (by simp) 4 (fun j => ?_) n4.1 n4.2 s hs,
          (hbt' (u s)).smul (hrm s hs).1⟩
        others_eq := rfl
        centre_ne := fun hc => by simpa using (hql (u s)).1 hc
        near_below := fun j => hdist ▸
          key sb (.inr true) (by simp) 8 (fun j => ?_) n8.1 n8.2 s hs j
        near_above := fun j => hdist ▸
          key st (.inr true) (by simp) 8 (fun j => ?_) n8.1 n8.2 s hs j
        near_below' := key sb' (.inr false) (by simp) 8 (fun j => ?_) n8.1 n8.2 s hs
        near_above' := key st' (.inr false) (by simp) 8 (fun j => ?_) n8.1 n8.2 s hs }
    · rw [hb0, di]; exact h.isValid.near_below i j
    · rw [ht0, di]; exact h.isValid.near_above i j
    · rw [hb0', di']; exact h.isValid'.near_below i j
    · rw [ht0', di']; exact h.isValid'.near_above i j
    · rw [hb0, dc]; exact h.near_below j
    · rw [ht0, dc]; exact h.near_above j
    · rw [hb0', dc']; exact h.near_below' j
    · rw [ht0', dc']; exact h.near_above' j
  · refine
      { toIsValid := ?_
        others_axis := fun i => by simpa [γ, ho, hu1, others] using hq1 (.inl i)
        centre_axis := by simpa [γ, hu1, centre] using (hq1 (.inr false)).1
        below_axis := fun j => by simpa [γ, hu1, hr1, below, hρ.ne'] using hb1 j
        above_axis := fun j => by simpa [γ, hu1, hr1, above, hρ.ne'] using ht1 j
        strictMono_below := by simpa [γ, hu1, hr1, below] using hbm.const_mul hρ
        strictMono_above := by simpa [γ, hu1, hr1, above] using htm.const_mul hρ }
    refine ⟨hol 1, fun i hi => Sum.inl_ne_inr ((hql (u 1)).1 hi),
      fun i => key sb (.inl i) (by simp) 4 (fun j => ?_) (by norm_num) (by norm_num) 1
        (right_mem_Icc.2 zero_le_one),
      fun i => key st (.inl i) (by simp) 4 (fun j => ?_) (by norm_num) (by norm_num) 1
        (right_mem_Icc.2 zero_le_one), (hbt (u 1)).smul (hrm 1 (right_mem_Icc.2 zero_le_one)).1⟩
    · rw [hb0, di]; exact h.isValid.near_below i j
    · rw [ht0, di]; exact h.isValid.near_above i j
  · refine
      { toIsValid := ?_
        others_axis := fun i => by simpa [γ', ho, hu1, others] using hq1 (.inl i)
        centre_axis := by simpa [γ', hu1, centre] using (hq1 (.inr true)).1
        below_axis := fun j => by simpa [γ', hu1, hr1, below, hρ.ne'] using hb1' j
        above_axis := fun j => by simpa [γ', hu1, hr1, above, hρ.ne'] using ht1' j
        strictMono_below := by simpa [γ', hu1, hr1, below] using hbm'.const_mul hρ
        strictMono_above := by simpa [γ', hu1, hr1, above] using htm'.const_mul hρ }
    refine ⟨hol 1, fun i hi => Sum.inl_ne_inr ((hql (u 1)).1 hi),
      fun i => key sb' (.inl i) (by simp) 4 (fun j => ?_) (by norm_num) (by norm_num) 1
        (right_mem_Icc.2 zero_le_one),
      fun i => key st' (.inl i) (by simp) 4 (fun j => ?_) (by norm_num) (by norm_num) 1
        (right_mem_Icc.2 zero_le_one), (hbt' (u 1)).smul (hrm 1 (right_mem_Icc.2 zero_le_one)).1⟩
    · rw [hb0', di']; exact h.isValid'.near_below i j
    · rw [ht0', di']; exact h.isValid'.near_above i j

/-- Two clusters at one height commute. -/
theorem wordIsotopic_pairWord (h : IsApart C C') :
    WordIsotopic (levelEnds (belowEnd (belowEnd e g') g) (C.among C'.belowLevel).belowLevel)
      (levelEnds (aboveEnd (aboveEnd e g) g') (C'.among C.aboveLevel).aboveLevel)
      (pairWord e C C') (pairWord e C' C) := by
  obtain ⟨γ, γ', hγ, hγ', rfl, rfl, hs, hγ1, hγ1'⟩ := h.exists_path_isStandard (e := e)
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h1 := hs 1 h1m
  have std : WordIsotopic
      (levelEnds (belowEnd (belowEnd e g') g) ((γ 1).among (γ' 1).belowLevel).belowLevel)
      (levelEnds (aboveEnd (aboveEnd e g) g') ((γ' 1).among (γ 1).aboveLevel).aboveLevel)
      (pairWord e (γ 1) (γ' 1)) (pairWord e (γ' 1) (γ 1)) := by
    rcases lt_trichotomy (γ 1).centre.1 (γ' 1).centre.1 with hlt | heq | hlt
    · exact h1.wordIsotopic_pairWord_standard hγ1 hγ1' hlt
    · exact absurd (Prod.ext heq (hγ1.centre_axis.trans hγ1'.centre_axis.symm)) h1.centre_ne
    · exact (h1.symm.wordIsotopic_pairWord_standard hγ1' hγ1 hlt).symm.cast
        h1.levelEnds_below_comm.symm h1.levelEnds_above_comm
  have n := wordIsotopic_pairWord_natural (e := e) hγ.continuousOn hγ'.continuousOn hs
  have n' := (wordIsotopic_pairWord_natural (e := e) hγ'.continuousOn hγ.continuousOn
    fun s hm => (hs s hm).symm).cast h.levelEnds_below_comm.symm h1.levelEnds_above_comm
  have cB : Continuous fun s => ((γ' s).among (γ s).belowLevel).belowLevel :=
    continuous_belowLevel.comp (continuous_among.comp (hγ'.prodMk (continuous_belowLevel.comp hγ)))
  have cA : Continuous fun s => ((γ' s).among (γ s).aboveLevel).aboveLevel :=
    continuous_aboveLevel.comp (continuous_among.comp (hγ'.prodMk (continuous_aboveLevel.comp hγ)))
  have eB : WordIsotopic (Coupon := Coupon)
      (levelEnds (belowEnd (belowEnd e g') g) ((γ 0).among (γ' 0).belowLevel).belowLevel)
      (levelEnds (belowEnd (belowEnd e g') g) ((γ 1).among (γ' 1).belowLevel).belowLevel)
      (levelWord (belowEnd (belowEnd e g') g)
        (fun s => ((γ s).among (γ' s).belowLevel).belowLevel) 0 1)
      (levelWord (belowEnd (belowEnd e g) g')
        (fun s => ((γ' s).among (γ s).belowLevel).belowLevel) 0 1) := by
    rw [h.levelEnds_below_comm, h1.levelEnds_below_comm, levelWord_congr
      (γ' := fun s => Sum.elim (Sum.elim (γ s).others (placed (γ' s).centre (γ' s).below))
        (placed (γ s).centre (γ s).below)) fun s hm => by
        show Sum.elim (Sum.elim (γ' s).others _) _ = _
        rw [(hs s hm).others_eq]; rfl]
    exact wordIsotopic_levelWord_swapGroups (o := fun s => (γ s).others)
      (p := fun s => placed (γ' s).centre (γ' s).below)
      (q := fun s => placed (γ s).centre (γ s).below) e g'.src.get g.src.get cB.continuousOn
      fun s hm => (hs s hm).symm.isValid_among_below.isLevel_belowLevel
  have eA : WordIsotopic (Coupon := Coupon)
      (levelEnds (aboveEnd (aboveEnd e g) g') ((γ' 0).among (γ 0).aboveLevel).aboveLevel)
      (levelEnds (aboveEnd (aboveEnd e g) g') ((γ' 1).among (γ 1).aboveLevel).aboveLevel)
      (levelWord (aboveEnd (aboveEnd e g') g)
        (fun s => ((γ s).among (γ' s).aboveLevel).aboveLevel) 0 1)
      (levelWord (aboveEnd (aboveEnd e g) g')
        (fun s => ((γ' s).among (γ s).aboveLevel).aboveLevel) 0 1) := by
    rw [levelWord_congr
      (γ' := fun s => Sum.elim (Sum.elim (γ s).others (placed (γ' s).centre (γ' s).above))
        (placed (γ s).centre (γ s).above)) fun s hm => by
        show Sum.elim (Sum.elim (γ' s).others _) _ = _
        rw [(hs s hm).others_eq]; rfl]
    exact wordIsotopic_levelWord_swapGroups (o := fun s => (γ s).others)
      (p := fun s => placed (γ' s).centre (γ' s).above)
      (q := fun s => placed (γ s).centre (γ s).above) e g'.tgt.get g.tgt.get cA.continuousOn
      fun s hm => (hs s hm).symm.isValid_among_above.isLevel_aboveLevel
  have pX := h.isPath_pairWord (e := e)
  have pY : IsPath
      (levelEnds (belowEnd (belowEnd e g') g) ((γ 0).among (γ' 0).belowLevel).belowLevel)
      (pairWord e (γ' 0) (γ 0))
      (levelEnds (aboveEnd (aboveEnd e g) g') ((γ' 0).among (γ 0).aboveLevel).aboveLevel) :=
    h.levelEnds_below_comm ▸ h.levelEnds_above_comm ▸ h.symm.isPath_pairWord
  have both := n.symm.trans ((((eB.appendRight h1.isPath_pairWord).trans
    (std.appendLeft eB.isPath_right)).trans n').trans (eA.appendLeft pY))
  have back : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hm =>
    ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hA : ∀ s ∈ Icc (0 : ℝ) 1, IsLevel ((γ' s).among (γ s).aboveLevel).aboveLevel :=
    fun s hm => (hs s hm).symm.isValid_among_above.isLevel_aboveLevel
  have cancel := wordIsotopic_levelWord_reverse_append (Coupon := Coupon)
    (aboveEnd (aboveEnd e g) g') zero_le_one
    (γ := fun s => ((γ' (1 - s)).among (γ (1 - s)).aboveLevel).aboveLevel)
    (cA.continuousOn.comp (f := fun s => 1 - s) (by fun_prop) back) fun s hm => hA _ (back hm)
  simp only [zero_add, sub_sub_cancel, sub_self] at cancel
  have pR := isPath_levelWord (Coupon := Coupon) (e := aboveEnd (aboveEnd e g) g') zero_le_one
    (γ := fun s => ((γ' (1 - s)).among (γ (1 - s)).aboveLevel).aboveLevel)
    (cA.continuousOn.comp (f := fun s => 1 - s) (by fun_prop) back) fun s hm => hA _ (back hm)
  simp only [sub_zero, sub_self] at pR
  have t₁ := cancel.appendLeft pX
  have t₂ := both.appendRight pR
  have t₃ := cancel.appendLeft pY
  simp only [List.append_assoc, List.append_nil] at t₁ t₂ t₃
  exact t₁.symm.trans (t₂.trans t₃)

end IsApart

end Cluster

end Canon.Skein.RibbonLevel

end
