import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClusterPaths
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnPath

/-!
# Standard paths of levels on a chart

A path of levels that follows strands of a chart has the word of the path of their places with
the framings of a drawing: framings on the drawn side do not matter.

## Main definitions

* `Canon.Skein.RibbonLevel.Chart.levelOn`: the level of some strands, framed as in a drawing.

## Main statements

* `Canon.Skein.RibbonLevel.Chart.Follows.wordIsotopic_levelOn`
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}

/-- The framing of a drawing is on the side of a drawing. -/
theorem drawnFrame_left (a : TangleEnd κ) :
    bif a.2 then (drawnFrame a).1 < 0 else 0 < (drawnFrame a).1 := by
  cases h : a.2 <;> simp [drawnFrame, h]

/-- A framing on the side of a drawing does not vanish. -/
theorem ne_zero_of_left {a : TangleEnd κ} {v : ℝ × ℝ}
    (h : bif a.2 then v.1 < 0 else 0 < v.1) : v ≠ 0 := by
  rintro rfl
  cases ha : a.2 <;> simp [ha] at h

variable [Fintype ι] {e : ι → TangleEnd κ}

/-- Paths through the same places, both framed as in a drawing, have the same word. -/
theorem wordIsotopic_levelWord_of_fst_eq {γ γ' : ℝ → Level ι} {p q : ℝ} (hpq : p ≤ q)
    (hγ : ContinuousOn γ (Icc p q)) (hγ' : ContinuousOn γ' (Icc p q))
    (hlev : ∀ s ∈ Icc p q, IsLevel (γ s)) (h : ∀ s ∈ Icc p q, IsLeft e (γ s))
    (h' : ∀ s ∈ Icc p q, IsLeft e (γ' s)) (he : ∀ s ∈ Icc p q, ∀ i, (γ s i).1 = (γ' s i).1) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ p)) (levelEnds e (γ q))
      (levelWord e γ p q) (levelWord e γ' p q) := by
  set H : ℝ × ℝ → Level ι := fun x i =>
    ((γ x.1 i).1, (1 - x.2) • (γ x.1 i).2 + x.2 • (γ' x.1 i).2) with hHdef
  have hfst : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Icc p q ×ˢ Icc (0 : ℝ) 1) (Icc p q) :=
    fun _ hx => hx.1
  have hH : ContinuousOn H (Icc p q ×ˢ Icc (0 : ℝ) 1) := by
    refine continuousOn_pi.2 fun i => ?_
    have h₁ := (continuousOn_pi.1 (hγ.comp continuous_fst.continuousOn hfst) i)
    have h₂ := (continuousOn_pi.1 (hγ'.comp continuous_fst.continuousOn hfst) i)
    exact h₁.fst.prodMk (((continuousOn_const.sub continuous_snd.continuousOn).smul h₁.snd).add
      (continuous_snd.continuousOn.smul h₂.snd))
  have hleft : ∀ x ∈ Icc p q ×ˢ Icc (0 : ℝ) 1, IsLeft e (H x) := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩ i
    have a₁ := h s hs i
    have a₂ := h' s hs i
    cases hi : (e i).2 <;> simp only [hi, cond_true, cond_false] at a₁ a₂ ⊢ <;>
      simp only [hHdef, Prod.fst_add, Prod.smul_fst, smul_eq_mul] <;>
      rcases hu.1.eq_or_lt with rfl | hu0 <;> nlinarith [hu.2]
  have hlevH : ∀ x ∈ Icc p q ×ˢ Icc (0 : ℝ) 1, IsLevel (H x) := fun x hx =>
    ⟨(hlev _ hx.1).1, fun i => ne_zero_of_left (hleft x hx i)⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hp : p ∈ Icc p q := left_mem_Icc.2 hpq
  have hq : q ∈ Icc p q := right_mem_Icc.2 hpq
  have hb : EqOn (fun s => H (s, 0)) γ (Icc p q) := fun s _ => funext fun i => by simp [hHdef]
  have ht : EqOn (fun s => H (s, 1)) γ' (Icc p q) := fun s hs => funext fun i => by
    simp [hHdef, he s hs i]
  have vert : ∀ {s : ℝ}, s ∈ Icc p q → ∃ w : List (Slice κ Coupon),
      IsLevelWord e (fun u => H (s, u)) 0 1 w ∧
        WordIsotopic (levelEnds e (γ s)) (levelEnds e (γ s)) w [] := fun {s} hs => by
    have hc : ContinuousOn (fun u => H (s, u)) (Icc (0 : ℝ) 1) :=
      hH.comp (continuous_const.prodMk continuous_id).continuousOn fun u hu => ⟨hs, hu⟩
    obtain ⟨w, hw⟩ := exists_isLevelWord (Coupon := Coupon) (e := e) zero_le_one hc
      fun u hu => hlevH (s, u) ⟨hs, hu⟩
    have hn := hw.wordIsotopic_nil hc (fun u _ => listing_congr fun i j => by simp [leftOf, hHdef])
      fun i u hu => frameArg_ne_pi (hleft (s, u) ⟨hs, hu⟩ i)
    have el : ∀ u, levelEnds e (H (s, u)) = levelEnds e (γ s) := fun u =>
      congrArg (List.map e) (listing_congr fun i j => by simp [leftOf, hHdef])
    exact ⟨w, hw, hn.cast (el 0) (el 1)⟩
  obtain ⟨wr, hwr, hr⟩ := vert hq
  obtain ⟨wl, hwl, hl⟩ := vert hp
  have hlev' : ∀ s ∈ Icc p q, IsLevel (γ' s) := fun s hs =>
    ⟨fun i j e' => (hlev s hs).1 (by simpa [he s hs] using e'),
      fun i => ne_zero_of_left (h' s hs i)⟩
  have key := wordIsotopic_square hpq zero_le_one hH hlevH
    ((isLevelWord_levelWord (Coupon := Coupon) hpq hγ hlev).congr hb.symm) hwr hwl
    ((isLevelWord_levelWord (Coupon := Coupon) hpq hγ' hlev').congr ht.symm)
  have e' : ∀ s ∈ Icc p q, levelEnds e (γ' s) = levelEnds e (γ s) := fun s hs =>
    congrArg (List.map e) (listing_congr fun i j => by simp [leftOf, he s hs])
  have el : levelEnds e (H (q, 1)) = levelEnds e (γ q) :=
    congrArg (List.map e) (listing_congr fun i j => by simp [leftOf, hHdef])
  have hpath : IsPath (levelEnds e (γ p)) (levelWord (Coupon := Coupon) e γ' p q)
      (levelEnds e (γ q)) := by
    rw [← e' p hp, ← e' q hq]
    exact isPath_levelWord hpq hγ' hlev'
  have key := key.cast (by rw [show H (p, 0) = γ p from hb hp]) el
  have right := hr.appendLeft (isPath_levelWord (Coupon := Coupon) (e := e) hpq hγ hlev)
  simpa using (right.symm.trans key).trans (hl.appendRight hpath)

namespace Chart

variable {C : Chart κ}

variable (C) in
/-- The colours and directions of some strands. -/
def endOn (l : List (Fin C.size)) (i : {i // i ∈ l}) : TangleEnd κ := C.strandEnd i.1

variable (C) in
/-- The level of some strands at a height, framed as in a drawing. -/
def levelOn (l : List (Fin C.size)) (y : ℝ) : Level {i // i ∈ l} := fun i =>
  ((C.place i.1 y 0, C.place i.1 y 2), drawnFrame (C.strandEnd i.1))

theorem isLeft_levelOn (l : List (Fin C.size)) (y : ℝ) : IsLeft (C.endOn l) (C.levelOn l y) :=
  fun _ => drawnFrame_left _

theorem continuousOn_levelOn {l : List (Fin C.size)} {s : Set ℝ}
    (hc : ∀ x ∈ l, ContinuousOn (C.place x) s) : ContinuousOn (C.levelOn l) s :=
  continuousOn_pi.2 fun i => (((PiLp.continuous_apply 2 _ 0).comp_continuousOn (hc i.1 i.2)).prodMk
    ((PiLp.continuous_apply 2 _ 2).comp_continuousOn (hc i.1 i.2))).prodMk continuousOn_const

variable {f : ι → Fin C.size} {γ : ℝ → Level ι} {p q : ℝ} {l : List (Fin C.size)}

omit [Fintype ι] in
/-- A path follows its strands on every smaller interval. -/
theorem Follows.mono (h : C.Follows f e γ p q l) {p' q' : ℝ} (hp : p ≤ p') (hq : q' ≤ q) :
    C.Follows f e γ p' q' l :=
  have hsub := Icc_subset_Icc hp hq
  { h with
    continuousOn := h.continuousOn.mono hsub
    isLevel := fun s hs => h.isLevel s (hsub hs)
    isLeft := fun s hs => h.isLeft s (hsub hs)
    place := fun s hs => h.place s (hsub hs) }

omit [Fintype ι] in
/-- The order of the list does not matter. -/
theorem Follows.perm (h : C.Follows f e γ p q l) {l' : List (Fin C.size)} (hl : l.Perm l') :
    C.Follows f e γ p q l' :=
  { h with
    range_eq := fun x => hl.mem_iff.symm.trans (h.range_eq x)
    nodup := hl.nodup_iff.1 h.nodup }

omit [Fintype ι] in
/-- The standard path of the strands follows them too. -/
theorem Follows.levelOn (h : C.Follows f e γ p q l)
    (hc : ∀ x ∈ l, ContinuousOn (C.place x) (Icc p q)) :
    C.Follows Subtype.val (C.endOn l) (C.levelOn l) p q l where
  injective := Subtype.val_injective
  range_eq x := ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
  nodup := h.nodup
  end_eq _ := rfl
  continuousOn := continuousOn_levelOn hc
  isLevel s hs := ⟨fun i j e' => by
    obtain ⟨a, ha⟩ := (h.range_eq i.1).1 i.2
    obtain ⟨b, hb⟩ := (h.range_eq j.1).1 j.2
    refine Subtype.ext ?_
    rw [← ha, ← hb, (h.isLevel s hs).1 (a₁ := a) (a₂ := b) (by
      simpa [Chart.levelOn, h.place s hs, ha, hb] using e')],
    fun _ => drawnFrame_ne_zero _⟩
  isLeft s _ := isLeft_levelOn l s
  place _ _ _ := rfl

/-- A path that follows strands has the word of their standard path. -/
theorem Follows.wordIsotopic_levelOn (h : C.Follows f e γ p q l) (hpq : p ≤ q)
    (hc : ∀ x ∈ l, ContinuousOn (C.place x) (Icc p q)) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ p)) (levelEnds e (γ q))
      (levelWord e γ p q) (levelWord (C.endOn l) (C.levelOn l) p q) := by
  classical
  let σ : ι ≃ {i // i ∈ l} := Equiv.ofBijective (fun i => ⟨f i, (h.range_eq _).2 ⟨i, rfl⟩⟩)
    ⟨fun i j e' => h.injective (congrArg Subtype.val e'),
      fun x => ((h.range_eq x.1).1 x.2).imp fun _ hi => Subtype.ext hi⟩
  have hσ : ∀ i, (σ i).1 = f i := fun _ => rfl
  have hL := h.levelOn hc
  have hpath : ContinuousOn (fun s i => C.levelOn l s (σ i)) (Icc p q) :=
    continuousOn_pi.2 fun i => continuousOn_pi.1 hL.continuousOn (σ i)
  have hp := left_mem_Icc.2 hpq
  have hq := right_mem_Icc.2 hpq
  have hend : (fun i => C.endOn l (σ i)) = e := funext fun i => (h.end_eq i).symm
  have h₁ := wordIsotopic_levelWord_of_fst_eq (Coupon := Coupon) (e := e) (γ := γ)
    (γ' := fun s i => C.levelOn l s (σ i)) hpq h.continuousOn hpath h.isLevel h.isLeft
    (fun s hs i => by rw [h.end_eq i]; exact drawnFrame_left _) (fun s hs i => h.place s hs i)
  have h₂ := wordIsotopic_levelWord_relabel (Coupon := Coupon) (e := C.endOn l) σ hpq
    hL.continuousOn hL.isLevel
  rw [hend] at h₂
  have he : ∀ s ∈ Icc p q, levelEnds (C.endOn l) (C.levelOn l s) = levelEnds e (γ s) :=
    fun s hs => by
      rw [← levelEnds_comp (C.endOn l) σ (hL.isLevel s hs), hend]
      exact congrArg (List.map e) (listing_congr fun i j => by
        simp [leftOf, h.place s hs, Chart.levelOn, hσ])
  exact h₁.trans (h₂.cast (he p hp) (he q hq))

end Chart

end Canon.Skein.RibbonLevel

end
