import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PassSlab
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Transport
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.WordFamily

/-!
# The word of a layout of monotone strands

When every vertex is passed by a strand and no coupon is present, the segments form strands that
rise or fall from the bottom to the top. If their levels stay near a family of levels, the word of
the layout is the transport along that family.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsMonotone.wordIsotopic_word`
-/

noncomputable section

open Set AffineMap

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  [Fintype ι] {e : ι → TangleEnd κ}

/-- Two transports in a row make one. -/
theorem Reference.wordIsotopic_transport_trans (R : Reference ι) {x y z : Level ι} {s t m : ℝ}
    (hx : x ∈ R.near s) (hy : y ∈ R.near t) (hz : z ∈ R.near m) :
    WordIsotopic (Coupon := Coupon) (levelEnds e x) (levelEnds e z)
      (R.transport e x y s t ++ R.transport e y z t m) (R.transport e x z s m) := by
  have sx := isPath_lineMap (Coupon := Coupon) (e := e) (R.convex_near s) (R.isLevel_near s) hx
    (R.level_mem s)
  have sz := isPath_lineMap (Coupon := Coupon) (e := e) (R.convex_near m) (R.isLevel_near m)
    (R.level_mem m) hz
  have bt := wordIsotopic_lineMap_back (Coupon := Coupon) (e := e) (R.convex_near t)
    (R.isLevel_near t) (R.level_mem t) hy
  have pa := R.isPath_along (Coupon := Coupon) (e := e)
  have l₁ := ((bt.appendLeft (pa s t)).appendRight ((pa t m).append sz)).appendLeft sx
  have l₂ := ((R.wordIsotopic_along_trans (Coupon := Coupon) (e := e) s t m).appendRight
    sz).appendLeft sx
  simp only [Reference.transport, List.append_assoc, List.append_nil] at l₁ l₂ ⊢
  exact l₁.trans l₂

namespace Layout

variable {S : Shape κ Coupon} {L : Layout S} (strand : Fin S.numSegments → ι)

variable (L) in
/-- Every vertex is passed by one strand, every free height is crossed once by every strand, and
segments have the colour and direction of their strands. -/
structure IsMonotone (e : ι → TangleEnd κ) : Prop where
  eventAt_eq : ∀ a, ∃ x k₀ k₁,
    L.eventAt a = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ ∧ strand k₀ = strand k₁
  bijective : ∀ p ∈ Ico (-1 : ℝ) 1, (∀ a, L.height a ≠ p) →
    Function.Bijective fun k : L.Across p => strand k.1
  segmentEnd_eq : ∀ k, L.segmentEnd k = e (strand k)

variable {strand}

/-- The level at a free height read on the strands. -/
def IsMonotone.levelOn (h : L.IsMonotone strand e) {p : ℝ} (hp : p ∈ Ico (-1 : ℝ) 1)
    (hfree : ∀ a, L.height a ≠ p) : Level ι :=
  fun i => L.acrossLevel p ((Equiv.ofBijective _ (h.bijective p hp hfree)).symm i)

variable (h : L.IsMonotone strand e) (R : Reference ι)

variable (strand) in
/-- All levels of strands are near the family. -/
def IsFollowingLevels : Prop :=
  ∀ (s : ℝ) (f : ι → Fin S.numSegments), (∀ i, strand (f i) = i) → (∀ i, L.Reaches (f i) s) →
    (fun i => L.levelPoint (f i) s s) ∈ R.near s

variable {R} (hF : IsFollowingLevels (L := L) strand R)

omit [Fintype ι] in
include hF in
/-- The level read on the strands is near the family. -/
theorem IsMonotone.levelOn_mem {p : ℝ} (hp : p ∈ Ico (-1 : ℝ) 1) (hfree : ∀ a, L.height a ≠ p) :
    h.levelOn hp hfree ∈ R.near p :=
  hF p _ (fun i => Equiv.ofBijective_apply_symm_apply _ (h.bijective p hp hfree) i) fun _ =>
    reaches_across _

variable (hL : L.IsAdmissible)
include hL

/-- The ends above a free height are those of the strands there. -/
theorem IsMonotone.endsAt_eq {p : ℝ} (hp : p ∈ Ico (-1 : ℝ) 1) (hfree : ∀ a, L.height a ≠ p) :
    L.endsAt p = levelEnds e (h.levelOn hp hfree) := by
  have hl := hL.isLevel_acrossLevel hfree
  set σ := Equiv.ofBijective _ (h.bijective p hp hfree)
  rw [endsAt, ← levelEnds_comp _ σ.symm hl]
  congr 1
  funext i
  exact (h.segmentEnd_eq _).trans (congrArg e (σ.apply_symm_apply i))

include hF

/-- The word of a layout of monotone strands from a free height is the transport along the
family. -/
theorem IsMonotone.wordIsotopic_wordFrom (hs : L.HasSlopes) {xt : Level ι}
    (hxt : ∀ k, L.Reaches k 1 → L.levelPoint k 1 1 = xt (strand k)) :
    ∀ (l : List S.EventNode) (p : ℝ) (hl : L.IsStart p l),
      xt ∈ R.near 1 ∧ WordIsotopic (L.endsAt p) (levelEnds S.top L.top) (L.wordFrom p l)
        (R.transport e (h.levelOn ⟨hl.neg_one_le, hl.lt_one⟩ hl.height_ne) xt p 1) := by
  intro l
  induction l with
  | nil =>
    intro p hl
    set hp : p ∈ Ico (-1 : ℝ) 1 := ⟨hl.neg_one_le, hl.lt_one⟩
    set σ := Equiv.ofBijective _ (h.bijective p hp hl.height_ne) with hσ
    set γ : ℝ → Level (L.Across p) := fun u k =>
      L.levelPoint k.1 (p + u * (1 - p)) (p + u * (1 - p))
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, p + u * (1 - p) ∈ Icc p 1 := fun u hu =>
      ⟨by nlinarith [hu.1, hl.lt_one], by nlinarith [hu.2, hl.lt_one]⟩
    have hγc : Continuous γ :=
      continuous_pi fun k => (L.continuous_levelPoint k.1).comp (by fun_prop :
        Continuous fun u : ℝ => (p + u * (1 - p), p + u * (1 - p)))
    have hγl : ∀ u ∈ Icc (0 : ℝ) 1, IsLevel (γ u) := fun u hu => hl.isLevel_above hL (hmem u hu)
    have hee : (fun i => L.acrossEnd p (σ.symm i)) = e := funext fun i =>
      (h.segmentEnd_eq _).trans (congrArg e (σ.apply_symm_apply i))
    have hr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : L.Across p, L.Reaches k.1 (p + u * (1 - p)) := by
      intro u hu k
      obtain ⟨j, hj⟩ := hl.exists_top k
      exact (L.reaches_iff (dir_ne_zero_across k)).2
        ⟨k.2.1.trans (hmem u hu).1, by rw [hj]; simpa [pos] using (hmem u hu).2⟩
    have rel := wordIsotopic_levelWord_relabel (Coupon := Coupon) (L.acrossEnd p) σ.symm
      zero_le_one hγc.continuousOn hγl
    rw [hee] at rel
    have conv := wordIsotopic_levelWord_convex (Coupon := Coupon) (e := e) (zero_le_one (α := ℝ))
      (fun u _ => R.convex_near (lineMap p 1 u)) (fun u _ => R.isLevel_near _)
      (γ := fun u i => γ u (σ.symm i)) (δ := fun u : ℝ => R.level (lineMap p 1 u))
      (continuous_pi fun i => (continuous_apply _).comp hγc).continuousOn
      (R.continuous_level.comp lineMap_continuous).continuousOn
      (fun u hu => by
        have := hF _ _ (fun i => σ.apply_symm_apply i) fun i => hr u hu (σ.symm i)
        rwa [show lineMap p 1 u = p + u * (1 - p) by
          rw [lineMap_apply_module]; simp only [smul_eq_mul]; ring])
      fun u _ => R.level_mem _
    have h₁ : (fun i => γ 1 (σ.symm i)) = xt := funext fun i => by
      have hr1 := hr 1 (right_mem_Icc.2 zero_le_one) (σ.symm i)
      simp only [γ, one_mul, add_sub_cancel] at hr1 ⊢
      rw [hxt _ hr1]
      exact congrArg xt (σ.apply_symm_apply i)
    have h₀ : (fun i => γ 0 (σ.symm i)) = h.levelOn hp hl.height_ne := funext fun i => by
      simp [γ, levelOn, acrossLevel, hσ]
    have top : levelEnds S.top L.top = levelEnds (L.acrossEnd p) (γ 1) := by
      simpa [γ] using ((hl.levelEnds_top hL).2).symm
    have start : L.endsAt p = levelEnds (L.acrossEnd p) (γ 0) := by simp [γ, endsAt]; rfl
    have e₀ : levelEnds e (fun i => γ 0 (σ.symm i)) = L.endsAt p := by
      rw [start, ← levelEnds_comp _ σ.symm (hγl 0 (left_mem_Icc.2 zero_le_one)), hee]
    have e₁ : levelEnds e (fun i => γ 1 (σ.symm i)) = levelEnds S.top L.top := by
      rw [top, ← levelEnds_comp _ σ.symm (hγl 1 (right_mem_Icc.2 zero_le_one)), hee]
    have k := (rel.symm.cast start.symm top.symm).trans (conv.cast e₀ e₁)
    refine ⟨?_, (hl.wordIsotopic_wordFrom_nil hL).symm.trans ?_⟩
    · rw [← h₁]
      have := hF 1 _ (fun i => σ.apply_symm_apply i) fun i => by
        simpa using hr 1 (right_mem_Icc.2 zero_le_one) (σ.symm i)
      simpa [γ] using this
    · simpa [Reference.transport, Reference.along, h₀, h₁] using k
  | cons a l ih =>
    intro p hl
    have ht := hl.tail hL
    set q := L.midCut a l
    have hS := hl.isSlab ht (hl.lt_midCut hL)
    have hp : p ∈ Ico (-1 : ℝ) 1 := ⟨hl.neg_one_le, hl.lt_one⟩
    have hq : q ∈ Ico (-1 : ℝ) 1 := ⟨ht.neg_one_le, ht.lt_one⟩
    obtain ⟨x, k₀, k₁, he, hk⟩ := h.eventAt_eq a
    have key : ∀ E : S.NodeEvent, L.eventAt a = E →
        Function.Bijective (Sum.elim (fun k : L.Crossing (L.height a) => strand k.1)
            fun j => strand (E.below j)) ∧
          (∀ z, Cluster.belowEnd (L.crossingEnd (L.height a)) E.event z =
            e (Sum.elim (fun k => strand k.1) (fun j => strand (E.below j)) z)) ∧
          (∀ z, L.belowPath a E 0 p z = h.levelOn hp hl.height_ne
            (Sum.elim (fun k => strand k.1) (fun j => strand (E.below j)) z)) ∧
          ∀ z, L.abovePath a E 0 q z = h.levelOn hq ht.height_ne
            (Sum.elim (fun k => strand k.1) (fun j => strand (E.above j)) z) := by
      rintro _ rfl
      have hb : ∀ z, strand (belowEquiv hL hS z).1 =
          Sum.elim (fun k => strand k.1) (fun j => strand ((L.eventAt a).below j)) z := by
        rintro (k | j) <;> rw [coe_belowEquiv] <;> rfl
      have ha : ∀ z, strand (aboveEquiv hL hS ht.lt_one z).1 =
          Sum.elim (fun k => strand k.1) (fun j => strand ((L.eventAt a).above j)) z := by
        rintro (k | j) <;> rw [coe_aboveEquiv] <;> rfl
      refine ⟨?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
      · rw [show (Sum.elim _ _ : _ → ι) = _ from (funext hb).symm]
        exact (h.bijective p hp hl.height_ne).comp (belowEquiv hL hS).bijective
      · rw [← acrossEnd_belowEquiv hL hS z, acrossEnd, h.segmentEnd_eq, hb]
      · rw [belowPath_start hL hS (by linarith [hS.lt_height]) z, ← hb, levelOn]
        exact congrArg _ ((Equiv.ofBijective_symm_apply_apply _ _ _).symm)
      · rw [abovePath_end hL hS ht.lt_one (by linarith [hS.height_lt]) z, ← ha, levelOn]
        exact congrArg _ ((Equiv.ofBijective_symm_apply_apply _ _ _).symm)
    obtain ⟨hbij, hends, hB, hA⟩ := key _ he
    set τ := (Equiv.ofBijective _ hbij).symm
    have hτ : ∀ i, Sum.elim (fun k : L.Crossing (L.height a) => strand k.1) (fun _ => strand k₀)
        (τ i) = i := fun i => (Equiv.ofBijective _ hbij).apply_symm_apply i
    have hB' : (fun i => L.belowPath a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0 p (τ i)) =
        h.levelOn hp hl.height_ne := funext fun i => by rw [hB, hτ]
    have hA' : (fun i => L.abovePath a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0 q (τ i)) =
        h.levelOn hq ht.height_ne := funext fun i => by
      refine (hA (τ i)).trans (congrArg _ (Eq.trans ?_ (hτ i)))
      rcases τ i with k | j
      exacts [rfl, hk.symm]
    have slab := hL.wordIsotopic_slabWord_follows hs hS he τ
      (fun i => by rw [hends, hτ]) (fun s _ => R.convex_near s) (fun s _ => R.isLevel_near s)
      R.continuous_level.continuousOn (fun s _ => R.level_mem s) (fun s hm => ?_) fun s hm => ?_
    · simp only [hB', hA', ← h.endsAt_eq hL hp hl.height_ne, ← h.endsAt_eq hL hq ht.height_ne]
        at slab
      have along : WordIsotopic (Coupon := Coupon) (levelEnds e (R.level p))
          (levelEnds e (R.level q)) (levelWord e R.level p q) (R.along e p q) :=
        R.wordIsotopic_levelWord_level (hS.lt_height.trans hS.height_lt) (φ := fun s => s)
          continuousOn_id
      have mp := h.levelOn_mem hF hp hl.height_ne
      have mq := h.levelOn_mem hF hq ht.height_ne
      have k := (((along.appendRight (isPath_lineMap (R.convex_near q) (R.isLevel_near q)
        (R.level_mem q) mq)).appendLeft (isPath_lineMap (R.convex_near p) (R.isLevel_near p) mp
          (R.level_mem p))).cast (h.endsAt_eq hL hp hl.height_ne).symm
            (h.endsAt_eq hL hq ht.height_ne).symm)
      obtain ⟨hz, ih⟩ := ih q ht
      have htop : levelEnds e xt = levelEnds S.top L.top := by
        have pT := R.isPath_transport (Coupon := Coupon) (e := e) mq hz
        rw [← h.endsAt_eq hL hq ht.height_ne] at pT
        exact pT.tgt_unique ih.isPath_right
      have k₂ := (slab.trans k).appendRight (ht.isPath_wordFrom hL)
      have k₃ := ih.appendLeft ((slab.trans k).isPath_right)
      rw [wordFrom_cons]
      refine ⟨hz, k₂.trans (k₃.trans ?_)⟩
      simpa [Reference.transport, List.append_assoc] using
        (R.wordIsotopic_transport_trans mp mq hz).cast (h.endsAt_eq hL hp hl.height_ne).symm htop
    · have hr : ∀ E : S.NodeEvent, L.eventAt a = E → ∀ j, L.Reaches (E.below j) s := by
        rintro _ rfl j
        exact hS.reaches_below hL j hm
      set f := fun i => Sum.elim (fun k : L.Crossing (L.height a) => k.1) (fun _ => k₀) (τ i)
      have := hF s f (fun i => (congrFun (Sum.comp_elim strand
        (fun k : L.Crossing (L.height a) => k.1) fun _ => k₀) (τ i)).trans (hτ i)) fun i => by
          rcases hz : τ i with k | j <;> simp only [f, hz]
          exacts [hS.reaches_crossing k ⟨hm.1, hm.2.trans hS.height_lt.le⟩, hr _ he j]
      convert this using 2 with i
      rcases hz : τ i with k | j <;> simp only [f, hz]
      · rfl
      · simp [belowPath, min_eq_left hm.2]
    · have hr : ∀ E : S.NodeEvent, L.eventAt a = E → ∀ j, L.Reaches (E.above j) s := by
        rintro _ rfl j
        exact hS.reaches_above hL j hm
      set f := fun i => Sum.elim (fun k : L.Crossing (L.height a) => k.1) (fun _ => k₁) (τ i)
      have := hF s f (fun i => (congrFun (Sum.comp_elim strand
        (fun k : L.Crossing (L.height a) => k.1) fun _ => k₁) (τ i)).trans
            (Eq.trans (by rcases τ i with k | j; exacts [rfl, hk.symm])
          (hτ i))) fun i => by
          rcases hz : τ i with k | j <;> simp only [f, hz]
          exacts [hS.reaches_crossing k ⟨hS.lt_height.le.trans hm.1, hm.2⟩, hr _ he j]
      convert this using 2 with i
      rcases hz : τ i with k | j <;> simp only [f, hz]
      · rfl
      · simp [abovePath, max_eq_left hm.1]
        rfl

include h in
/-- The word of a regular layout of monotone strands with the ends of the family at the bottom
and at the top is the word of the family. -/
theorem IsMonotone.wordIsotopic_word (hs : L.HasSlopes) (hR : L.IsRegular)
    (hxb : ∀ k, L.Reaches k (-1) → L.levelPoint k (-1) (-1) = R.level (-1) (strand k))
    (hxt : ∀ k, L.Reaches k 1 → L.levelPoint k 1 1 = R.level 1 (strand k)) :
    levelEnds e (R.level (-1)) = levelEnds S.bottom L.bottom ∧
    levelEnds e (R.level 1) = levelEnds S.top L.top ∧
    WordIsotopic (levelEnds S.bottom L.bottom) (levelEnds S.top L.top) L.word
      (levelWord e R.level (-1) 1) := by
  have hst := hL.isStart_eventOrder hR
  have k := (h.wordIsotopic_wordFrom hF hL hs hxt L.eventOrder (-1) hst).2
  have hp : (-1 : ℝ) ∈ Ico (-1) 1 := ⟨hst.neg_one_le, hst.lt_one⟩
  have h₀ : h.levelOn hp hst.height_ne = R.level (-1) := funext fun i => by
    refine (hxb _ (reaches_across _)).trans (congrArg _ ?_)
    exact (Equiv.ofBijective _ (h.bijective _ hp hst.height_ne)).apply_symm_apply i
  rw [h₀] at k
  have hb : L.endsAt (-1) = levelEnds e (R.level (-1)) := by
    rw [h.endsAt_eq hL hp hst.height_ne, h₀]
  have ht : levelEnds S.top L.top = levelEnds e (R.level 1) := (k.isPath_right).tgt_unique
    (hb ▸ R.isPath_transport (Coupon := Coupon) (R.level_mem _) (R.level_mem _))
  replace k := k.cast hb ht
  have const : ∀ θ, WordIsotopic (Coupon := Coupon) (levelEnds e (R.level θ))
      (levelEnds e (R.level θ))
      (levelWord e (fun u : ℝ => lineMap (R.level θ) (R.level θ) u) 0 1) [] := fun θ => by
    simpa using wordIsotopic_nil_of_const (isLevelWord_levelWord (Coupon := Coupon) (e := e)
      (zero_le_one (α := ℝ)) (γ := fun u : ℝ => lineMap (R.level θ) (R.level θ) u)
      lineMap_continuous.continuousOn fun u _ => by simpa using R.isLevel_level θ)
      (by simpa using R.isLevel_level θ) fun u _ => by simp
  have pa := R.isPath_along (Coupon := Coupon) (e := e) (-1) 1
  refine ⟨hb.symm.trans hL.endsAt_neg_one, ht.symm,
    ((k.trans ((const _).append ((WordIsotopic.refl pa).append (const _)))).trans ?_).cast
      (hb.symm.trans hL.endsAt_neg_one) ht.symm⟩
  simpa using (R.wordIsotopic_levelWord_level (Coupon := Coupon) (e := e)
    (p := -1) (q := 1) (by norm_num) (φ := fun s => s) continuousOn_id).symm

end Layout

end Canon.Skein.RibbonLevel

end
