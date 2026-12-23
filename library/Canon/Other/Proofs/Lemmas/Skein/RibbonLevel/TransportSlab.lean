import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CutFamily
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PassSlab
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Transport
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnedCluster

/-!
# Slabs along a reference family

A layout follows a reference family over an interval of heights when its segments there fall into
strands, one of each at every free height, whose levels stay in the convex sets of the family. A
slab with a passing vertex then has the word of the transport between its two ends, and the slab
of an event round which the family turns commutes with the transports along whole turns.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.IsFollowing`: the layout follows the family.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsFollowing.wordIsotopic_slabWord_pass`
* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.wordIsotopic_slabWord_turned`
-/

noncomputable section

open Set AffineMap

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon} {ι : Type w}

namespace Layout

/-- Between the heights `lo` and `hi` the layout follows the family: its segments there fall
into the strands of the family, one to each at a free height, and their levels lie in its convex
sets. -/
structure IsFollowing (L : Layout S) (R : Reference ι) (e : ι → TangleEnd κ)
    (strand : Fin S.numSegments → Option ι) (φ : ℝ → ℝ) (lo hi : ℝ) : Prop where
  continuousOn_time : ContinuousOn φ (Icc lo hi)
  isSome : ∀ c ∈ Icc lo hi, (∀ a, L.height a ≠ c) → ∀ k : L.Across c, (strand k.1).isSome
  existsUnique : ∀ c ∈ Icc lo hi, (∀ a, L.height a ≠ c) →
    ∀ i, ∃! k : L.Across c, strand k.1 = some i
  strand_end : ∀ c ∈ Icc lo hi, (∀ a, L.height a ≠ c) →
    ∀ (k : L.Across c) i, strand k.1 = some i → e i = L.segmentEnd k.1
  mem_near : ∀ s ∈ Icc lo hi, ∀ f : ι → Fin S.numSegments,
    (∀ i, L.Reaches (f i) s ∧ strand (f i) = some i) →
      (fun i => L.levelPoint (f i) s s) ∈ R.near (φ s)

variable {L : Layout S} {R : Reference ι} {e : ι → TangleEnd κ}
  {strand : Fin S.numSegments → Option ι} {φ : ℝ → ℝ} {lo hi c : ℝ}
  (hF : L.IsFollowing R e strand φ lo hi)

/-- The segments above a free height, named by their strands. -/
def IsFollowing.segmentOf (hc : c ∈ Icc lo hi) (hfree : ∀ a, L.height a ≠ c) : ι ≃ L.Across c where
  toFun i := (hF.existsUnique c hc hfree i).choose
  invFun k := (strand k.1).get (hF.isSome c hc hfree k)
  left_inv i := Option.some.inj <| (Option.some_get _).trans
    (hF.existsUnique c hc hfree i).choose_spec.1
  right_inv k := ((hF.existsUnique c hc hfree _).choose_spec.2 k (Option.some_get _).symm).symm

include hF

theorem IsFollowing.strand_segmentOf (hc : c ∈ Icc lo hi) (hfree : ∀ a, L.height a ≠ c) (i : ι) :
    strand (hF.segmentOf hc hfree i).1 = some i :=
  (hF.existsUnique c hc hfree i).choose_spec.1

theorem IsFollowing.segmentOf_eq (hc : c ∈ Icc lo hi) (hfree : ∀ a, L.height a ≠ c)
    {k : L.Across c} {i : ι} (h : strand k.1 = some i) : hF.segmentOf hc hfree i = k :=
  ((hF.existsUnique c hc hfree i).choose_spec.2 k h).symm

/-- The level above a free height is near the family. -/
theorem IsFollowing.segmentOf_mem (hc : c ∈ Icc lo hi)
    (hfree : ∀ a, L.height a ≠ c) :
    (fun i => L.acrossLevel c (hF.segmentOf hc hfree i)) ∈ R.near (φ c) :=
  hF.mem_near c hc (fun i => (hF.segmentOf hc hfree i).1) fun i =>
    ⟨reaches_across _, hF.strand_segmentOf hc hfree i⟩

variable [Fintype ι]

/-- The ends of the level above a free height are those of its strands. -/
theorem IsFollowing.endsAt_eq (hL : L.IsAdmissible) (hc : c ∈ Icc lo hi)
    (hfree : ∀ a, L.height a ≠ c) :
    L.endsAt c = levelEnds e fun i => L.acrossLevel c (hF.segmentOf hc hfree i) := by
  rw [endsAt, ← levelEnds_comp (L.acrossEnd c) (hF.segmentOf hc hfree)
    (hL.isLevel_acrossLevel hfree)]
  congr 1
  funext i
  exact (hF.strand_end c hc hfree _ i (hF.strand_segmentOf hc hfree i)).symm

variable {a : S.EventNode} {p q : ℝ} {x : TangleEnd κ} {k₀ k₁ : Fin S.numSegments}

/-- A slab with a passing vertex has the word of the transport between its two ends. -/
theorem IsFollowing.wordIsotopic_slabWord_pass (hL : L.IsAdmissible) (hs : L.HasSlopes)
    (hS : L.IsSlab a p q) (hq : q < 1) (hp' : p ∈ Icc lo hi) (hq' : q ∈ Icc lo hi)
    (hfp : ∀ b, L.height b ≠ p) (hfq : ∀ b, L.height b ≠ q)
    (he : L.eventAt a = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩) :
    WordIsotopic (L.endsAt p) (L.endsAt q) (L.slabWord p q a)
      (R.transport e (fun i => L.acrossLevel p (hF.segmentOf hp' hfp i))
        (fun i => L.acrossLevel q (hF.segmentOf hq' hfq i)) (φ p) (φ q)) := by
  set h := L.height a with hh
  have hph : p < h := hS.lt_height
  have hhq : h < q := hS.height_lt
  obtain ⟨below, hbelow⟩ : ∃ ρ : L.Crossing h ⊕ Fin (Event.pass (Coupon := Coupon) x).src.length ≃
      L.Across p, ∀ i, (ρ i).1 = Sum.elim Subtype.val (fun _ => k₀) i := by
    have key : ∀ E, L.eventAt a = E → ∃ ρ : L.Crossing h ⊕ Fin E.event.src.length ≃ L.Across p,
        ∀ i, (ρ i).1 = Sum.elim Subtype.val E.below i := by
      rintro E rfl
      exact ⟨belowEquiv hL hS, coe_belowEquiv hL hS⟩
    exact key _ he
  obtain ⟨above, habove⟩ : ∃ ρ : L.Crossing h ⊕ Fin (Event.pass (Coupon := Coupon) x).tgt.length ≃
      L.Across q, ∀ i, (ρ i).1 = Sum.elim Subtype.val (fun _ => k₁) i := by
    have key : ∀ E, L.eventAt a = E → ∃ ρ : L.Crossing h ⊕ Fin E.event.tgt.length ≃ L.Across q,
        ∀ i, (ρ i).1 = Sum.elim Subtype.val E.above i := by
      rintro E rfl
      exact ⟨aboveEquiv hL hS hq, coe_aboveEquiv hL hS hq⟩
    exact key _ he
  set τ := (hF.segmentOf hp' hfp).trans below.symm with hτdef
  have hτ : ∀ i, Sum.elim Subtype.val (fun _ => k₀) (τ i) = (hF.segmentOf hp' hfp i).1 :=
    fun i => by rw [← hbelow]; simp [hτdef]
  have strand_τ : ∀ i, strand (Sum.elim Subtype.val (fun _ => k₀) (τ i)) = some i := fun i => by
    rw [hτ, hF.strand_segmentOf]
  -- above the vertex the leg continues the strand of the leg below
  have strand_above : ∀ i, strand (Sum.elim Subtype.val (fun _ => k₁) (τ i)) = some i := by
    intro i
    rcases hτi : τ i with k | j
    · simpa [hτi] using strand_τ i
    · obtain ⟨k | j', hk⟩ := above.surjective (hF.segmentOf hq' hfq i)
      · have e1 : hF.segmentOf hp' hfp i = below (.inl k) := by
          have e2 := hF.strand_segmentOf hq' hfq i
          rw [← hk, habove] at e2
          refine hF.segmentOf_eq hp' hfp ?_
          rw [hbelow]
          exact e2
        have e3 : τ i = .inl k := by simp [hτdef, e1]
        simp [hτi] at e3
      · have e2 := hF.strand_segmentOf hq' hfq i
        rw [← hk, habove] at e2
        simpa using e2
  have sub : Icc p q ⊆ Icc lo hi := Icc_subset_Icc hp'.1 hq'.2
  have reach₀ : ∀ s ∈ Icc p h, L.Reaches k₀ s := fun s hm => by
    have := fun j => hS.reaches_below hL j hm
    rw [he] at this
    exact this ⟨0, Nat.one_pos⟩
  have reach₁ : ∀ s ∈ Icc h q, L.Reaches k₁ s := fun s hm => by
    have := fun j => hS.reaches_above hL j hm
    rw [he] at this
    exact this ⟨0, Nat.one_pos⟩
  have reachC : ∀ s ∈ Icc p q, ∀ k : L.Crossing h, L.Reaches k.1 s := fun s hm k =>
    hS.reaches_crossing k hm
  have eB : ∀ s ∈ Icc p h, (fun i => L.belowPath a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0 s (τ i)) =
      fun i => L.levelPoint (Sum.elim Subtype.val (fun _ => k₀) (τ i)) s s := fun s hm => by
    funext i
    rcases τ i with k | j
    · rfl
    · simp [belowPath, ← hh, min_eq_left hm.2]
  have eA : ∀ s ∈ Icc h q, (fun i => L.abovePath a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0 s (τ i)) =
      fun i => L.levelPoint (Sum.elim Subtype.val (fun _ => k₁) (τ i)) s s := fun s hm => by
    funext i
    rcases τ i with k | j
    · rfl
    · simp [abovePath, ← hh, max_eq_left hm.1]
      rfl
  have main := hL.wordIsotopic_slabWord_follows hs hS he τ (e := e) (fun i => ?_)
    (U := fun s => R.near (φ s)) (fun s _ => R.convex_near _) (fun s _ => R.isLevel_near _)
    (Γ := fun s => R.level (φ s))
    (R.continuous_level.comp_continuousOn (hF.continuousOn_time.mono sub))
    (fun s _ => R.level_mem _) ?_ ?_
  · have ep : (fun i => L.belowPath a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0 p (τ i)) =
        fun i => L.acrossLevel p (hF.segmentOf hp' hfp i) := by
      rw [eB p ⟨le_rfl, hph.le⟩]
      funext i
      rw [hτ]
      rfl
    have eq : (fun i => L.abovePath a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0 q (τ i)) =
        fun i => L.acrossLevel q (hF.segmentOf hq' hfq i) := by
      rw [eA q ⟨hhq.le, le_rfl⟩]
      funext i
      have e1 : strand (above (τ i)).1 = some i :=
        (congrArg strand (habove (τ i))).trans (strand_above i)
      rw [hF.segmentOf_eq hq' hfq e1]
      exact congrArg (fun k => L.levelPoint k q q) (habove (τ i)).symm
    simp only [ep, eq] at main
    rw [hF.endsAt_eq hL hp' hfp, hF.endsAt_eq hL hq' hfq]
    refine main.trans ?_
    have mid := R.wordIsotopic_levelWord_level (Coupon := Coupon) (e := e) (hph.trans hhq)
      (hF.continuousOn_time.mono sub)
    exact (mid.appendRight (isPath_lineMap (R.convex_near _) (R.isLevel_near _) (R.level_mem _)
      (hF.segmentOf_mem hq' hfq))).appendLeft
        (isPath_lineMap (R.convex_near _) (R.isLevel_near _) (hF.segmentOf_mem hp' hfp)
          (R.level_mem _))
  · have := hF.strand_end p hp' hfp (hF.segmentOf hp' hfp i) i (hF.strand_segmentOf hp' hfp i)
    rw [this, ← hτ]
    rcases τ i with k | j
    · rfl
    · have := fun j => hL.segmentEnd_below a j
      rw [he] at this
      exact (this j).symm
  · intro s hm
    rw [eB s hm]
    refine hF.mem_near s (sub ⟨hm.1, hm.2.trans hhq.le⟩) _ fun i => ⟨?_, strand_τ i⟩
    rcases τ i with k | j
    exacts [reachC s ⟨hm.1, hm.2.trans hhq.le⟩ k, reach₀ s hm]
  · intro s hm
    rw [eA s hm]
    refine hF.mem_near s (sub ⟨hph.le.trans hm.1, hm.2⟩) _ fun i => ⟨?_, strand_above i⟩
    rcases τ i with k | j
    exacts [reachC s ⟨hph.le.trans hm.1, hm.2⟩ k, reach₁ s hm]

omit hF

section Turned

variable (L a p q)

/-- The cut of the legs in the word of a slab. -/
abbrev slabCut : ℝ := Classical.epsilon (L.IsSlabSize a (L.eventAt a) p q)

/-- The cluster in the word of a slab. -/
abbrev slabCluster : Cluster (L.eventAt a).event (L.Crossing (L.height a)) :=
  L.clusterAt a (L.eventAt a) (L.slabCut a p q)

variable {L a p q}

/-- The slab of an event commutes with words that its paths turn into whole turns of two families
round it. -/
theorem IsAdmissible.wordIsotopic_slabWord_turned (hL : L.IsAdmissible)
    (hS : L.IsSlab a p q) (m : ℤ)
    (R : Reference (L.Crossing (L.height a) ⊕ Fin (L.eventAt a).event.src.length))
    (R' : Reference (L.Crossing (L.height a) ⊕ Fin (L.eventAt a).event.tgt.length))
    (hR : ∀ θ, R.level θ = ((L.slabCluster a p q).turn θ).belowLevel)
    (hR' : ∀ θ, R'.level θ = ((L.slabCluster a p q).turn θ).aboveLevel)
    {t t' : List (Slice κ Coupon)} :
    let b := Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event
    let b' := Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event
    let B := L.belowPath a (L.eventAt a) (L.slabCut a p q)
    let A := L.abovePath a (L.eventAt a) (L.slabCut a p q)
    WordIsotopic (levelEnds b (B p)) (levelEnds b (R.level m))
        (t ++ levelWord b B p (L.height a)) (levelWord b B p (L.height a) ++ R.along b 0 m) →
      WordIsotopic (levelEnds b' (R'.level 0)) (levelEnds b' (A q))
        (levelWord b' A (L.height a) q ++ t') (R'.along b' 0 m ++ levelWord b' A (L.height a) q) →
      WordIsotopic (levelEnds b (B p)) (levelEnds b' (A q))
        (L.slabWord p q a ++ t') (t ++ L.slabWord p q a) := by
  intro b b' B A ht ht'
  have hδ := (Classical.epsilon_spec (hL.exists_isSlabSize hS)).2 (L.slabCut a p q)
    ⟨(Classical.epsilon_spec (hL.exists_isSlabSize hS)).1, le_rfl⟩
  have hw : (L.slabCluster a p q).IsWord (L.crossingEnd (L.height a))
      ((L.slabCluster a p q).word (L.crossingEnd (L.height a))) :=
    Classical.epsilon_spec hδ.isValid.exists_isWord
  set v := (L.slabCluster a p q).word (L.crossingEnd (L.height a))
  have e₀ : R.level 0 = (L.slabCluster a p q).belowLevel ∧
      R'.level 0 = (L.slabCluster a p q).aboveLevel :=
    ⟨(hR 0).trans (congrArg _ (Cluster.turn_zero _)),
      (hR' 0).trans (congrArg _ (Cluster.turn_zero _))⟩
  have et : (L.slabCluster a p q).turn (m : ℝ) = L.slabCluster a p q := by
    simpa using (L.slabCluster a p q).periodic_turn.int_mul_eq m
  have em : R.level m = R.level 0 ∧ R'.level m = R'.level 0 :=
    ⟨(hR _).trans ((congrArg _ et).trans e₀.1.symm),
      (hR' _).trans ((congrArg _ et).trans e₀.2.symm)⟩
  have key : WordIsotopic (levelEnds b (R.level 0)) (levelEnds b' (R'.level m))
      (v ++ R'.along b' 0 m) (R.along b 0 m ++ v) := by
    refine R.wordIsotopic_turned R' (by rw [e₀.1, e₀.2]; exact hw.isPath) ?_
    have turn := hw.wordIsotopic_turn m
    rw [em.1, em.2, e₀.1, e₀.2]
    convert turn using 4
    · exact levelWord_congr fun u _ => by
        rw [hR, lineMap_apply_module]
        ring_nf
    · exact levelWord_congr fun u _ => by
        rw [hR', lineMap_apply_module]
        ring_nf
  have eB : B (L.height a) = R.level 0 := by
    rw [e₀.1]
    exact (clusterAt_belowLevel hδ.pos.le).symm
  have eA : A (L.height a) = R'.level 0 := by
    rw [e₀.2]
    exact (clusterAt_aboveLevel hδ.pos.le).symm
  have pB := isPath_levelWord (Coupon := Coupon) (e := b) hS.lt_height.le
    (continuous_belowPath fun j => (L.exists_end_below a j).elim
      fun k hk => hS.isSloped hL _ k hk).continuousOn hδ.isLevel_below
  have pA := isPath_levelWord (Coupon := Coupon) (e := b') hS.height_lt.le
    (continuous_abovePath fun j => (L.exists_end_above a j).elim
      fun k hk => hS.isSloped hL _ k hk).continuousOn hδ.isLevel_above
  have pv : IsPath (levelEnds b (R.level 0)) v (levelEnds b' (R'.level 0)) := by
    rw [e₀.1, e₀.2]; exact hw.isPath
  change IsPath (levelEnds b (B p)) _ (levelEnds b (B (L.height a))) at pB
  change IsPath (levelEnds b' (A (L.height a))) _ (levelEnds b' (A q)) at pA
  rw [eB] at pB
  rw [eA] at pA
  have k₁ := (ht'.appendLeft pv).appendLeft pB
  rw [em.2] at key
  have k₂ := (key.appendRight pA).appendLeft pB
  rw [em.1] at ht
  have k₃ := ht.symm.appendRight (pv.append pA)
  have e : L.slabWord p q a = levelWord b B p (L.height a) ++
      (v ++ levelWord b' A (L.height a) q) := by
    rw [slabWord, cutWord, List.append_assoc]
  rw [e]
  simp only [List.append_assoc] at k₁ k₂ k₃ ⊢
  exact (k₁.trans k₂).trans k₃

end Turned

end Layout

end Canon.Skein.RibbonLevel

end
