import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CutFamily
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnCluster
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventWord

/-!
# Slabs deformed through plans of levels

A plan gives a place and a framing to every segment at every pair of heights, as a layout does,
but need not come from one. A slab slides along a family of plans that keep its strands apart and
its legs shaped, up to the paths of levels at its two sides. A plan in the position of a drawing
has the drawn slice of its event as word.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.LevelPlan`, `Canon.Skein.RibbonLevel.Layout.planWord`: plans
  and the word of a slab read on one.
* `Canon.Skein.RibbonLevel.Layout.IsSlabPlan`: plans fit for a slab.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.eventually_wordIsotopic_slabWord_plan`
* `Canon.Skein.RibbonLevel.Layout.IsDrawnPlan.eventually_wordIsotopic_planWord`
* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.wordIsotopic_slabWord_drawn`: a slab slid to a
  drawing is its padded slice, up to the levels at its two sides.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

/-- A place and a framing for every segment at a height for each. -/
abbrev LevelPlan (S : Shape κ Coupon) : Type :=
  Fin S.numSegments → ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ)

variable (L : Layout S) (a : S.EventNode) (P : LevelPlan S) (c : ℝ × ℝ)

/-- The cluster of an event read on a plan, its legs cut a distance `δ` from it in height. -/
def planCluster (δ : ℝ) : Cluster (L.eventAt a).event (L.Crossing (L.height a)) :=
  (fun k => P k.1 (L.height a) (L.height a), c,
    fun j => ((P ((L.eventAt a).below j) (L.height a - δ) (L.height a)).1 - c,
      (P ((L.eventAt a).below j) (L.height a - δ) (L.height a)).2),
    fun j => ((P ((L.eventAt a).above j) (L.height a + δ) (L.height a)).1 - c,
      (P ((L.eventAt a).above j) (L.height a + δ) (L.height a)).2))

/-- The path of levels up to an event read on a plan. -/
def planBelow (δ s : ℝ) :
    Level (L.Crossing (L.height a) ⊕ Fin (L.eventAt a).event.src.length) :=
  Sum.elim (fun k => P k.1 s s)
    fun j => P ((L.eventAt a).below j) (min s (L.height a - δ)) s

/-- The path of levels from an event on read on a plan. -/
def planAbove (δ s : ℝ) :
    Level (L.Crossing (L.height a) ⊕ Fin (L.eventAt a).event.tgt.length) :=
  Sum.elim (fun k => P k.1 s s)
    fun j => P ((L.eventAt a).above j) (max s (L.height a + δ)) s

/-- The word of a slab read on a plan. -/
def planWord (p q δ : ℝ) : List (Slice κ Coupon) :=
  levelWord (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
      (fun u => L.planBelow a P δ (p + u * (L.height a - p))) 0 1 ++
    (L.planCluster a P c δ).word (L.crossingEnd (L.height a)) ++
    levelWord (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
      (fun u => L.planAbove a P δ (L.height a + u * (q - L.height a))) 0 1

/-- The plan keeps the strands of the slab apart, brings the legs to `c` and shapes them. -/
structure IsSlabPlan (p q : ℝ) : Prop where
  isLevel_others : ∀ s ∈ Icc p q, IsLevel fun k : L.Crossing (L.height a) => P k.1 s s
  ne_centre : ∀ k : L.Crossing (L.height a), (P k.1 (L.height a) (L.height a)).1 ≠ c
  below_centre : ∀ j, (P ((L.eventAt a).below j) (L.height a) (L.height a)).1 = c
  above_centre : ∀ j, (P ((L.eventAt a).above j) (L.height a) (L.height a)).1 = c
  below_ne : ∀ (k : L.Crossing (L.height a)) j, ∀ s ∈ Icc p (L.height a),
    ∀ u ∈ Icc p (L.height a), (P k.1 s s).1 ≠ (P ((L.eventAt a).below j) u s).1
  above_ne : ∀ (k : L.Crossing (L.height a)) j, ∀ s ∈ Icc (L.height a) q,
    ∀ u ∈ Icc (L.height a) q, (P k.1 s s).1 ≠ (P ((L.eventAt a).above j) u s).1
  isLevel_below : ∀ u ∈ Ico p (L.height a), ∀ s ∈ Icc p (L.height a),
    IsLevel fun j => P ((L.eventAt a).below j) u s
  isLevel_above : ∀ u ∈ Ioc (L.height a) q, ∀ s ∈ Icc (L.height a) q,
    IsLevel fun j => P ((L.eventAt a).above j) u s
  shaped : ∀ δ, 0 < δ → δ < L.height a - p → δ < q - L.height a →
    (L.eventAt a).event.IsShaped (L.planCluster a P c δ).below (L.planCluster a P c δ).above

variable {L a}

section Family

variable {P : ℝ → LevelPlan S} {c : ℝ → ℝ × ℝ} {p q : ℝ}
  (hP : ∀ k, Continuous fun x : ℝ × ℝ × ℝ => P x.1 k x.2.1 x.2.2) (hc : Continuous c)
  (hS : L.IsSlab a p q) (hplan : ∀ r, L.IsSlabPlan a (P r) (c r) p q)
include hP hc hS hplan

/-- For a small cut a family of plans gives valid clusters and paths of levels. -/
theorem eventually_isValid_planCluster :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, (L.planCluster a (P r) (c r) δ).IsValid ∧
      (∀ s ∈ Icc p (L.height a), IsLevel (L.planBelow a (P r) δ s)) ∧
      ∀ s ∈ Icc (L.height a) q, IsLevel (L.planAbove a (P r) δ s) := by
  set h := L.height a with hh
  have near : ∀ (k : L.Crossing h) (k' : Fin S.numSegments) (σ : ℝ),
      (∀ r, (P r k' h h).1 = c r) → ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1,
        4 * ‖(P r k' (h + σ * δ) h).1 - c r‖ < ‖(P r k.1 h h).1 - c r‖ := fun k k' σ hk => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r _ => ?_
    have hl : Continuous fun x : ℝ × ℝ => 4 * ‖(P x.2 k' (h + σ * x.1) h).1 - c x.2‖ :=
      continuous_const.mul (((hP k').comp (continuous_snd.prodMk
        ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
          continuous_const))).fst.sub (hc.comp continuous_snd)).norm
    have hr : Continuous fun x : ℝ × ℝ => ‖(P x.2 k.1 h h).1 - c x.2‖ :=
      (((hP k.1).comp (continuous_snd.prodMk (continuous_const.prodMk
        continuous_const))).fst.sub (hc.comp continuous_snd)).norm
    refine (isOpen_lt hl hr).mem_nhds (x := ((0 : ℝ), r)) ?_
    simpa [hk r, sub_ne_zero, ← hh] using (hplan r).ne_centre k
  have nb : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (k : L.Crossing h) j, ∀ r ∈ Icc (0 : ℝ) 1,
      4 * ‖(P r ((L.eventAt a).below j) (h + -1 * δ) h).1 - c r‖ < ‖(P r k.1 h h).1 - c r‖ :=
    eventually_all.2 fun k => eventually_all.2 fun j =>
      near k _ _ fun r => (hplan r).below_centre j
  have na : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (k : L.Crossing h) j, ∀ r ∈ Icc (0 : ℝ) 1,
      4 * ‖(P r ((L.eventAt a).above j) (h + 1 * δ) h).1 - c r‖ < ‖(P r k.1 h h).1 - c r‖ :=
    eventually_all.2 fun k => eventually_all.2 fun j =>
      near k _ _ fun r => (hplan r).above_centre j
  filter_upwards [mem_nhdsWithin_of_mem_nhds nb, mem_nhdsWithin_of_mem_nhds na,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hS.lt_height)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hS.height_lt))]
    with δ hb ha hδ hp hq r hr
  simp only [mem_Ioi, mem_Iio] at hδ hp hq
  have H := hplan r
  refine ⟨⟨H.isLevel_others h ⟨hS.lt_height.le, hS.height_lt.le⟩, H.ne_centre,
    fun k j => ?_, fun k j => ?_, H.shaped δ hδ hp hq⟩, fun s hs => ⟨?_, ?_⟩,
    fun s hs => ⟨?_, ?_⟩⟩
  · simpa [planCluster, Cluster.below, Cluster.others, Cluster.centre, ← hh, sub_eq_add_neg]
      using hb k j r hr
  · simpa [planCluster, Cluster.above, Cluster.others, Cluster.centre, ← hh] using ha k j r hr
  · have hu : min s (h - δ) ∈ Ico p h :=
      ⟨le_min hs.1 (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
    have ho := H.isLevel_others s ⟨hs.1, hs.2.trans hS.height_lt.le⟩
    rintro (k | i) (k' | j) e <;> simp only [planBelow, Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg Sum.inl (ho.1 e)
    · exact absurd e (H.below_ne k j s hs _ ⟨hu.1, hu.2.le⟩)
    · exact absurd e.symm (H.below_ne k' i s hs _ ⟨hu.1, hu.2.le⟩)
    · exact congrArg Sum.inr ((H.isLevel_below _ hu s hs).1 e)
  · have hu : min s (h - δ) ∈ Ico p h :=
      ⟨le_min hs.1 (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
    rintro (k | j)
    exacts [(H.isLevel_others s ⟨hs.1, hs.2.trans hS.height_lt.le⟩).2 k,
      (H.isLevel_below _ hu s hs).2 j]
  · have hu : max s (h + δ) ∈ Ioc h q :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_le hs.2 (by linarith)⟩
    have ho := H.isLevel_others s ⟨hS.lt_height.le.trans hs.1, hs.2⟩
    rintro (k | i) (k' | j) e <;> simp only [planAbove, Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg Sum.inl (ho.1 e)
    · exact absurd e (H.above_ne k j s hs _ ⟨hu.1.le, hu.2⟩)
    · exact absurd e.symm (H.above_ne k' i s hs _ ⟨hu.1.le, hu.2⟩)
    · exact congrArg Sum.inr ((H.isLevel_above _ hu s hs).1 e)
  · have hu : max s (h + δ) ∈ Ioc h q :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_le hs.2 (by linarith)⟩
    rintro (k | j)
    exacts [(H.isLevel_others s ⟨hS.lt_height.le.trans hs.1, hs.2⟩).2 k,
      (H.isLevel_above _ hu s hs).2 j]

omit hc hS hplan in
private theorem continuous_planBelow (δ : ℝ) :
    Continuous fun x : ℝ × ℝ => L.planBelow a (P x.1) δ x.2 :=
  continuous_pi fun i => by
    rcases i with k | j
    · exact (hP _).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
    · exact (hP _).comp (continuous_fst.prodMk
        ((continuous_snd.min continuous_const).prodMk continuous_snd))

omit hc hS hplan in
private theorem continuous_planAbove (δ : ℝ) :
    Continuous fun x : ℝ × ℝ => L.planAbove a (P x.1) δ x.2 :=
  continuous_pi fun i => by
    rcases i with k | j
    · exact (hP _).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
    · exact (hP _).comp (continuous_fst.prodMk
        ((continuous_snd.max continuous_const).prodMk continuous_snd))

omit hS hplan in
private theorem continuous_planCluster (δ : ℝ) :
    Continuous fun r => L.planCluster a (P r) (c r) δ := by
  have at' : ∀ k x y, Continuous fun r => P r k x y := fun k x y =>
    (hP k).comp (continuous_id.prodMk (continuous_const (y := (x, y))))
  exact (continuous_pi fun k => at' _ _ _).prodMk (hc.prodMk
    ((continuous_pi fun j => ((at' _ _ _).fst.sub hc).prodMk (at' _ _ _).snd).prodMk
      (continuous_pi fun j => ((at' _ _ _).fst.sub hc).prodMk (at' _ _ _).snd)))

/-- A slab slides along a family of plans that starts at its layout, up to the levels at its two
sides. -/
theorem IsAdmissible.eventually_wordIsotopic_slabWord_plan (hL : L.IsAdmissible) (hq : q < 1)
    (hc₀ : c 0 = planeCoords (L.pos (Shape.eventNode a)))
    (hp₀ : ∀ k : L.Across p, P 0 k.1 = L.levelPoint k.1)
    (hq₀ : ∀ k : L.Across q, P 0 k.1 = L.levelPoint k.1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      WordIsotopic (L.endsAt p) (levelEnds (L.acrossEnd q) fun k => P 1 k.1 q q)
        (L.slabWord p q a ++ levelWord (L.acrossEnd q) (fun r k => P r k.1 q q) 0 1)
        (levelWord (L.acrossEnd p) (fun r k => P r k.1 p p) 0 1 ++
          L.planWord a (P 1) (c 1) p q δ) := by
  obtain ⟨δ₀, hδ₀⟩ := hL.exists_isSlabSize hS
  filter_upwards [eventually_isValid_planCluster hP hc hS hplan, Ioo_mem_nhdsGT hδ₀.1]
    with δ hv hδ
  have size : L.IsSlabSize a (L.eventAt a) p q δ :=
    ⟨hδ.1, fun d hd => hδ₀.2 d ⟨hd.1, hd.2.trans hδ.2.le⟩⟩
  have hcut := size.2 δ ⟨hδ.1, le_rfl⟩
  have sloped := hS.isSloped hL
  have r₁ := hcut.wordIsotopic_renamed
    (fun j => (L.exists_end_below a j).elim fun b hb => sloped _ b hb)
    (fun j => (L.exists_end_above a j).elim fun b hb => sloped _ b hb) (Equiv.refl _)
  -- the plan of the layout is that of the slab
  have cr : ∀ k : L.Crossing (L.height a), P 0 k.1 = L.levelPoint k.1 := fun k =>
    (congrArg (P 0) (coe_belowEquiv hL hS (.inl k))).symm.trans
      ((hp₀ _).trans (congrArg L.levelPoint (coe_belowEquiv hL hS (.inl k))))
  have lb : ∀ j, P 0 ((L.eventAt a).below j) = L.levelPoint ((L.eventAt a).below j) := fun j =>
    (congrArg (P 0) (coe_belowEquiv hL hS (.inr j))).symm.trans
      ((hp₀ _).trans (congrArg L.levelPoint (coe_belowEquiv hL hS (.inr j))))
  have la : ∀ j, P 0 ((L.eventAt a).above j) = L.levelPoint ((L.eventAt a).above j) := fun j =>
    (congrArg (P 0) (coe_aboveEquiv hL hS hq (.inr j))).symm.trans
      ((hq₀ _).trans (congrArg L.levelPoint (coe_aboveEquiv hL hS hq (.inr j))))
  have eb : ∀ s, L.planBelow a (P 0) δ s = L.belowPath a (L.eventAt a) δ s :=
    fun s => funext fun i => by
    rcases i with k | j
    · simp [planBelow, belowPath, cr]
    · simp [planBelow, belowPath, lb]
  have ea : ∀ s, L.planAbove a (P 0) δ s = L.abovePath a (L.eventAt a) δ s :=
    fun s => funext fun i => by
    rcases i with k | j
    · simp [planAbove, abovePath, cr]
    · simp [planAbove, abovePath, la]
  have ec : L.planCluster a (P 0) (c 0) δ = L.clusterAt a (L.eventAt a) δ := by
    simp only [planCluster, clusterAt, hc₀, lb, la]
    exact Prod.ext (funext fun k => congrFun (congrFun (cr k) (L.height a)) (L.height a)) rfl
  have er : (L.clusterAt a (L.eventAt a) δ).relabel (Equiv.refl _) =
      L.planCluster a (P 0) (c 0) δ := by
    rw [ec]; rfl
  -- the square
  have hpu : ∀ u ∈ Icc (0 : ℝ) 1, p + u * ((L.height a) - p) ∈ Icc p (L.height a) := fun u hu =>
    ⟨by nlinarith [hu.1, hS.lt_height], by nlinarith [hu.2, hS.lt_height]⟩
  have hqu : ∀ u ∈ Icc (0 : ℝ) 1,
      (L.height a) + u * (q - (L.height a)) ∈ Icc (L.height a) q := fun u hu =>
    ⟨by nlinarith [hu.1, hS.height_lt], by nlinarith [hu.2, hS.height_lt]⟩
  have key := wordIsotopic_event_square (Coupon := Coupon) (e := L.crossingEnd (L.height a))
    (B := fun x => L.planBelow a (P x.1) δ (p + x.2 * ((L.height a) - p)))
    (A := fun x => L.planAbove a (P x.1) δ ((L.height a) + x.2 * (q - (L.height a))))
    (C := fun r => L.planCluster a (P r) (c r) δ)
    ((continuous_planBelow hP δ).comp (continuous_fst.prodMk
      (continuous_const.add (continuous_snd.mul continuous_const)))).continuousOn
    (fun x hx => (hv x.1 hx.1).2.1 _ (hpu _ hx.2))
    ((continuous_planAbove hP δ).comp (continuous_fst.prodMk
      (continuous_const.add (continuous_snd.mul continuous_const)))).continuousOn
    (fun x hx => (hv x.1 hx.1).2.2 _ (hqu _ hx.2))
    (continuous_planCluster hP hc δ).continuousOn (fun r hr => (hv r hr).1)
    (fun r _ => funext fun i => by
      rcases i with k | j
      · simp [planBelow, planCluster, Cluster.belowLevel, Cluster.others]
      · simp [planBelow, planCluster, Cluster.belowLevel, Cluster.below, Cluster.centre,
          hδ.1.le])
    (fun r _ => funext fun i => by
      rcases i with k | j
      · simp [planAbove, planCluster, Cluster.aboveLevel, Cluster.others]
      · simp [planAbove, planCluster, Cluster.aboveLevel, Cluster.above, Cluster.centre,
          hδ.1.le])
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at key
  simp only [er, Equiv.refl_apply, Equiv.sumCongr_refl, ← eb, ← ea] at r₁
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at r₁
  -- the sides, named by the segments across them
  have hph : p ≤ (L.height a) - δ := by linarith [hcut.lt_below]
  have hhq : (L.height a) + δ ≤ q := by linarith [hcut.lt_above]
  have atp : ∀ r i, L.planBelow a (P r) δ p i =
      P r (belowEquiv hL hS i).1 p p := fun r i => by
    rw [coe_belowEquiv]
    rcases i with k | j <;> simp [planBelow, hph]
  have atq : ∀ r i, L.planAbove a (P r) δ q i =
      P r (aboveEquiv hL hS hq i).1 q q := fun r i => by
    rw [coe_aboveEquiv]
    rcases i with k | j <;> simp [planAbove, hhq]
  have levp : ∀ r ∈ Icc (0 : ℝ) 1, IsLevel fun k : L.Across p => P r k.1 p p := fun r hr => by
    have hl := (hv r hr).2.1 p (left_mem_Icc.2 hS.lt_height.le)
    constructor
    · intro x y e
      obtain ⟨i, rfl⟩ := (belowEquiv hL hS).surjective x
      obtain ⟨j, rfl⟩ := (belowEquiv hL hS).surjective y
      simp only [← atp] at e
      exact congrArg _ (hl.1 e)
    · intro x
      obtain ⟨i, rfl⟩ := (belowEquiv hL hS).surjective x
      simp only [← atp]
      exact hl.2 i
  have levq : ∀ r ∈ Icc (0 : ℝ) 1, IsLevel fun k : L.Across q => P r k.1 q q := fun r hr => by
    have hl := (hv r hr).2.2 q (right_mem_Icc.2 hS.height_lt.le)
    constructor
    · intro x y e
      obtain ⟨i, rfl⟩ := (aboveEquiv hL hS hq).surjective x
      obtain ⟨j, rfl⟩ := (aboveEquiv hL hS hq).surjective y
      simp only [← atq] at e
      exact congrArg _ (hl.1 e)
    · intro x
      obtain ⟨i, rfl⟩ := (aboveEquiv hL hS hq).surjective x
      simp only [← atq]
      exact hl.2 i
  have cP : ∀ s, Continuous fun (r : ℝ) (k : L.Across s) => P r k.1 s s := fun s =>
    continuous_pi fun k => (hP k.1).comp (continuous_id.prodMk (continuous_const (y := (s, s))))
  have relp := wordIsotopic_levelWord_relabel (Coupon := Coupon) (L.acrossEnd p)
    (belowEquiv hL hS) zero_le_one (cP p).continuousOn levp
  have relq := wordIsotopic_levelWord_relabel (Coupon := Coupon) (L.acrossEnd q)
    (aboveEquiv hL hS hq) zero_le_one (cP q).continuousOn levq
  simp only [← atp, ← atq, funext (acrossEnd_belowEquiv hL hS),
    funext (acrossEnd_aboveEquiv hL hS hq)] at relp relq
  have o : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ep : ∀ r ∈ Icc (0 : ℝ) 1,
      levelEnds (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
      (L.planBelow a (P r) δ p) = levelEnds (L.acrossEnd p) fun k => P r k.1 p p := fun r hr => by
    rw [← levelEnds_comp _ (belowEquiv hL hS) (levp r hr),
      funext (acrossEnd_belowEquiv hL hS), ← funext (atp r)]
  have eq' : ∀ r ∈ Icc (0 : ℝ) 1,
      levelEnds (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
      (L.planAbove a (P r) δ q) = levelEnds (L.acrossEnd q) fun k => P r k.1 q q := fun r hr => by
    rw [← levelEnds_comp _ (aboveEquiv hL hS hq) (levq r hr),
      funext (acrossEnd_aboveEquiv hL hS hq), ← funext (atq r)]
  have e₀ : L.endsAt p = levelEnds (L.acrossEnd p) fun k => P 0 k.1 p p := by
    rw [endsAt]
    congr 1
    funext k
    simp [acrossLevel, hp₀ k]
  have e₀' : L.endsAt q = levelEnds (L.acrossEnd q) fun k => P 0 k.1 q q := by
    rw [endsAt]
    congr 1
    funext k
    simp [acrossLevel, hq₀ k]
  rw [ep 0 o, eq' 1 i₁] at key
  rw [ep 0 o, eq' 0 o, ← e₀, ← e₀'] at r₁
  rw [← e₀] at key relp
  rw [← e₀'] at relq
  have k₁ := ((hL.wordIsotopic_slabWord hS hq size).trans r₁.symm).append relq.symm
  refine k₁.trans (key.trans (relp.append (.refl ?_)))
  have hb := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
    (γ := fun u => L.planBelow a (P 1) δ (p + u * ((L.height a) - p))) zero_le_one
    ((continuous_planBelow hP δ).comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
    fun u hu => (hv 1 i₁).2.1 _ (hpu u hu)
  have ha := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
    (γ := fun u => L.planAbove a (P 1) δ ((L.height a) + u * (q - (L.height a)))) zero_le_one
    ((continuous_planAbove hP δ).comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
    fun u hu => (hv 1 i₁).2.2 _ (hqu u hu)
  have hm := (hv 1 i₁).1.isPath_word (e := L.crossingEnd (L.height a))
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel, ep 1 i₁, eq' 1 i₁] at hb ha
  have eB : (L.planCluster a (P 1) (c 1) δ).belowLevel = L.planBelow a (P 1) δ (L.height a) :=
    funext fun i => by
      rcases i with k | j
      · simp [planBelow, planCluster, Cluster.belowLevel, Cluster.others]
      · simp [planBelow, planCluster, Cluster.belowLevel, Cluster.below, Cluster.centre,
          hδ.1.le]
  have eA : (L.planCluster a (P 1) (c 1) δ).aboveLevel = L.planAbove a (P 1) δ (L.height a) :=
    funext fun i => by
      rcases i with k | j
      · simp [planAbove, planCluster, Cluster.aboveLevel, Cluster.others]
      · simp [planAbove, planCluster, Cluster.aboveLevel, Cluster.above, Cluster.centre,
          hδ.1.le]
  rw [eB, eA] at hm
  exact (hb.append hm).append ha

end Family

section Drawn

variable (L a)

/-- The plan is in the position of a drawing: the strands keep their order in `x`, the legs their
sides and their order, and the framings point to the side of a drawing. -/
structure IsDrawnPlan (P : LevelPlan S) (c : ℝ × ℝ) (p q : ℝ) : Prop extends
    IsSlabPlan L a P c p q where
  others_x : Function.Injective fun k : L.Crossing (L.height a) =>
    (P k.1 (L.height a) (L.height a)).1.1
  others_lt : ∀ k k' : L.Crossing (L.height a),
    (P k.1 (L.height a) (L.height a)).1.1 < (P k'.1 (L.height a) (L.height a)).1.1 →
      ∀ s ∈ Icc p q, (P k.1 s s).1.1 < (P k'.1 s s).1.1
  centre_x : ∀ k : L.Crossing (L.height a), (P k.1 (L.height a) (L.height a)).1.1 ≠ c.1
  below_side : ∀ (k : L.Crossing (L.height a)) j, ∀ s ∈ Icc p (L.height a),
    ∀ u ∈ Icc p (L.height a),
      ((P k.1 (L.height a) (L.height a)).1.1 < c.1 →
        (P k.1 s s).1.1 < (P ((L.eventAt a).below j) u s).1.1) ∧
      (c.1 < (P k.1 (L.height a) (L.height a)).1.1 →
        (P ((L.eventAt a).below j) u s).1.1 < (P k.1 s s).1.1)
  above_side : ∀ (k : L.Crossing (L.height a)) j, ∀ s ∈ Icc (L.height a) q,
    ∀ u ∈ Icc (L.height a) q,
      ((P k.1 (L.height a) (L.height a)).1.1 < c.1 →
        (P k.1 s s).1.1 < (P ((L.eventAt a).above j) u s).1.1) ∧
      (c.1 < (P k.1 (L.height a) (L.height a)).1.1 →
        (P ((L.eventAt a).above j) u s).1.1 < (P k.1 s s).1.1)
  below_mono : ∀ u ∈ Ico p (L.height a), ∀ s ∈ Icc p (L.height a),
    StrictMono fun j => (P ((L.eventAt a).below j) u s).1.1
  above_mono : ∀ u ∈ Ioc (L.height a) q, ∀ s ∈ Icc (L.height a) q,
    StrictMono fun j => (P ((L.eventAt a).above j) u s).1.1
  others_left : ∀ s ∈ Icc p q,
    IsLeft (L.crossingEnd (L.height a)) fun k : L.Crossing (L.height a) => P k.1 s s
  below_left : ∀ u ∈ Ico p (L.height a), ∀ s ∈ Icc p (L.height a),
    IsLeft (L.eventAt a).event.src.get fun j => P ((L.eventAt a).below j) u s
  above_left : ∀ u ∈ Ioc (L.height a) q, ∀ s ∈ Icc (L.height a) q,
    IsLeft (L.eventAt a).event.tgt.get fun j => P ((L.eventAt a).above j) u s

variable {L a} {P : LevelPlan S} {c : ℝ × ℝ} {p q : ℝ}

/-- A path of levels with a fixed order from left to right has no word. -/
private theorem wordIsotopic_nil_of_rel {ι : Type*} [Fintype ι] {e : ι → TangleEnd κ}
    {γ : ℝ → Level ι} {p q : ℝ} (hpq : p ≤ q) (hγ : ContinuousOn γ (Icc p q))
    (hl : ∀ s ∈ Icc p q, IsLevel (γ s)) (hleft : ∀ s ∈ Icc p q, IsLeft e (γ s))
    (R : ι → ι → Prop) (htot : ∀ i j, i ≠ j → R i j ∨ R j i)
    (hR : ∀ s ∈ Icc p q, ∀ i j, R i j → (γ s i).1.1 < (γ s j).1.1) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ p)) (levelEnds e (γ q)) (levelWord e γ p q)
      [] := by
  have hp := left_mem_Icc.2 hpq
  refine Cluster.wordIsotopic_nil_of_x (r := p) hpq hγ hl hleft (fun s hs i j h => ?_)
    fun i j h => ?_
  · rcases htot i j (fun e => h.ne (by rw [e])) with h' | h'
    · exact hR s hs i j h'
    · exact absurd (hR p hp j i h') h.not_gt
  · by_contra hne
    rcases htot i j hne with h' | h'
    exacts [(hR p hp i j h').ne h, (hR p hp j i h').ne' h]

/-- The word of a slab read on a plan in the position of a drawing is the drawn slice. -/
theorem IsDrawnPlan.eventually_wordIsotopic_planWord (h : L.IsDrawnPlan a P c p q)
    (hP : ∀ k, Continuous fun x : ℝ × ℝ => P k x.1 x.2) (hS : L.IsSlab a p q) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      WordIsotopic
        (levelEnds (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
          (L.planBelow a P δ p))
        (levelEnds (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
          (L.planAbove a P δ q))
        (L.planWord a P c p q δ)
        ((L.planCluster a P c δ).paddedWord (L.crossingEnd (L.height a))) := by
  have hPr : ∀ k, Continuous fun x : ℝ × ℝ × ℝ => P k x.2.1 x.2.2 := fun k =>
    (hP k).comp continuous_snd
  have side : ∀ (k : L.Crossing (L.height a)) (k' : Fin S.numSegments) (σ : ℝ),
      (P k' (L.height a) (L.height a)).1 = c → ∀ᶠ δ in 𝓝 (0 : ℝ),
        |(P k' (L.height a + σ * δ) (L.height a)).1.1 - c.1| <
          |(P k.1 (L.height a) (L.height a)).1.1 - c.1| := fun k k' σ hk => by
    have hl : Continuous fun δ : ℝ => |(P k' (L.height a + σ * δ) (L.height a)).1.1 - c.1| :=
      ((((hP k').comp ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
        continuous_const)).fst.fst).sub continuous_const).abs
    refine (hl.tendsto' 0 0 ?_).eventually
      (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 (h.centre_x k))))
    simp [hk]
  have sb : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (k : L.Crossing (L.height a)) j,
      |(P ((L.eventAt a).below j) (L.height a + -1 * δ) (L.height a)).1.1 - c.1| <
        |(P k.1 (L.height a) (L.height a)).1.1 - c.1| :=
    eventually_all.2 fun k => eventually_all.2 fun j => side k _ _ (h.below_centre j)
  have sa : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (k : L.Crossing (L.height a)) j,
      |(P ((L.eventAt a).above j) (L.height a + 1 * δ) (L.height a)).1.1 - c.1| <
        |(P k.1 (L.height a) (L.height a)).1.1 - c.1| :=
    eventually_all.2 fun k => eventually_all.2 fun j => side k _ _ (h.above_centre j)
  filter_upwards [eventually_isValid_planCluster (P := fun _ => P) (c := fun _ => c) hPr
    continuous_const hS (fun _ => h.toIsSlabPlan), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds sb, mem_nhdsWithin_of_mem_nhds sa,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hS.lt_height)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hS.height_lt))]
    with δ hv hδ hb ha hp hq
  simp only [mem_Ioi, mem_Iio] at hδ hp hq
  obtain ⟨hC, hlb, hla⟩ := hv 0 (left_mem_Icc.2 zero_le_one)
  set e := L.crossingEnd (L.height a)
  set C := L.planCluster a P c δ with hCdef
  have mh : L.height a ∈ Icc p q := ⟨hS.lt_height.le, hS.height_lt.le⟩
  have ub : L.height a - δ ∈ Ico p (L.height a) := ⟨by linarith, by linarith⟩
  have ua : L.height a + δ ∈ Ioc (L.height a) q := ⟨by linarith, by linarith⟩
  have mb : L.height a ∈ Icc p (L.height a) := right_mem_Icc.2 hS.lt_height.le
  have ma : L.height a ∈ Icc (L.height a) q := left_mem_Icc.2 hS.height_lt.le
  have hD : C.IsDrawn e :=
    { toIsValid := hC
      others_left := h.others_left _ mh
      others_x := h.others_x
      below_x := fun k j => by
        simpa [hCdef, planCluster, Cluster.below, Cluster.others, Cluster.centre, sub_eq_add_neg]
          using hb k j
      above_x := fun k j => by
        simpa [hCdef, planCluster, Cluster.above, Cluster.others, Cluster.centre] using ha k j
      centre_x := h.centre_x
      below_left := h.below_left _ ub _ mb
      above_left := h.above_left _ ua _ ma }
  obtain ⟨w, hw, hiso⟩ := hD.exists_isWord
    (fun i j hij => sub_lt_sub_right (h.below_mono _ ub _ mb hij) c.1)
    (fun i j hij => sub_lt_sub_right (h.above_mono _ ua _ ma hij) c.1)
  have hmid := (hC.isWord_word.wordIsotopic hw).trans hiso
  have hpu : ∀ u ∈ Icc (0 : ℝ) 1, p + u * (L.height a - p) ∈ Icc p (L.height a) := fun u hu =>
    ⟨by nlinarith [hu.1, hS.lt_height], by nlinarith [hu.2, hS.lt_height]⟩
  have hqu : ∀ u ∈ Icc (0 : ℝ) 1,
      L.height a + u * (q - L.height a) ∈ Icc (L.height a) q := fun u hu =>
    ⟨by nlinarith [hu.1, hS.height_lt], by nlinarith [hu.2, hS.height_lt]⟩
  -- the fixed orders from left to right
  let R : ∀ {n : ℕ}, L.Crossing (L.height a) ⊕ Fin n → L.Crossing (L.height a) ⊕ Fin n → Prop :=
    fun {n} i j => Sum.elim
      (fun k => Sum.elim (fun k' => (P k.1 (L.height a) (L.height a)).1.1 <
          (P k'.1 (L.height a) (L.height a)).1.1)
        (fun _ : Fin n => (P k.1 (L.height a) (L.height a)).1.1 < c.1) j)
      (fun m => Sum.elim (fun k' => c.1 < (P k'.1 (L.height a) (L.height a)).1.1)
        (fun m' => m < m') j) i
  have htot : ∀ {n : ℕ} (i j : L.Crossing (L.height a) ⊕ Fin n), i ≠ j → R i j ∨ R j i := by
    rintro n (k | m) (k' | m') hne <;> simp only [R, Sum.elim_inl, Sum.elim_inr]
    · exact lt_or_gt_of_ne (h.others_x.ne fun e => hne (congrArg Sum.inl e))
    · exact lt_or_gt_of_ne (h.centre_x k)
    · exact (lt_or_gt_of_ne (h.centre_x k')).symm
    · exact lt_or_gt_of_ne fun e => hne (congrArg Sum.inr e)
  have hub : ∀ {s}, s ∈ Icc p (L.height a) → min s (L.height a - δ) ∈ Ico p (L.height a) :=
    fun hs => ⟨le_min hs.1 ub.1, (min_le_right _ _).trans_lt ub.2⟩
  have hua : ∀ {s}, s ∈ Icc (L.height a) q → max s (L.height a + δ) ∈ Ioc (L.height a) q :=
    fun hs => ⟨ua.1.trans_le (le_max_right _ _), max_le hs.2 ua.2⟩
  have leftB : ∀ s ∈ Icc p (L.height a),
      IsLeft (Cluster.belowEnd e (L.eventAt a).event) (L.planBelow a P δ s) := by
    rintro s hs (k | j)
    exacts [h.others_left s ⟨hs.1, hs.2.trans hS.height_lt.le⟩ k, h.below_left _ (hub hs) s hs j]
  have leftA : ∀ s ∈ Icc (L.height a) q,
      IsLeft (Cluster.aboveEnd e (L.eventAt a).event) (L.planAbove a P δ s) := by
    rintro s hs (k | j)
    exacts [h.others_left s ⟨hS.lt_height.le.trans hs.1, hs.2⟩ k, h.above_left _ (hua hs) s hs j]
  have nB := wordIsotopic_nil_of_rel (Coupon := Coupon)
    (e := Cluster.belowEnd e (L.eventAt a).event)
    (γ := fun u => L.planBelow a P δ (p + u * (L.height a - p))) zero_le_one
    ((continuous_planBelow (P := fun _ => P) hPr δ).comp
      ((continuous_const (y := (0 : ℝ))).prodMk
        (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
    (fun u hu => hlb _ (hpu u hu)) (fun u hu => leftB _ (hpu u hu)) R htot
    (fun u hu i j hij => by
      have hs := hpu u hu
      rcases i with k | m <;> rcases j with k' | m' <;>
        simp only [R, planBelow, Sum.elim_inl, Sum.elim_inr] at hij ⊢
      · exact h.others_lt k k' hij _ ⟨hs.1, hs.2.trans hS.height_lt.le⟩
      · exact (h.below_side k m' _ hs _ ⟨(hub hs).1, (hub hs).2.le⟩).1 hij
      · exact (h.below_side k' m _ hs _ ⟨(hub hs).1, (hub hs).2.le⟩).2 hij
      · exact h.below_mono _ (hub hs) _ hs hij)
  have nA := wordIsotopic_nil_of_rel (Coupon := Coupon)
    (e := Cluster.aboveEnd e (L.eventAt a).event)
    (γ := fun u => L.planAbove a P δ (L.height a + u * (q - L.height a))) zero_le_one
    ((continuous_planAbove (P := fun _ => P) hPr δ).comp
      ((continuous_const (y := (0 : ℝ))).prodMk
        (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
    (fun u hu => hla _ (hqu u hu)) (fun u hu => leftA _ (hqu u hu)) R htot
    (fun u hu i j hij => by
      have hs := hqu u hu
      rcases i with k | m <;> rcases j with k' | m' <;>
        simp only [R, planAbove, Sum.elim_inl, Sum.elim_inr] at hij ⊢
      · exact h.others_lt k k' hij _ ⟨hS.lt_height.le.trans hs.1, hs.2⟩
      · exact (h.above_side k m' _ hs _ ⟨(hua hs).1.le, (hua hs).2⟩).1 hij
      · exact (h.above_side k' m _ hs _ ⟨(hua hs).1.le, (hua hs).2⟩).2 hij
      · exact h.above_mono _ (hua hs) _ hs hij)
  have eB : L.planBelow a P δ (L.height a) = C.belowLevel := funext fun i => by
    rcases i with k | j
    · simp [planBelow, hCdef, planCluster, Cluster.belowLevel, Cluster.others]
    · simp [planBelow, hCdef, planCluster, Cluster.belowLevel, Cluster.below, Cluster.centre,
        hδ.le]
  have eA : L.planAbove a P δ (L.height a) = C.aboveLevel := funext fun i => by
    rcases i with k | j
    · simp [planAbove, hCdef, planCluster, Cluster.aboveLevel, Cluster.others]
    · simp [planAbove, hCdef, planCluster, Cluster.aboveLevel, Cluster.above, Cluster.centre,
        hδ.le]
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel, eB, eA] at nB nA
  have := (nB.append hmid).append nA
  simp only [List.nil_append, List.append_nil] at this
  exact this

/-- The level at the start of a slab on a plan, named by the segments across. -/
theorem levelEnds_planBelow (hL : L.IsAdmissible) (hS : L.IsSlab a p q) {δ : ℝ}
    (hδ : δ < L.height a - p) (hl : IsLevel (L.planBelow a P δ p)) :
    IsLevel (fun k : L.Across p => P k.1 p p) ∧
      levelEnds (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
        (L.planBelow a P δ p) = levelEnds (L.acrossEnd p) fun k => P k.1 p p := by
  have hph : p ≤ L.height a - δ := by linarith
  have atp : ∀ i, L.planBelow a P δ p i = P (belowEquiv hL hS i).1 p p := fun i => by
    rw [coe_belowEquiv]
    rcases i with k | j <;> simp [planBelow, hph]
  have lev : IsLevel fun k : L.Across p => P k.1 p p := by
    constructor
    · intro x y e
      obtain ⟨i, rfl⟩ := (belowEquiv hL hS).surjective x
      obtain ⟨j, rfl⟩ := (belowEquiv hL hS).surjective y
      simp only [← atp] at e
      exact congrArg _ (hl.1 e)
    · intro x
      obtain ⟨i, rfl⟩ := (belowEquiv hL hS).surjective x
      simp only [← atp]
      exact hl.2 i
  refine ⟨lev, ?_⟩
  rw [← levelEnds_comp _ (belowEquiv hL hS) lev, funext (acrossEnd_belowEquiv hL hS),
    ← funext atp]

/-- The level at the end of a slab on a plan, named by the segments across. -/
theorem levelEnds_planAbove (hL : L.IsAdmissible) (hS : L.IsSlab a p q) (hq : q < 1) {δ : ℝ}
    (hδ : δ < q - L.height a) (hl : IsLevel (L.planAbove a P δ q)) :
    IsLevel (fun k : L.Across q => P k.1 q q) ∧
      levelEnds (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
        (L.planAbove a P δ q) = levelEnds (L.acrossEnd q) fun k => P k.1 q q := by
  have hhq : L.height a + δ ≤ q := by linarith
  have atq : ∀ i, L.planAbove a P δ q i = P (aboveEquiv hL hS hq i).1 q q := fun i => by
    rw [coe_aboveEquiv]
    rcases i with k | j <;> simp [planAbove, hhq]
  have lev : IsLevel fun k : L.Across q => P k.1 q q := by
    constructor
    · intro x y e
      obtain ⟨i, rfl⟩ := (aboveEquiv hL hS hq).surjective x
      obtain ⟨j, rfl⟩ := (aboveEquiv hL hS hq).surjective y
      simp only [← atq] at e
      exact congrArg _ (hl.1 e)
    · intro x
      obtain ⟨i, rfl⟩ := (aboveEquiv hL hS hq).surjective x
      simp only [← atq]
      exact hl.2 i
  refine ⟨lev, ?_⟩
  rw [← levelEnds_comp _ (aboveEquiv hL hS hq) lev, funext (acrossEnd_aboveEquiv hL hS hq),
    ← funext atq]

/-- A slab that slides along plans to the position of a drawing is its slice, padded with the
other strands, up to the levels at its two sides. -/
theorem IsAdmissible.wordIsotopic_slabWord_drawn (hL : L.IsAdmissible) (hS : L.IsSlab a p q)
    (hq : q < 1) {P : ℝ → LevelPlan S} {c : ℝ → ℝ × ℝ}
    (hP : ∀ k, Continuous fun x : ℝ × ℝ × ℝ => P x.1 k x.2.1 x.2.2) (hc : Continuous c)
    (hplan : ∀ r, L.IsSlabPlan a (P r) (c r) p q) (hd : L.IsDrawnPlan a (P 1) (c 1) p q)
    (hc₀ : c 0 = planeCoords (L.pos (Shape.eventNode a)))
    (hp₀ : ∀ k : L.Across p, P 0 k.1 = L.levelPoint k.1)
    (hq₀ : ∀ k : L.Across q, P 0 k.1 = L.levelPoint k.1) :
    ∃ l r : List (TangleEnd κ),
      l = ((listing fun k : L.Crossing (L.height a) => P 1 k.1 (L.height a) (L.height a)).filter
        fun k => decide ((P 1 k.1 (L.height a) (L.height a)).1.1 < (c 1).1)).map
          (L.crossingEnd (L.height a)) ∧
      r = ((listing fun k : L.Crossing (L.height a) => P 1 k.1 (L.height a) (L.height a)).filter
        fun k => decide ((c 1).1 < (P 1 k.1 (L.height a) (L.height a)).1.1)).map
          (L.crossingEnd (L.height a)) ∧
      WordIsotopic (L.endsAt p) (levelEnds (L.acrossEnd q) fun k => P 1 k.1 q q)
        (L.slabWord p q a ++ levelWord (L.acrossEnd q) (fun r k => P r k.1 q q) 0 1)
        (levelWord (L.acrossEnd p) (fun r k => P r k.1 p p) 0 1 ++
          (L.eventAt a).event.drawnWord.map (Slice.whisker · l r)) := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have hP₁ : ∀ k, Continuous fun x : ℝ × ℝ => P 1 k x.1 x.2 := fun k =>
    (hP k).comp ((continuous_const (y := (1 : ℝ))).prodMk continuous_id)
  obtain ⟨δ, slide, drawn, hv, hδp, hδq⟩ :=
    ((hL.eventually_wordIsotopic_slabWord_plan hP hc hS hplan hq hc₀ hp₀ hq₀).and <|
      (hd.eventually_wordIsotopic_planWord hP₁ hS).and <|
      (eventually_isValid_planCluster hP hc hS hplan).and <|
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds (sub_pos.2 hS.lt_height))).and
        (Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (eventually_lt_nhds (sub_pos.2 hS.height_lt)))).exists
  have levp : ∀ r ∈ Icc (0 : ℝ) 1, IsLevel fun k : L.Across p => P r k.1 p p := fun r hr =>
    (levelEnds_planBelow hL hS hδp ((hv r hr).2.1 p (left_mem_Icc.2 hS.lt_height.le))).1
  have i₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e₀ : L.endsAt p = levelEnds (L.acrossEnd p) fun k => P 0 k.1 p p := by
    rw [endsAt]
    congr 1
    funext k
    simp [acrossLevel, hp₀ k]
  have bot := isPath_levelWord (Coupon := Coupon) (e := L.acrossEnd p)
    (γ := fun r k => P r k.1 p p) zero_le_one (continuous_pi fun k : L.Across p => (hP k.1).comp
      (continuous_id.prodMk (continuous_const (y := (p, p))))).continuousOn levp
  rw [← e₀] at bot
  rw [(levelEnds_planBelow hL hS hδp ((hv 1 i₁).2.1 p (left_mem_Icc.2 hS.lt_height.le))).2,
    (levelEnds_planAbove hL hS hq hδq ((hv 1 i₁).2.2 q (right_mem_Icc.2 hS.height_lt.le))).2]
    at drawn
  exact slide.trans (drawn.appendLeft bot)

end Drawn

/-- The points of a level on one side of a place, listed. -/
theorem filter_listing_eq {ι : Type*} [Fintype ι] {c : Level ι} (hc : IsLevel c) {p : ι → Bool}
    {l : List ι} (hl : l.Pairwise fun i j => (c i).1.1 < (c j).1.1)
    (hmem : ∀ i, i ∈ l ↔ p i = true) : (listing c).filter p = l := by
  have hd : l.Nodup := hl.imp fun h e => h.ne (by rw [e])
  refine List.Perm.eq_of_pairwise (le := fun i j => leftOf c i j = true) (fun i j _ _ hij hji =>
    hc.1 ?_) ((pairwise_listing c).filter _) (hl.imp fun h => by simp [leftOf, h])
    ((List.perm_ext_iff_of_nodup ((nodup_listing c).filter _) hd).2 fun i => by
      simp [mem_listing, hmem])
  simp only [leftOf, decide_eq_true_eq] at hij hji
  rcases hij with h | ⟨h, hz⟩ <;> rcases hji with h' | ⟨h', hz'⟩
  exacts [absurd h h'.not_gt, absurd h' h.ne', absurd h h'.ne',
    Prod.ext h (le_antisymm hz hz')]

end Layout

end Canon.Skein.RibbonLevel

end
