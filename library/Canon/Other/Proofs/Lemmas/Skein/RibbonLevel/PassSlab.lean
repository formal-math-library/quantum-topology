import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ConvexPaths
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CutSize
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Event

/-!
# Slabs with a passing vertex

The word of a slab in which a strand passes a vertex is that of the two paths up to the vertex and
from it, and of the straight path that turns the framing at the vertex. If at each height both
are in a convex set of levels with a reference path, the slab follows that path.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.wordIsotopic_slabWord_pass`
* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.wordIsotopic_slabWord_follows`
-/

noncomputable section

open Set AffineMap

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

/-- Two paths joined by a straight one, deformed with fixed outer ends, keep the word. -/
theorem wordIsotopic_joined_deform {ι : Type w} [Fintype ι] {e : ι → TangleEnd κ} {p h q : ℝ}
    (hph : p ≤ h) (hhq : h ≤ q) {B A : ℝ × ℝ → Level ι}
    (hB : ContinuousOn B (Icc p h ×ˢ Icc 0 1)) (lB : ∀ y ∈ Icc p h ×ˢ Icc (0 : ℝ) 1, IsLevel (B y))
    (hA : ContinuousOn A (Icc h q ×ˢ Icc 0 1)) (lA : ∀ y ∈ Icc h q ×ˢ Icc (0 : ℝ) 1, IsLevel (A y))
    (lG : ∀ l ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, IsLevel (lineMap (B (h, l)) (A (h, l)) u))
    (hp : ∀ l ∈ Icc (0 : ℝ) 1, B (p, l) = B (p, 0))
    (hq : ∀ l ∈ Icc (0 : ℝ) 1, A (q, l) = A (q, 0)) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (B (p, 0))) (levelEnds e (A (q, 0)))
      (levelWord e (fun s => B (s, 1)) p h ++
        (levelWord e (fun u : ℝ => lineMap (B (h, 1)) (A (h, 1)) u) 0 1 ++
          levelWord e (fun s => A (s, 1)) h q))
      (levelWord e (fun s => B (s, 0)) p h ++
        (levelWord e (fun u : ℝ => lineMap (B (h, 0)) (A (h, 0)) u) 0 1 ++
          levelWord e (fun s => A (s, 0)) h q)) := by
  set G : ℝ × ℝ → Level ι := fun y => lineMap (B (h, y.1)) (A (h, y.1)) y.2
  have mB : MapsTo (fun l : ℝ => (h, l)) (Icc 0 1) (Icc p h ×ˢ Icc 0 1) := fun l hl =>
    ⟨right_mem_Icc.2 hph, hl⟩
  have mA : MapsTo (fun l : ℝ => (h, l)) (Icc 0 1) (Icc h q ×ˢ Icc 0 1) := fun l hl =>
    ⟨left_mem_Icc.2 hhq, hl⟩
  have cG : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) := by
    simp only [G, lineMap_apply_module]
    exact ((continuousOn_const.sub continuousOn_snd).smul
      ((hB.comp (Continuous.prodMk_right h).continuousOn mB).comp continuousOn_fst
        fun _ hy => hy.1)).add (continuousOn_snd.smul
      ((hA.comp (Continuous.prodMk_right h).continuousOn mA).comp continuousOn_fst
        fun _ hy => hy.1))
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have wB : ∀ l ∈ Icc (0 : ℝ) 1, IsLevelWord e (fun s => B (s, l)) p h
      (levelWord (Coupon := Coupon) e (fun s => B (s, l)) p h) := fun l hl =>
    isLevelWord_levelWord hph (hB.comp (Continuous.prodMk_left l).continuousOn fun _ hs => ⟨hs, hl⟩)
      fun _ hs => lB _ ⟨hs, hl⟩
  have wA : ∀ l ∈ Icc (0 : ℝ) 1, IsLevelWord e (fun s => A (s, l)) h q
      (levelWord (Coupon := Coupon) e (fun s => A (s, l)) h q) := fun l hl =>
    isLevelWord_levelWord hhq (hA.comp (Continuous.prodMk_left l).continuousOn fun _ hs => ⟨hs, hl⟩)
      fun _ hs => lA _ ⟨hs, hl⟩
  have wM : ∀ l ∈ Icc (0 : ℝ) 1, IsLevelWord e (fun u => G (l, u)) 0 1
      (levelWord (Coupon := Coupon) e (fun u => G (l, u)) 0 1) := fun l hl =>
    isLevelWord_levelWord zero_le_one
      (cG.comp (Continuous.prodMk_right l).continuousOn fun _ hu => ⟨hl, hu⟩) fun u hu => lG l hl u
          hu
  obtain ⟨b, wb⟩ := exists_isLevelWord (Coupon := Coupon) (e := e) (γ := fun l => B (h, l))
    zero_le_one (hB.comp (Continuous.prodMk_right h).continuousOn mB) fun l hl => lB _ (mB hl)
  obtain ⟨a, wa⟩ := exists_isLevelWord (Coupon := Coupon) (e := e) (γ := fun l => A (h, l))
    zero_le_one (hA.comp (Continuous.prodMk_right h).continuousOn mA) fun l hl => lA _ (mA hl)
  obtain ⟨wl, hwl⟩ := exists_isLevelWord (Coupon := Coupon) (e := e) (γ := fun l => B (p, l))
    zero_le_one (hB.comp (Continuous.prodMk_right p).continuousOn fun _ hl =>
      ⟨left_mem_Icc.2 hph, hl⟩) fun l hl => lB _ ⟨left_mem_Icc.2 hph, hl⟩
  obtain ⟨wr, hwr⟩ := exists_isLevelWord (Coupon := Coupon) (e := e) (γ := fun l => A (q, l))
    zero_le_one (hA.comp (Continuous.prodMk_right q).continuousOn fun _ hl =>
      ⟨right_mem_Icc.2 hhq, hl⟩) fun l hl => lA _ ⟨right_mem_Icc.2 hhq, hl⟩
  have sqB := wordIsotopic_square hph zero_le_one hB lB (wB 0 h0) wb hwl (wB 1 h1)
  have sqM := wordIsotopic_square zero_le_one zero_le_one cG
    (fun y hy => lG _ hy.1 _ hy.2) (wb.congr fun l _ => by simp [G]) (wM 1 h1) (wM 0 h0)
    (wa.congr fun l _ => by simp [G])
  have sqA := wordIsotopic_square hhq zero_le_one hA lA (wA 0 h0) hwr wa (wA 1 h1)
  have nl := wordIsotopic_nil_of_const hwl (lB _ ⟨left_mem_Icc.2 hph, h0⟩) hp
  have nr := wordIsotopic_nil_of_const hwr (lA _ ⟨right_mem_Icc.2 hhq, h0⟩) hq
  simp only [G, lineMap_apply_zero, lineMap_apply_one] at sqM
  have pM := (wM 1 h1).isPath
  have pM0 := (wM 0 h0).isPath
  simp only [G, lineMap_apply_zero, lineMap_apply_one] at pM pM0
  have pA := (wA 1 h1).isPath
  rw [hq 1 h1] at pA nr sqA
  rw [hp 1 h1] at nl
  have pB0 := (wB 0 h0).isPath
  have pB1 := (wB 1 h1).isPath
  rw [hp 1 h1] at pB1
  have t1 := nl.symm.appendRight (pB1.append (pM.append pA))
  have t2 := sqB.symm.appendRight (pM.append pA)
  have t3 := (sqM.appendRight pA).appendLeft pB0
  have t4 := (sqA.symm.appendLeft pM0).appendLeft pB0
  have t5 := ((nr.appendLeft (wA 0 h0).isPath).appendLeft pM0).appendLeft pB0
  simp only [List.nil_append, List.append_nil, List.append_assoc] at t1 t2 t3 t4 t5
  exact t1.trans (t2.trans (t3.trans (t4.trans t5)))

namespace Layout

variable {L : Layout S} {a : S.EventNode} {p q : ℝ} {x : TangleEnd κ}
  {k₀ k₁ : Fin S.numSegments}

/-- The paths with legs cut at a distance depend continuously on it and the height. -/
theorem continuous_cutPaths (E : S.NodeEvent) (δ : ℝ) :
    (Continuous fun y : ℝ × ℝ => L.belowPath a E (y.2 * δ) y.1) ∧
      Continuous fun y : ℝ × ℝ => L.abovePath a E (y.2 * δ) y.1 := by
  refine ⟨continuous_pi fun i => ?_, continuous_pi fun i => ?_⟩ <;> rcases i with k | j
  · exact (L.continuous_levelPoint _).comp (continuous_fst.prodMk continuous_fst)
  · exact (L.continuous_levelPoint _).comp
      ((continuous_fst.min (continuous_const.sub (continuous_snd.mul continuous_const))).prodMk
        continuous_fst)
  · exact (L.continuous_levelPoint _).comp (continuous_fst.prodMk continuous_fst)
  · exact (L.continuous_levelPoint _).comp
      ((continuous_fst.max (continuous_const.add (continuous_snd.mul continuous_const))).prodMk
        continuous_fst)

/-- The paths of a passing vertex with legs cut at the vertex itself are paths of levels, and
the straight path between them at the vertex too. -/
theorem IsAdmissible.isLevel_uncut (hL : L.IsAdmissible) (hs : L.HasSlopes)
    (hS : L.IsSlab a p q) (he : L.eventAt a = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩) :
    (L.clusterAt a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0).IsValid ∧
    (∀ s ∈ Icc p (L.height a), IsLevel (L.belowPath a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0 s)) ∧
    ∀ s ∈ Icc (L.height a) q, IsLevel (L.abovePath a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0 s) := by
  obtain ⟨δ, hδ0, hδ⟩ := hL.exists_isSlabSize hS
  rw [he] at hδ
  have hC := (hδ δ ⟨hδ0, le_rfl⟩).isValid
  set h := L.height a with hh
  have hk₀ : L.highNode k₀ = Shape.eventNode a := by
    have := (hL.mem_below_iff (hS.isSloped hL) k₀).1
    rw [he] at this
    exact this ⟨⟨0, Nat.one_pos⟩, rfl⟩
  have hk₁ : L.lowNode k₁ = Shape.eventNode a := by
    have := (hL.mem_above_iff (hS.isSloped hL) k₁).1
    rw [he] at this
    exact this ⟨⟨0, Nat.one_pos⟩, rfl⟩
  have at₀ : ∀ s, (L.levelPoint k₀ h s).1 = planeCoords (L.pos (Shape.eventNode a)) := fun s => by
    rw [hh, L.height_eq, ← hk₀]
    rcases L.nodes_cases k₀ (hs _) with ⟨-, e⟩ | ⟨e, -⟩ <;> rw [← e] <;>
      exact L.levelPoint_fst_node (hs _) _ _
  have at₁ : ∀ s, (L.levelPoint k₁ h s).1 = planeCoords (L.pos (Shape.eventNode a)) := fun s => by
    rw [hh, L.height_eq, ← hk₁]
    rcases L.nodes_cases k₁ (hs _) with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [← e] <;>
      exact L.levelPoint_fst_node (hs _) _ _
  have reach₀ : ∀ s ∈ Icc p h, L.Reaches k₀ s := fun s hm => by
    have := fun j => hS.reaches_below hL j hm
    rw [he] at this
    exact this ⟨0, Nat.one_pos⟩
  have reach₁ : ∀ s ∈ Icc h q, L.Reaches k₁ s := fun s hm => by
    have := fun j => hS.reaches_above hL j hm
    rw [he] at this
    exact this ⟨0, Nat.one_pos⟩
  have off : ∀ (k : L.Crossing h), k.1 ≠ k₀ ∧ k.1 ≠ k₁ := fun k => by
    obtain ⟨hl, hg⟩ := (L.crossing_iff (hs k.1)).1 k.2
    constructor <;> intro e
    · rw [e, hk₀, ← L.height_eq, ← hh] at hg
      exact hg.false
    · rw [e, hk₁, ← L.height_eq, ← hh] at hl
      exact hl.false
  have oth : ∀ s ∈ Icc p q, ∀ k k' : L.Crossing h,
      (L.levelPoint k.1 s s).1 = (L.levelPoint k'.1 s s).1 → k = k' := fun s hm k k' e => by
    rcases eq_or_ne s h with rfl | hne
    · exact hL.eq_of_crossing k k' e
    · exact Subtype.ext (hL.levelPoint_injective (hS.reaches_crossing k hm)
        (hS.reaches_crossing k' hm) (hS.height_ne hm hne) e)
  have glue : ∀ {n : ℕ} [Subsingleton (Fin n)] (k₂ : Fin S.numSegments) (s : ℝ), s ∈ Icc p q →
      L.Reaches k₂ s → (∀ k : L.Crossing h, k.1 ≠ k₂) →
      (s = h → (L.levelPoint k₂ s s).1 = planeCoords (L.pos (Shape.eventNode a))) →
      IsLevel (Sum.elim (fun k : L.Crossing h => L.levelPoint k.1 s s)
        fun _ : Fin n => L.levelPoint k₂ s s) := by
    intro n _ k₂ s hm hr hoff hat
    have key : ∀ k : L.Crossing h, (L.levelPoint k.1 s s).1 ≠ (L.levelPoint k₂ s s).1 := by
      intro k e
      rcases eq_or_ne s h with rfl | hne
      · exact hL.levelPoint_ne_centre a k _ (e.trans (hat rfl))
      · exact hoff k (hL.levelPoint_injective (hS.reaches_crossing k hm) hr
          (hS.height_ne hm hne) e)
    refine ⟨?_, ?_⟩
    · rintro (k | i) (k' | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
      · exact congrArg Sum.inl (oth s hm k k' e)
      · exact absurd e (key k)
      · exact absurd e.symm (key k')
      · exact congrArg Sum.inr (Subsingleton.elim i j)
    · rintro (k | j)
      exacts [hL.levelPoint_snd_ne_zero (hS.reaches_crossing k hm) _,
        hL.levelPoint_snd_ne_zero hr _]
  refine ⟨⟨hC.isLevel_others, hC.ne_centre, fun k j => ?_, fun k j => ?_, hC.shaped⟩,
    fun s hm => ?_, fun s hm => ?_⟩
  · have : (0 : ℝ) < ‖(L.levelPoint k.1 h h).1 - planeCoords (L.pos (Shape.eventNode a))‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (hL.levelPoint_ne_centre a k _))
    simpa [Cluster.below, Cluster.others, Cluster.centre, clusterAt, levelAt, at₀, ← hh] using this
  · have : (0 : ℝ) < ‖(L.levelPoint k.1 h h).1 - planeCoords (L.pos (Shape.eventNode a))‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (hL.levelPoint_ne_centre a k _))
    simpa [Cluster.above, Cluster.others, Cluster.centre, clusterAt, levelAt, at₁, ← hh] using this
  · have := glue (n := 1) k₀ s ⟨hm.1, hm.2.trans hS.height_lt.le⟩ (reach₀ s hm)
      (fun k => (off k).1) (fun e => e ▸ at₀ _)
    refine Eq.mp (congrArg IsLevel (funext fun i => ?_)) this
    rcases i with k | j
    · rfl
    · simp [belowPath, ← hh, (min_eq_left hm.2 : min s h = s)]
      rfl
  · have := glue (n := 1) k₁ s ⟨hS.lt_height.le.trans hm.1, hm.2⟩ (reach₁ s hm)
      (fun k => (off k).2) (fun e => e ▸ at₁ _)
    refine Eq.mp (congrArg IsLevel (funext fun i => ?_)) this
    rcases i with k | j
    · rfl
    · simp [abovePath, ← hh, (max_eq_left hm.1 : max s h = s)]
      rfl

/-- The word of a slab with a passing vertex. -/
theorem IsAdmissible.wordIsotopic_slabWord_pass (hL : L.IsAdmissible) (hs : L.HasSlopes)
    (hS : L.IsSlab a p q) (he : L.eventAt a = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩) :
    let E : S.NodeEvent := ⟨.pass x, fun _ => k₀, fun _ => k₁⟩
    let b := Cluster.belowEnd (L.crossingEnd (L.height a)) E.event
    WordIsotopic (levelEnds b (L.belowPath a E 0 p)) (levelEnds b (L.abovePath a E 0 q))
      (L.slabWord p q a)
      (levelWord b (L.belowPath a E 0) p (L.height a) ++
        (levelWord b (fun u : ℝ => lineMap (L.belowPath a E 0 (L.height a))
            (L.abovePath a E 0 (L.height a)) u) 0 1 ++
          levelWord b (L.abovePath a E 0) (L.height a) q)) := by
  set h := L.height a with hh
  intro E b
  obtain ⟨hC₀, hB₀, hA₀⟩ := hL.isLevel_uncut hs hS he
  have hδ := Classical.epsilon_spec (hL.exists_isSlabSize hS)
  set δ := Classical.epsilon (L.IsSlabSize a (L.eventAt a) p q) with hδdef
  have hword : L.slabWord p q a = L.cutWord a E p q δ := by rw [slabWord, ← hδdef, he]
  rw [he] at hδ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hp : p ≤ h := hS.lt_height.le
  have hq : h ≤ q := hS.height_lt.le
  have lev : ∀ l ∈ Icc (0 : ℝ) 1, (L.clusterAt a E (l * δ)).IsValid ∧
      (∀ s ∈ Icc p h, IsLevel (L.belowPath a E (l * δ) s)) ∧
      ∀ s ∈ Icc h q, IsLevel (L.abovePath a E (l * δ) s) := fun l hl => by
    rcases hl.1.eq_or_lt with rfl | hpos
    · simpa [zero_mul] using And.intro hC₀ (And.intro hB₀ hA₀)
    · have := hδ.2 (l * δ) ⟨mul_pos hpos hδ.1, mul_le_of_le_one_left hδ.1.le hl.2⟩
      exact ⟨this.isValid, this.isLevel_below, this.isLevel_above⟩
  obtain ⟨hBc, hAc⟩ := continuous_cutPaths (L := L) (a := a) E δ
  have endB : ∀ l ∈ Icc (0 : ℝ) 1,
      L.belowPath a E (l * δ) h = (L.clusterAt a E (l * δ)).belowLevel := fun l hl => by
    funext i
    have := mul_nonneg hl.1 hδ.1.le
    rcases i with k | j
    · rfl
    · simp [belowPath, Cluster.belowLevel, Cluster.below, Cluster.centre, clusterAt, ← hh, this]
  have endA : ∀ l ∈ Icc (0 : ℝ) 1,
      L.abovePath a E (l * δ) h = (L.clusterAt a E (l * δ)).aboveLevel := fun l hl => by
    funext i
    have := mul_nonneg hl.1 hδ.1.le
    rcases i with k | j
    · rfl
    · simp [abovePath, Cluster.aboveLevel, Cluster.above, Cluster.centre, clusterAt, ← hh, this]
  have hsmall := hδ.2 δ ⟨hδ.1, le_rfl⟩
  have mul_le : ∀ l ∈ Icc (0 : ℝ) 1, l * δ ≤ δ := fun l hl => mul_le_of_le_one_left hδ.1.le hl.2
  have key := wordIsotopic_joined_deform (Coupon := Coupon) (e := b) hp hq
    (B := fun y => L.belowPath a E (y.2 * δ) y.1) (A := fun y => L.abovePath a E (y.2 * δ) y.1)
    hBc.continuousOn (fun y hy => (lev _ hy.2).2.1 _ hy.1)
    hAc.continuousOn (fun y hy => (lev _ hy.2).2.2 _ hy.1)
    (fun l hl u hu => by
      dsimp only
      rw [endB l hl, endA l hl]
      exact (lev l hl).1.isLevel_lineMap_pass hu)
    (fun l hl => funext fun i => by
      have := mul_le l hl
      rcases i with k | j
      · rfl
      · simp [belowPath, ← hh, min_eq_left hp,
          min_eq_left (by linarith [hsmall.lt_below] : p ≤ h - l * δ)])
    (fun l hl => funext fun i => by
      have := mul_le l hl
      rcases i with k | j
      · rfl
      · simp [abovePath, ← hh, max_eq_left hq,
          max_eq_left (by linarith [hsmall.lt_above] : h + l * δ ≤ q)])
  simp only [one_mul, zero_mul] at key
  rw [hword]
  obtain ⟨v, hv⟩ := hsmall.isValid.exists_isWord_pass (e := L.crossingEnd h)
  have hw : (L.clusterAt a E δ).IsWord (L.crossingEnd h)
      ((L.clusterAt a E δ).word (L.crossingEnd h)) := Classical.epsilon_spec ⟨v, hv⟩
  have mid := hw.wordIsotopic_pass
  have hB1 := endB 1 h1
  have hA1 := endA 1 h1
  simp only [one_mul] at hB1 hA1
  rw [← hB1, ← hA1] at mid
  refine WordIsotopic.trans ?_ key
  have pb := isPath_levelWord (Coupon := Coupon) (e := b) hp
    ((hBc.comp (Continuous.prodMk_left 1)).continuousOn (s := Icc p h))
    (fun s hm => (lev 1 h1).2.1 s hm)
  have pa := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (L.crossingEnd h) E.event) hq
    ((hAc.comp (Continuous.prodMk_left 1)).continuousOn (s := Icc h q))
    (fun s hm => (lev 1 h1).2.2 s hm)
  have e0p : L.belowPath a E δ p = L.belowPath a E 0 p := funext fun i => by
    rcases i with k | j
    · rfl
    · simp [belowPath, ← hh, min_eq_left hp,
        min_eq_left (by linarith [hsmall.lt_below] : p ≤ h - δ)]
  have e0q : L.abovePath a E δ q = L.abovePath a E 0 q := funext fun i => by
    rcases i with k | j
    · rfl
    · simp [abovePath, ← hh, max_eq_left hq,
        max_eq_left (by linarith [hsmall.lt_above] : h + δ ≤ q)]
  simp only [Function.comp_def, one_mul, e0p, e0q] at pb pa
  have := (mid.appendRight pa).appendLeft pb
  simp only [cutWord, List.append_assoc] at this ⊢
  exact this

/-- A slab with a passing vertex whose levels stay, at each height, in a convex set of levels
with a reference path has the word of that path, between straight ones at the ends. -/
theorem IsAdmissible.wordIsotopic_slabWord_follows (hL : L.IsAdmissible) (hs : L.HasSlopes)
    (hS : L.IsSlab a p q) (he : L.eventAt a = ⟨.pass x, fun _ => k₀, fun _ => k₁⟩)
    {ι : Type w} [Fintype ι] {e : ι → TangleEnd κ}
    (τ : ι ≃ L.Crossing (L.height a) ⊕ Fin (Event.pass (Coupon := Coupon) x).src.length)
    (hτ : ∀ i, Cluster.belowEnd (L.crossingEnd (L.height a)) (Event.pass x) (τ i) = e i)
    {U : ℝ → Set (Level ι)} (hU : ∀ s ∈ Icc p q, Convex ℝ (U s))
    (hl : ∀ s ∈ Icc p q, ∀ c ∈ U s, IsLevel c) {Γ : ℝ → Level ι} (hΓ : ContinuousOn Γ (Icc p q))
    (hΓU : ∀ s ∈ Icc p q, Γ s ∈ U s)
    (hBU : ∀ s ∈ Icc p (L.height a),
      (fun i => L.belowPath a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0 s (τ i)) ∈ U s)
    (hAU : ∀ s ∈ Icc (L.height a) q,
      (fun i => L.abovePath a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0 s (τ i)) ∈ U s) :
    let B := fun i => L.belowPath a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0 p (τ i)
    let A := fun i => L.abovePath a ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ 0 q (τ i)
    WordIsotopic (levelEnds e B) (levelEnds e A) (L.slabWord p q a)
      (levelWord e (fun u : ℝ => lineMap B (Γ p) u) 0 1 ++
        (levelWord e Γ p q ++ levelWord e (fun u : ℝ => lineMap (Γ q) A u) 0 1)) := by
  intro B A
  set E : S.NodeEvent := ⟨.pass x, fun _ => k₀, fun _ => k₁⟩ with hE
  obtain ⟨hC₀, hB₀, hA₀⟩ := hL.isLevel_uncut hs hS he
  have hp : p ≤ (L.height a) := hS.lt_height.le
  have hq : (L.height a) ≤ q := hS.height_lt.le
  obtain rfl : (fun i => Cluster.belowEnd (L.crossingEnd (L.height a)) (Event.pass x) (τ i)) = e :=
      funext hτ
  set b := Cluster.belowEnd (L.crossingEnd (L.height a)) (Event.pass (Coupon := Coupon) x)
  obtain ⟨cB₂, cA₂⟩ := continuous_cutPaths (L := L) (a := a) E 0
  have cB : Continuous (L.belowPath a E 0) := by
    simpa [Function.comp_def] using cB₂.comp (Continuous.prodMk_left 0)
  have cA : Continuous (L.abovePath a E 0) := by
    simpa [Function.comp_def] using cA₂.comp (Continuous.prodMk_left 0)
  have pi : ∀ {γ : ℝ → Level (L.Crossing (L.height a) ⊕ Fin E.event.src.length)}, Continuous γ →
      Continuous fun (s : ℝ) (i : ι) => γ s (τ i) := fun hγ =>
    continuous_pi fun i => (continuous_apply (τ i)).comp hγ
  have main := hL.wordIsotopic_slabWord_pass hs hS he
  have relB := wordIsotopic_levelWord_relabel (Coupon := Coupon) b τ hp cB.continuousOn hB₀
  have relA := wordIsotopic_levelWord_relabel (Coupon := Coupon) b τ hq cA.continuousOn hA₀
  have jump : ∀ u ∈ Icc (0 : ℝ) 1,
      IsLevel (lineMap (L.belowPath a E 0 (L.height a)) (L.abovePath a E 0 (L.height a)) u) := fun u
          hu => by
    have h1 : L.belowPath a E 0 (L.height a) = (L.clusterAt a E 0).belowLevel := funext fun i => by
      rcases i with k | j
      · rfl
      · simp [belowPath, Cluster.belowLevel, Cluster.below, Cluster.centre, clusterAt]
    have h2 : L.abovePath a E 0 (L.height a) = (L.clusterAt a E 0).aboveLevel := funext fun i => by
      rcases i with k | j
      · rfl
      · simp [abovePath, Cluster.aboveLevel, Cluster.above, Cluster.centre, clusterAt]
    rw [h1, h2]
    exact hC₀.isLevel_lineMap_pass hu
  have relM := wordIsotopic_levelWord_relabel (Coupon := Coupon) b τ (zero_le_one (α := ℝ))
    (γ := fun u : ℝ => lineMap (L.belowPath a E 0 (L.height a)) (L.abovePath a E 0 (L.height a)) u)
    lineMap_continuous.continuousOn jump
  set B' : Level ι := fun i => L.belowPath a E 0 (L.height a) (τ i) with hB'
  set A' : Level ι := fun i => L.abovePath a E 0 (L.height a) (τ i) with hA'
  have eM : (fun (u : ℝ) (i : ι) =>
      lineMap (L.belowPath a E 0 (L.height a)) (L.abovePath a E 0 (L.height a)) u (τ i)) =
      fun u : ℝ => lineMap B' A' u := funext fun u => funext fun i => by
    erw [lineMap_apply_module, lineMap_apply_module]
    rfl
  erw [lineMap_apply_zero, lineMap_apply_one] at relM
  rw [eM] at relM
  have mp : p ∈ Icc p q := left_mem_Icc.2 (hp.trans hq)
  have mh : (L.height a) ∈ Icc p q := ⟨hp, hq⟩
  have mq : q ∈ Icc p q := right_mem_Icc.2 (hp.trans hq)
  have sub₁ : Icc p (L.height a) ⊆ Icc p q := Icc_subset_Icc_right hq
  have sub₂ : Icc (L.height a) q ⊆ Icc p q := Icc_subset_Icc_left hp
  have followB := wordIsotopic_levelWord_convex (Coupon := Coupon) (e := fun i => b (τ i)) hp
    (fun s hm => hU s (sub₁ hm)) (fun s hm => hl s (sub₁ hm)) (pi cB).continuousOn
    (hΓ.mono sub₁) hBU fun s hm => hΓU s (sub₁ hm)
  have followA := wordIsotopic_levelWord_convex (Coupon := Coupon) (e := fun i => b (τ i)) hq
    (fun s hm => hU s (sub₂ hm)) (fun s hm => hl s (sub₂ hm)) (pi cA).continuousOn
    (hΓ.mono sub₂) hAU fun s hm => hΓU s (sub₂ hm)
  have hB'U : B' ∈ U (L.height a) := hBU (L.height a) (right_mem_Icc.2 hp)
  have hA'U : A' ∈ U (L.height a) := hAU (L.height a) (left_mem_Icc.2 hq)
  have turn := ((wordIsotopic_lineMap_trans (Coupon := Coupon) (e := fun i => b (τ i))
      (hU (L.height a) mh)
      (hl (L.height a) mh) (hΓU (L.height a) mh) hB'U hA'U).appendRight
        (isPath_lineMap (hU (L.height a) mh) (hl (L.height a) mh) hA'U (hΓU (L.height a) mh))).trans
    (wordIsotopic_lineMap_back (hU (L.height a) mh) (hl (L.height a) mh) (hΓU (L.height a) mh) hA'U)
  have glue := (wordIsotopic_levelWord_append (Coupon := Coupon) (e := fun i => b (τ i)) hp hq
    hΓ fun s hm => hl s hm _ (hΓU s hm))
  have lB := fun s (hm : s ∈ Icc p (L.height a)) => hl s (sub₁ hm) _ (hBU s hm)
  have lA := fun s (hm : s ∈ Icc (L.height a) q) => hl s (sub₂ hm) _ (hAU s hm)
  have ends : ∀ {c : Level (L.Crossing (L.height a) ⊕ Fin E.event.src.length)}, IsLevel c →
      levelEnds b c = levelEnds (fun i => b (τ i)) (fun i => c (τ i)) := fun hc =>
    (levelEnds_comp b τ hc).symm
  have eBp := ends (c := L.belowPath a E 0 p) (hB₀ p (left_mem_Icc.2 hp))
  have eBh := ends (c := L.belowPath a E 0 (L.height a)) (hB₀ _ (right_mem_Icc.2 hp))
  have eAh := ends (c := L.abovePath a E 0 (L.height a)) (hA₀ _ (left_mem_Icc.2 hq))
  have eAq := ends (c := L.abovePath a E 0 q) (hA₀ q (right_mem_Icc.2 hq))
  replace main := main.cast eBp eAq
  replace relB := relB.cast eBp eBh
  replace relA := relA.cast eAh eAq
  replace relM := relM.cast eBh eAh
  have t1 := relB.symm.append (relM.symm.append relA.symm)
  have pM : IsPath (Coupon := Coupon) (levelEnds (fun i => b (τ i)) B')
      (levelWord (fun i => b (τ i)) (fun u : ℝ => lineMap B' A' u) 0 1)
      (levelEnds (fun i => b (τ i)) A') := isPath_lineMap (hU (L.height a) mh) (hl (L.height a) mh)
          hB'U hA'U
  have t2 := followB.append ((WordIsotopic.refl pM).append followA)
  have pΓ : ∀ {r t : ℝ}, r ≤ t → Icc r t ⊆ Icc p q → IsPath (Coupon := Coupon)
      (levelEnds (fun i => b (τ i)) (Γ r)) (levelWord (fun i => b (τ i)) Γ r t)
      (levelEnds (fun i => b (τ i)) (Γ t)) := fun hrt hsub =>
    isPath_levelWord hrt (hΓ.mono hsub) fun s hm => hl s (hsub hm) _ (hΓU s (hsub hm))
  have t3 := ((turn.appendRight ((pΓ hq sub₂).append
    (isPath_lineMap (hU q mq) (hl q mq) (hΓU q mq) (hAU q (right_mem_Icc.2 hq))))).appendLeft
      (pΓ hp sub₁)).appendLeft
      (isPath_lineMap (Coupon := Coupon) (hU p mp) (hl p mp) (hBU p (left_mem_Icc.2 hp)) (hΓU p mp))
  have t4 := (glue.appendRight (isPath_lineMap (Coupon := Coupon) (hU q mq) (hl q mq)
    (hΓU q mq) (hAU q (right_mem_Icc.2 hq)))).appendLeft
      (isPath_lineMap (Coupon := Coupon) (hU p mp) (hl p mp) (hBU p (left_mem_Icc.2 hp)) (hΓU p mp))
  simp only [List.nil_append, List.append_assoc] at t1 t2 t3 t4 main ⊢
  exact main.trans (t1.trans (t2.trans (t3.trans t4)))

end Layout

end Canon.Skein.RibbonLevel

end
