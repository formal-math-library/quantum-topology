import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Across
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventNaturality

/-!
# Slabs in continuous families

In a continuous family of slabs, each holding one vertex or coupon, the word of the slab slides
along the words of its two edges. In particular the word of a slab does not depend on where, near
the event, the legs are cut.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsFamily.wordIsotopic_cutWord`: cut words slide along edges.
* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.wordIsotopic_slabWord`: every small cut gives the
  word of the slab.
* `Canon.Skein.RibbonLevel.Layout.IsFamily.wordIsotopic_slabWord`: slab words slide along edges.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

/-- The word of the levels at a moving height of a family, from time `0` to time `1`. -/
def edgeWord (L : ℝ → Layout S) (p : ℝ → ℝ) : List (Slice κ Coupon) :=
  levelWord ((L 0).acrossEnd (p 0)) (fun t k => (L t).levelPoint k.1 (p t) (p t)) 0 1

section Membership

variable {L : Layout S} {a : S.EventNode} {p q : ℝ}

theorem IsSlab.across_below_iff (h : L.IsSlab a p q) (hL : L.IsAdmissible)
    (k : Fin S.numSegments) :
    (L.pos (L.lowNode k) 1 ≤ p ∧ p < L.pos (L.highNode k) 1) ↔
      ((L.pos (S.node k false) 1 - L.height a) * (L.pos (S.node k true) 1 - L.height a) < 0 ∨
        L.highNode k = Shape.eventNode a) := by
  constructor
  · intro hk
    obtain ⟨i, hi⟩ := (belowEquiv hL h).surjective ⟨k, hk⟩
    have e : Sum.elim Subtype.val (L.eventAt a).below i = k := by
      rw [← coe_belowEquiv hL h, hi]
    rcases i with ⟨k', hk'⟩ | j
    · exact .inl (e ▸ hk')
    · exact .inr ((hL.mem_below_iff (h.isSloped hL) k).1 ⟨j, e⟩)
  · rintro (hk | hk)
    · exact (belowEquiv hL h (.inl ⟨k, hk⟩)).2
    · obtain ⟨j, rfl⟩ := (hL.mem_below_iff (h.isSloped hL) k).2 hk
      exact (belowEquiv hL h (.inr j)).2

theorem IsSlab.across_above_iff (h : L.IsSlab a p q) (hL : L.IsAdmissible)
    (hq : q < 1) (k : Fin S.numSegments) :
    (L.pos (L.lowNode k) 1 ≤ q ∧ q < L.pos (L.highNode k) 1) ↔
      ((L.pos (S.node k false) 1 - L.height a) * (L.pos (S.node k true) 1 - L.height a) < 0 ∨
        L.lowNode k = Shape.eventNode a) := by
  constructor
  · intro hk
    obtain ⟨i, hi⟩ := (aboveEquiv hL h hq).surjective ⟨k, hk⟩
    have e : Sum.elim Subtype.val (L.eventAt a).above i = k := by
      rw [← coe_aboveEquiv hL h hq, hi]
    rcases i with ⟨k', hk'⟩ | j
    · exact .inl (e ▸ hk')
    · exact .inr ((hL.mem_above_iff (h.isSloped hL) k).1 ⟨j, e⟩)
  · rintro (hk | hk)
    · exact (aboveEquiv hL h hq (.inl ⟨k, hk⟩)).2
    · obtain ⟨j, rfl⟩ := (hL.mem_above_iff (h.isSloped hL) k).2 hk
      exact (aboveEquiv hL h hq (.inr j)).2

end Membership

section Cut

variable {L : Layout S} {a : S.EventNode} {E : S.NodeEvent} {p q δ : ℝ}

theorem clusterAt_belowLevel (hδ : 0 ≤ δ) :
    (L.clusterAt a E δ).belowLevel = L.belowPath a E δ (L.height a) := by
  funext i
  rcases i with k | j
  · simp [belowPath, Cluster.belowLevel, Cluster.others, clusterAt, levelAt]
  · simp [belowPath, Cluster.belowLevel, Cluster.centre, Cluster.below, clusterAt, hδ]

theorem clusterAt_aboveLevel (hδ : 0 ≤ δ) :
    (L.clusterAt a E δ).aboveLevel = L.abovePath a E δ (L.height a) := by
  funext i
  rcases i with k | j
  · simp [abovePath, Cluster.aboveLevel, Cluster.others, clusterAt, levelAt]
  · simp [abovePath, Cluster.aboveLevel, Cluster.centre, Cluster.above, clusterAt, hδ]

theorem continuous_belowPath (hb : ∀ j, L.dir (E.below j) 1 ≠ 0) :
    Continuous fun s => L.belowPath a E δ s := by
  refine continuous_pi fun i => ?_
  rcases i with k | j
  · exact (isFamily_const L).continuous_levelPoint (fun _ => (L.reaches_of_crossing k).2)
      (continuous_const (y := (0 : ℝ))) continuous_id continuous_id
  · exact (isFamily_const L).continuous_levelPoint (fun _ => hb j)
      (continuous_const (y := (0 : ℝ))) (continuous_id.min continuous_const) continuous_id

theorem continuous_abovePath (ha : ∀ j, L.dir (E.above j) 1 ≠ 0) :
    Continuous fun s => L.abovePath a E δ s := by
  refine continuous_pi fun i => ?_
  rcases i with k | j
  · exact (isFamily_const L).continuous_levelPoint (fun _ => (L.reaches_of_crossing k).2)
      (continuous_const (y := (0 : ℝ))) continuous_id continuous_id
  · exact (isFamily_const L).continuous_levelPoint (fun _ => ha j)
      (continuous_const (y := (0 : ℝ))) (continuous_id.max continuous_const) continuous_id

/-- A cut word read with other names of the segments and other parameters of the two paths. -/
theorem IsCutSize.wordIsotopic_renamed (hc : L.IsCutSize a E p q δ)
    (hdb : ∀ j, L.dir (E.below j) 1 ≠ 0) (hda : ∀ j, L.dir (E.above j) 1 ≠ 0) {ι : Type}
    [Fintype ι] (σ : ι ≃ L.Crossing (L.height a)) :
    let e : ι → TangleEnd κ := fun k => L.crossingEnd (L.height a) (σ k)
    let b : ℝ → Level (ι ⊕ Fin E.event.src.length) := fun u i =>
      L.belowPath a E δ (p + u * (L.height a - p)) (Equiv.sumCongr σ (Equiv.refl _) i)
    let c : ℝ → Level (ι ⊕ Fin E.event.tgt.length) := fun u i =>
      L.abovePath a E δ (L.height a + u * (q - L.height a)) (Equiv.sumCongr σ (Equiv.refl _) i)
    WordIsotopic (levelEnds (Cluster.belowEnd e E.event) (b 0))
      (levelEnds (Cluster.aboveEnd e E.event) (c 1))
      (levelWord (Cluster.belowEnd e E.event) b 0 1 ++
          ((L.clusterAt a E δ).relabel σ).word e ++
        levelWord (Cluster.aboveEnd e E.event) c 0 1)
      (L.cutWord a E p q δ) := by
  intro e b c
  obtain ⟨hδ, hph, hhq, hv, hlb, hla⟩ := hc
  have hmb : MapsTo (fun u : ℝ => p + u * (L.height a - p)) (Icc 0 1) (Icc p (L.height a)) :=
    fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hma : MapsTo (fun u : ℝ => L.height a + u * (q - L.height a)) (Icc 0 1)
      (Icc (L.height a) q) := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have kb := (wordIsotopic_levelWord_relabel (Coupon := Coupon)
    (Cluster.belowEnd (L.crossingEnd (L.height a)) E.event)
    (Equiv.sumCongr σ (Equiv.refl _)) zero_le_one
    ((continuous_belowPath hdb).comp (by fun_prop :
      Continuous fun u : ℝ => p + u * (L.height a - p))).continuousOn
    fun u hu => hlb _ (hmb hu)).trans
    (wordIsotopic_levelWord_comp (φ := fun u : ℝ => p + u * (L.height a - p)) zero_le_one
      (by fun_prop) (fun x _ y _ hxy => by simp only; nlinarith)
      (continuous_belowPath hdb).continuousOn fun s hs => hlb s (by simpa using hs))
  have ka := (wordIsotopic_levelWord_relabel (Coupon := Coupon)
    (Cluster.aboveEnd (L.crossingEnd (L.height a)) E.event)
    (Equiv.sumCongr σ (Equiv.refl _)) zero_le_one
    ((continuous_abovePath hda).comp (by fun_prop :
      Continuous fun u : ℝ => L.height a + u * (q - L.height a))).continuousOn
    fun u hu => hla _ (hma hu)).trans
    (wordIsotopic_levelWord_comp (φ := fun u : ℝ => L.height a + u * (q - L.height a)) zero_le_one
      (by fun_prop) (fun x _ y _ hxy => by simp only; nlinarith)
      (continuous_abovePath hda).continuousOn fun s hs => hla s (by simpa using hs))
  have kc := hv.wordIsotopic_word_relabel (e := L.crossingEnd (L.height a)) σ
  rw [clusterAt_belowLevel hδ.le, clusterAt_aboveLevel hδ.le] at kc
  simp only [← Cluster.belowEnd_relabel, ← Cluster.aboveEnd_relabel, Function.comp_def, one_mul,
    zero_mul, add_zero, add_sub_cancel] at kb ka
  have all := (kb.append kc).append ka
  refine (all.trans (.of_eq all.isPath_right (by simp [cutWord]))).cast ?_ ?_
  · rw [← levelEnds_comp (Cluster.belowEnd (L.crossingEnd (L.height a)) E.event)
      (Equiv.sumCongr σ (Equiv.refl _)) (hlb p ⟨le_rfl, by linarith⟩),
      ← Cluster.belowEnd_relabel]
    simp [b, e]
  · rw [← levelEnds_comp (Cluster.aboveEnd (L.crossingEnd (L.height a)) E.event)
      (Equiv.sumCongr σ (Equiv.refl _)) (hla q ⟨by linarith, le_rfl⟩),
      ← Cluster.aboveEnd_relabel]
    simp [c, e]

end Cut

/-- The word of an edge with other names of the segments across it. -/
theorem IsFamily.wordIsotopic_edge {L : ℝ → Layout S} (hF : IsFamily L)
    (hL : ∀ t, (L t).IsAdmissible) {p : ℝ → ℝ} (hp : Continuous p)
    {ι : Type} [Fintype ι] (ρ : ι ≃ (L 0).Across (p 0)) {e : ι → TangleEnd κ}
    (he : (fun i => (L 0).acrossEnd (p 0) (ρ i)) = e) {γ : ℝ → Level ι}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (L t).levelPoint (ρ i).1 (p t) (p t) = γ t i)
    (hset : ∀ k t, ((L 0).pos ((L 0).lowNode k) 1 ≤ p 0 ∧ p 0 < (L 0).pos ((L 0).highNode k) 1) ↔
      ((L t).pos ((L t).lowNode k) 1 ≤ p t ∧ p t < (L t).pos ((L t).highNode k) 1))
    (hfree : ∀ t b, (L t).height b ≠ p t) :
    (∀ t ∈ Icc (0 : ℝ) 1, levelEnds e (γ t) = (L t).endsAt (p t)) ∧
      WordIsotopic (Coupon := Coupon) (levelEnds e (γ 0)) (levelEnds e (γ 1))
        (levelWord e γ 0 1) (edgeWord L p) := by
  have hk : ∀ (k : (L 0).Across (p 0)) t, (L t).dir k.1 1 ≠ 0 := fun k t =>
    dir_ne_zero_across (L := L t) ⟨k.1, (hset k.1 t).1 k.2⟩
  let τ : ∀ t, (L 0).Across (p 0) ≃ (L t).Across (p t) := fun t =>
    Equiv.subtypeEquivRight fun k => hset k t
  have hl : ∀ t, IsLevel fun k : (L 0).Across (p 0) => (L t).levelPoint k.1 (p t) (p t) := fun t =>
    have h := (hL t).isLevel_acrossLevel (hfree t)
    ⟨fun k k' e' => (τ t).injective (h.1 e'), fun k => h.2 (τ t k)⟩
  have hends : ∀ t ∈ Icc (0 : ℝ) 1, levelEnds ((L 0).acrossEnd (p 0))
      (fun k : (L 0).Across (p 0) => (L t).levelPoint k.1 (p t) (p t)) = levelEnds e (γ t) :=
    fun t ht => by rw [← levelEnds_comp _ ρ (hl t), he, funext (hγ t ht)]
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [← hends t ht, endsAt, ← levelEnds_comp ((L t).acrossEnd (p t)) (τ t)
      ((hL t).isLevel_acrossLevel (hfree t))]
    congr 1
    funext k
    exact (hF.segmentEnd_eq (hk k) t).symm
  · have hc : Continuous fun (t : ℝ) (k : (L 0).Across (p 0)) =>
        (L t).levelPoint k.1 (p t) (p t) :=
      continuous_pi fun k => hF.continuous_levelPoint (hk k) continuous_id hp hp
    have k := wordIsotopic_levelWord_relabel (Coupon := Coupon) ((L 0).acrossEnd (p 0)) ρ
      zero_le_one hc.continuousOn fun t _ => hl t
    rw [he, levelWord_congr (Coupon := Coupon) (γ' := γ) fun t ht => funext (hγ t ht)] at k
    exact k.cast (hends 0 (left_mem_Icc.2 zero_le_one)) (hends 1 (right_mem_Icc.2 zero_le_one))

/-- The word of an edge leads from the ends at its start to those at its end. -/
theorem IsFamily.isPath_edgeWord {L : ℝ → Layout S} (hF : IsFamily L)
    (hL : ∀ t, (L t).IsAdmissible) {p : ℝ → ℝ} (hp : Continuous p)
    (hset : ∀ k t, ((L 0).pos ((L 0).lowNode k) 1 ≤ p 0 ∧ p 0 < (L 0).pos ((L 0).highNode k) 1) ↔
      ((L t).pos ((L t).lowNode k) 1 ≤ p t ∧ p t < (L t).pos ((L t).highNode k) 1))
    (hfree : ∀ t b, (L t).height b ≠ p t) :
    IsPath ((L 0).endsAt (p 0)) (edgeWord L p) ((L 1).endsAt (p 1)) := by
  obtain ⟨he, hw⟩ := hF.wordIsotopic_edge hL hp (Equiv.refl _) rfl
    (γ := fun t k => (L t).levelPoint k.1 (p t) (p t)) (fun t _ k => rfl) hset hfree
  have := hw.isPath_right
  rwa [he 0 (left_mem_Icc.2 zero_le_one), he 1 (right_mem_Icc.2 zero_le_one)] at this

section Core

variable {L : ℝ → Layout S} (hF : IsFamily L)
  (hL : ∀ t, (L t).IsAdmissible) {a : S.EventNode} {p q : ℝ → ℝ}
  (hS : ∀ t, (L t).IsSlab a (p t) (q t)) (hp : Continuous p) (hq : Continuous q)
  (hq₁ : ∀ t, q t < 1)
include hF hL hS

theorem IsFamily.node_eventNode_iff (k : Fin S.numSegments) (t : ℝ) :
    ((L t).highNode k = Shape.eventNode a ↔ (L 0).highNode k = Shape.eventNode a) ∧
      ((L t).lowNode k = Shape.eventNode a ↔ (L 0).lowNode k = Shape.eventNode a) := by
  by_cases he : ∃ b, S.node k b = Shape.eventNode a
  · obtain ⟨b, hb⟩ := he
    have hk : ∀ t, (L t).dir k 1 ≠ 0 := fun t => (hS t).isSloped (hL t) k b hb
    have hn : (L t).dir k 1 < 0 ↔ (L 0).dir k 1 < 0 := by
      have := not_congr (hF.dir_pos_iff hk t)
      simp only [not_lt, le_iff_lt_or_eq] at this
      simpa [hk t, hk 0] using this
    rw [(L t).highNode_eq_iff (hk t), (L 0).highNode_eq_iff (hk 0), (L t).lowNode_eq_iff (hk t),
      (L 0).lowNode_eq_iff (hk 0), hF.dir_pos_iff hk t, hn]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · exact ⟨iff_of_false (fun e => he ⟨_, e⟩) fun e => he ⟨_, e⟩,
      iff_of_false (fun e => he ⟨_, e⟩) fun e => he ⟨_, e⟩⟩

theorem IsFamily.across_below_eq (k : Fin S.numSegments) (t : ℝ) :
    ((L 0).pos ((L 0).lowNode k) 1 ≤ p 0 ∧ p 0 < (L 0).pos ((L 0).highNode k) 1) ↔
      ((L t).pos ((L t).lowNode k) 1 ≤ p t ∧ p t < (L t).pos ((L t).highNode k) 1) := by
  rw [(hS t).across_below_iff (hL t), (hS 0).across_below_iff (hL 0),
    hF.crossing_iff_zero hS k t, (hF.node_eventNode_iff hL hS k t).1]

include hq₁ in
theorem IsFamily.across_above_eq (k : Fin S.numSegments) (t : ℝ) :
    ((L 0).pos ((L 0).lowNode k) 1 ≤ q 0 ∧ q 0 < (L 0).pos ((L 0).highNode k) 1) ↔
      ((L t).pos ((L t).lowNode k) 1 ≤ q t ∧ q t < (L t).pos ((L t).highNode k) 1) := by
  rw [(hS t).across_above_iff (hL t) (hq₁ t),
    (hS 0).across_above_iff (hL 0) (hq₁ 0),
    hF.crossing_iff_zero hS k t, (hF.node_eventNode_iff hL hS k t).2]

include hp hq hq₁

/-- The word of a moving slab, its legs cut at moving distances, slides along the two edges. -/
theorem IsFamily.wordIsotopic_cutWord {δ : ℝ → ℝ} (hδ : Continuous δ)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1,
      (L t).IsCutSize a ((L 0).eventAt a) (p t) (q t) (δ t)) :
    WordIsotopic ((L 0).endsAt (p 0)) ((L 1).endsAt (q 1))
      ((L 0).cutWord a ((L 0).eventAt a) (p 0) (q 0) (δ 0) ++ edgeWord L q)
      (edgeWord L p ++ (L 1).cutWord a ((L 0).eventAt a) (p 1) (q 1) (δ 1)) := by
  set E := (L 0).eventAt a with hE
  let h : ℝ → ℝ := fun t => (L t).height a
  have hh : Continuous h := hF.continuous_height a
  let ι := (L 0).Crossing (h 0)
  let e : ι → TangleEnd κ := (L 0).crossingEnd (h 0)
  let σ : ∀ t, ι ≃ (L t).Crossing (h t) := fun t =>
    Equiv.subtypeEquivRight fun k => (hF.crossing_iff_zero hS k t).symm
  have dc : ∀ (k : ι) t, (L t).dir k.1 1 ≠ 0 := fun k t =>
    ((L t).reaches_of_crossing (σ t k)).2
  have db : ∀ j t, (L t).dir (E.below j) 1 ≠ 0 := fun j t =>
    ((L 0).exists_end_below a j).elim fun b hb => (hS t).isSloped (hL t) _ b hb
  have da : ∀ j t, (L t).dir (E.above j) 1 ≠ 0 := fun j t =>
    ((L 0).exists_end_above a j).elim fun b hb => (hS t).isSloped (hL t) _ b hb
  have hσ : ∀ t k, (L t).crossingEnd (h t) (σ t k) = e k := fun t k => hF.segmentEnd_eq (dc k) t
  let sb : ℝ × ℝ → ℝ := fun x => p x.1 + x.2 * (h x.1 - p x.1)
  let sa : ℝ × ℝ → ℝ := fun x => h x.1 + x.2 * (q x.1 - h x.1)
  let B : ℝ × ℝ → Level (ι ⊕ Fin E.event.src.length) := fun x i =>
    (L x.1).belowPath a E (δ x.1) (sb x) (Equiv.sumCongr (σ x.1) (Equiv.refl _) i)
  let A : ℝ × ℝ → Level (ι ⊕ Fin E.event.tgt.length) := fun x i =>
    (L x.1).abovePath a E (δ x.1) (sa x) (Equiv.sumCongr (σ x.1) (Equiv.refl _) i)
  let C : ℝ → Cluster E.event ι := fun t => ((L t).clusterAt a E (δ t)).relabel (σ t)
  have hsb : Continuous sb := by fun_prop
  have hsa : Continuous sa := by fun_prop
  have ht1 : Continuous fun x : ℝ × ℝ => x.1 := continuous_fst
  have msb : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, sb x ∈ Icc (p x.1) (h x.1) := fun x hx => by
    have := (hS x.1).lt_height
    have := hx.2.1
    have := hx.2.2
    constructor <;> simp only [sb, h] at * <;> nlinarith
  have msa : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, sa x ∈ Icc (h x.1) (q x.1) := fun x hx => by
    have := (hS x.1).height_lt
    have := hx.2.1
    have := hx.2.2
    constructor <;> simp only [sa, h] at * <;> nlinarith
  have cb : Continuous B := by
    refine continuous_pi fun i => ?_
    rcases i with k | j
    · exact hF.continuous_levelPoint (dc k) ht1 hsb hsb
    · exact hF.continuous_levelPoint (db j) ht1
        (hsb.min ((hh.comp ht1).sub (hδ.comp ht1))) hsb
  have ca : Continuous A := by
    refine continuous_pi fun i => ?_
    rcases i with k | j
    · exact hF.continuous_levelPoint (dc k) ht1 hsa hsa
    · exact hF.continuous_levelPoint (da j) ht1
        (hsa.max ((hh.comp ht1).add (hδ.comp ht1))) hsa
  have lb : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (B x) := fun x hx =>
    have hl := (hcut x.1 hx.1).isLevel_below _ (msb x hx)
    ⟨fun i j e => (Equiv.injective _) (hl.1 e), fun i => hl.2 _⟩
  have la : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (A x) := fun x hx =>
    have hl := (hcut x.1 hx.1).isLevel_above _ (msa x hx)
    ⟨fun i j e => (Equiv.injective _) (hl.1 e), fun i => hl.2 _⟩
  have cc : Continuous C := by
    have hc : Continuous fun t => planeCoords ((L t).pos (Shape.eventNode a)) :=
      continuous_planeCoords.comp (hF.continuous_pos _)
    exact (continuous_pi fun k : ι => hF.continuous_levelPoint (dc k) continuous_id hh hh).prodMk
      (hc.prodMk ((continuous_pi fun j =>
        have := hF.continuous_levelPoint (db j) continuous_id (hh.sub hδ) hh
        (this.fst.sub hc).prodMk this.snd).prodMk (continuous_pi fun j =>
        have := hF.continuous_levelPoint (da j) continuous_id (hh.add hδ) hh
        (this.fst.sub hc).prodMk this.snd)))
  have vC : ∀ t ∈ Icc (0 : ℝ) 1, (C t).IsValid := fun t ht => (hcut t ht).isValid.relabel _
  have hBC : ∀ t ∈ Icc (0 : ℝ) 1, B (t, 1) = (C t).belowLevel := fun t ht => by
    rw [Cluster.belowLevel_relabel, clusterAt_belowLevel (hcut t ht).pos.le]
    simp [B, sb, h]
  have hAC : ∀ t ∈ Icc (0 : ℝ) 1, A (t, 0) = (C t).aboveLevel := fun t ht => by
    rw [Cluster.aboveLevel_relabel, clusterAt_aboveLevel (hcut t ht).pos.le]
    simp [A, sa, h]
  have key := wordIsotopic_event_square (Coupon := Coupon) (e := e) cb.continuousOn lb
    ca.continuousOn la cc.continuousOn vC hBC hAC
  have slab : ∀ t ∈ Icc (0 : ℝ) 1, WordIsotopic
      (levelEnds (Cluster.belowEnd e E.event) (B (t, 0)))
      (levelEnds (Cluster.aboveEnd e E.event) (A (t, 1)))
      (levelWord (Cluster.belowEnd e E.event) (fun u => B (t, u)) 0 1 ++ (C t).word e ++
        levelWord (Cluster.aboveEnd e E.event) (fun u => A (t, u)) 0 1)
      ((L t).cutWord a E (p t) (q t) (δ t)) := fun t ht => by
    have k := (hcut t ht).wordIsotopic_renamed (fun j => db j t) (fun j => da j t) (σ t)
    simp only [hσ, h] at k
    exact k
  -- the edges, indexed by the segments across them
  let ρ : ι ⊕ Fin E.event.src.length ≃ (L 0).Across (p 0) := belowEquiv (hL 0) (hS 0)
  let η : ι ⊕ Fin E.event.tgt.length ≃ (L 0).Across (q 0) :=
    aboveEquiv (hL 0) (hS 0) (hq₁ 0)
  have hρe : (fun i => (L 0).acrossEnd (p 0) (ρ i)) = Cluster.belowEnd e E.event :=
    funext (acrossEnd_belowEquiv (hL 0) (hS 0))
  have hηe : (fun i => (L 0).acrossEnd (q 0) (η i)) = Cluster.aboveEnd e E.event :=
    funext (acrossEnd_aboveEquiv (hL 0) (hS 0) (hq₁ 0))
  have hρB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (L t).levelPoint (ρ i).1 (p t) (p t) = B (t, 0) i :=
    fun t ht i => by
      have hle : p t ≤ (L t).height a - δ t := by linarith [(hcut t ht).lt_below]
      rcases i with k | j <;> simp [B, sb, belowPath, h, hle, ρ] <;> rfl
  have hηA : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (L t).levelPoint (η i).1 (q t) (q t) = A (t, 1) i :=
    fun t ht i => by
      have hle : (L t).height a + δ t ≤ q t := by linarith [(hcut t ht).lt_above]
      rcases i with k | j <;> simp [A, sa, abovePath, h, hle, η] <;> rfl
  have o : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨bρ, edgep⟩ := hF.wordIsotopic_edge hL hp ρ hρe (γ := fun t => B (t, 0)) hρB
    (fun k t => hF.across_below_eq hL hS k t) fun t b => (hS t).height_ne
      (left_mem_Icc.2 ((hS t).lt_height.le.trans (hS t).height_lt.le)) (hS t).lt_height.ne b
  obtain ⟨aη, edgeq⟩ := hF.wordIsotopic_edge hL hq η hηe (γ := fun t => A (t, 1)) hηA
    (fun k t => hF.across_above_eq hL hS hq₁ k t) fun t b => (hS t).height_ne
      (right_mem_Icc.2 ((hS t).lt_height.le.trans (hS t).height_lt.le)) (hS t).height_lt.ne' b
  exact ((((slab 0 o).append edgeq).symm.trans key).trans (edgep.append (slab 1 i))).cast
    (bρ 0 o) (aη 1 i)

end Core

/-- An edge that does not move has a trivial word. -/
theorem IsAdmissible.wordIsotopic_edgeWord_const {L : Layout S} (hL : L.IsAdmissible)
    {p : ℝ} (hp : ∀ a, L.height a ≠ p) :
    WordIsotopic (L.endsAt p) (L.endsAt p) (edgeWord (fun _ => L) fun _ => p) [] :=
  wordIsotopic_nil_of_const
    (isLevelWord_levelWord (Coupon := Coupon) (e := L.acrossEnd p)
      (γ := fun _ : ℝ => L.acrossLevel p) zero_le_one continuousOn_const
      fun _ _ => hL.isLevel_acrossLevel hp)
    (hL.isLevel_acrossLevel hp) fun _ _ => rfl

section Single

variable {L : Layout S} {a : S.EventNode} {p q : ℝ}

/-- The chosen cut of a slab is a slab size. -/
theorem IsAdmissible.isSlabSize_epsilon (hL : L.IsAdmissible)
    (hS : L.IsSlab a p q) : L.IsSlabSize a (L.eventAt a) p q
      (Classical.epsilon (L.IsSlabSize a (L.eventAt a) p q)) :=
  Classical.epsilon_spec (hL.exists_isSlabSize hS)

/-- A cut word leads from the ends at the start of the slab to those at its end. -/
theorem IsCutSize.isPath_cutWord {δ : ℝ} (hc : L.IsCutSize a (L.eventAt a) p q δ)
    (hL : L.IsAdmissible) (hS : L.IsSlab a p q) (hq : q < 1) :
    IsPath (L.endsAt p) (L.cutWord a (L.eventAt a) p q δ) (L.endsAt q) := by
  obtain ⟨hδ, hph, hhq, hv, hlb, hla⟩ := hc
  have pq : p ≤ q := hS.lt_height.le.trans hS.height_lt.le
  have hp' := hL.isLevel_acrossLevel (hS.height_ne (left_mem_Icc.2 pq) hS.lt_height.ne)
  have hq' := hL.isLevel_acrossLevel (hS.height_ne (right_mem_Icc.2 pq) hS.height_lt.ne')
  have h₁ := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event) hS.lt_height.le
    (continuous_belowPath fun j => (L.exists_end_below a j).elim
      fun b hb => hS.isSloped hL _ b hb).continuousOn hlb
  have h₂ := hv.isPath_word (e := L.crossingEnd (L.height a))
  rw [clusterAt_belowLevel hδ.le, clusterAt_aboveLevel hδ.le] at h₂
  have h₃ := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event) hS.height_lt.le
    (continuous_abovePath fun j => (L.exists_end_above a j).elim
      fun b hb => hS.isSloped hL _ b hb).continuousOn hla
  rw [endsAt, endsAt, ← levelEnds_comp _ (belowEquiv hL hS) hp',
    ← levelEnds_comp _ (aboveEquiv hL hS hq) hq',
    funext (acrossEnd_belowEquiv hL hS), funext (acrossEnd_aboveEquiv hL hS hq),
    ← funext (belowPath_start hL hS hph), ← funext (abovePath_end hL hS hq hhq)]
  exact (h₁.append h₂).append h₃

/-- The word of a slab leads from the ends at its start to those at its end. -/
theorem IsAdmissible.isPath_slabWord (hL : L.IsAdmissible)
    (hS : L.IsSlab a p q) (hq : q < 1) : IsPath (L.endsAt p) (L.slabWord p q a) (L.endsAt q) :=
  have h := hL.isSlabSize_epsilon hS
  (h.2 _ ⟨h.1, le_rfl⟩).isPath_cutWord hL hS hq

/-- Every cut of the legs near enough to the event gives the word of the slab. -/
theorem IsAdmissible.wordIsotopic_slabWord (hL : L.IsAdmissible)
    (hS : L.IsSlab a p q) (hq : q < 1) {δ : ℝ} (hδ : L.IsSlabSize a (L.eventAt a) p q δ) :
    WordIsotopic (L.endsAt p) (L.endsAt q) (L.slabWord p q a)
      (L.cutWord a (L.eventAt a) p q δ) := by
  set ε := Classical.epsilon (L.IsSlabSize a (L.eventAt a) p q) with hεdef
  have hε : L.IsSlabSize a (L.eventAt a) p q ε := hL.isSlabSize_epsilon hS
  have hcut : ∀ t ∈ Icc (0 : ℝ) 1,
      L.IsCutSize a (L.eventAt a) p q (ε + t * (δ - ε)) := fun t ht => by
    rcases le_total δ ε with h | h
    · exact hε.2 _ ⟨by nlinarith [hε.1, hδ.1, ht.1, ht.2], by nlinarith [ht.1]⟩
    · exact hδ.2 _ ⟨by nlinarith [hε.1, hδ.1, ht.1, ht.2], by nlinarith [ht.2]⟩
  have pq : p ≤ q := hS.lt_height.le.trans hS.height_lt.le
  have key := (isFamily_const L).wordIsotopic_cutWord (fun _ => hL) (fun _ => hS)
    continuous_const continuous_const (fun _ => hq)
    (δ := fun t => ε + t * (δ - ε)) (by fun_prop) hcut
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at key
  have np := hL.wordIsotopic_edgeWord_const
    (hS.height_ne (left_mem_Icc.2 pq) hS.lt_height.ne)
  have nq := hL.wordIsotopic_edgeWord_const
    (hS.height_ne (right_mem_Icc.2 pq) hS.height_lt.ne')
  have h₁ := (hε.2 ε ⟨hε.1, le_rfl⟩).isPath_cutWord hL hS hq
  have h₄ := (hδ.2 δ ⟨hδ.1, le_rfl⟩).isPath_cutWord hL hS hq
  have k₁ := nq.appendLeft h₁
  have k₂ := np.appendRight h₄
  rw [List.append_nil] at k₁
  rw [List.nil_append] at k₂
  exact k₁.symm.trans (key.trans k₂)

end Single

variable {L : ℝ → Layout S} (hF : IsFamily L)
  (hL : ∀ t, (L t).IsAdmissible) {a : S.EventNode} {p q : ℝ → ℝ}
  (hS : ∀ t, (L t).IsSlab a (p t) (q t)) (hp : Continuous p) (hq : Continuous q)
  (hq₁ : ∀ t, q t < 1)
include hF hL hS hp hq hq₁

/-- The word of a moving slab slides along its two edges. -/
theorem IsFamily.wordIsotopic_slabWord :
    WordIsotopic ((L 0).endsAt (p 0)) ((L 1).endsAt (q 1))
      ((L 0).slabWord (p 0) (q 0) a ++ edgeWord L q)
      (edgeWord L p ++ (L 1).slabWord (p 1) (q 1) a) := by
  obtain ⟨δ, hδ, hδs⟩ := hF.exists_isSlabSize hS hL hp hq
  have hcut : ∀ t ∈ Icc (0 : ℝ) 1, (L t).IsCutSize a ((L 0).eventAt a) (p t) (q t) δ :=
    fun t ht => hF.eventAt_eq (fun t => (hS t).isSloped (hL t)) t ▸ (hδs t ht).2 δ ⟨hδ, le_rfl⟩
  have key := hF.wordIsotopic_cutWord hL hS hp hq hq₁ (δ := fun _ => δ) continuous_const hcut
  have k₀ := (hL 0).wordIsotopic_slabWord (hS 0) (hq₁ 0) (hδs 0 (left_mem_Icc.2 zero_le_one))
  have k₁ := (hL 1).wordIsotopic_slabWord (hS 1) (hq₁ 1)
    (hδs 1 (right_mem_Icc.2 zero_le_one))
  rw [hF.eventAt_eq (fun t => (hS t).isSloped (hL t)) 1] at k₁
  have h₂ := hF.isPath_edgeWord hL hq (fun k t => hF.across_above_eq hL hS hq₁ k t)
    fun t => (hS t).height_ne
      (right_mem_Icc.2 ((hS t).lt_height.le.trans (hS t).height_lt.le)) (hS t).height_lt.ne'
  have h₃ := hF.isPath_edgeWord hL hp (fun k t => hF.across_below_eq hL hS k t)
    fun t => (hS t).height_ne
      (left_mem_Icc.2 ((hS t).lt_height.le.trans (hS t).height_lt.le)) (hS t).lt_height.ne
  exact (k₀.appendRight h₂).trans (key.trans (k₁.symm.appendLeft h₃))

end Layout

end Canon.Skein.RibbonLevel

end
