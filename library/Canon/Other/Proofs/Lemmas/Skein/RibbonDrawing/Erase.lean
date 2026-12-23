import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationErase
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.Component
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.Prepend
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.EraseColour
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedDrawing

/-!
# Erasing a colour in a drawing

A drawing of a closed graph whose slabs meet at quiet heights, without the ribbons of a colour
that no coupon has, is a drawing of the word without that colour.

## Main results

* `Canon.Skein.RibbonTangle.IsQuietWordPicture.eraseColour`
* `Canon.Skein.IsDrawing.eraseColour`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonTangle (Space restrict_ribbonSet Tangle)
open SlicedTangle (eraseEnds eraseSlice CouponsAvoid Erasure)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon} {δ : κ} {a b c : ℝ} {U : Set Space}

/-- The kept places of a line, in their order. -/
lemma exists_eraseEnds_index (δ : κ) (s : List (TangleEnd κ)) :
    ∃ g : Fin (eraseEnds δ s).length → Fin s.length, StrictMono g ∧
      (∀ j, (eraseEnds δ s).get j = s.get (g j)) ∧ ∀ i, (s.get i).1 ≠ δ → ∃ j, g j = i := by
  suffices ∀ {s s' : List (TangleEnd κ)}, Erasure δ s s' → ∃ g : Fin s'.length → Fin s.length,
      StrictMono g ∧ (∀ j, s'.get j = s.get (g j)) ∧ ∀ i, (s.get i).1 ≠ δ → ∃ j, g j = i from
    this (Erasure.canonical s)
  intro s s' e
  induction e with
  | nil => exact ⟨id, strictMono_id, fun _ => rfl, fun i => i.elim0⟩
  | drop h e ih =>
    obtain ⟨g, hg, hget, hcov⟩ := ih
    exact ⟨fun j => (g j).succ, fun i j hij => Fin.succ_lt_succ_iff.2 (hg hij), hget,
      Fin.cases (fun h' => absurd h h') fun i hi =>
        (hcov i hi).imp fun _ hj => congrArg Fin.succ hj⟩
  | keep h e ih =>
    obtain ⟨g, hg, hget, hcov⟩ := ih
    refine ⟨Fin.cases 0 fun j => (g j).succ, fun i j hij => ?_, Fin.cases rfl hget,
      Fin.cases (fun _ => ⟨0, rfl⟩) fun i hi => (hcov i hi).elim fun j hj =>
        ⟨j.succ, congrArg Fin.succ hj⟩⟩
    cases j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
      cases i using Fin.cases with
      | zero => exact Fin.succ_pos _
      | succ i => exact Fin.succ_lt_succ_iff.2 (hg (Fin.succ_lt_succ_iff.1 hij))

/-- At every point the ribbons have one colour. -/
def HasOneColour (P : SpacePicture κ Coupon) : Prop :=
  ∀ d ∈ P.ribbons, ∀ d' ∈ P.ribbons, d.framed.proj = d'.framed.proj → d.colour = d'.colour

/-- Strands have their colours up to their ends. -/
lemma IsStrands.colour_eq {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → Space} (h : IsStrands (P.restrict U) e lo hi γ) (hone : HasOneColour P)
    (harcs : P.IsOfArcs) {i : Fin n} (hi' : lo i < hi i) {y : ℝ} (hy : y ∈ Icc (lo i) (hi i))
    {d : RibbonPoint κ (𝓡 3) Space} (hd : d ∈ P.ribbons) (hdy : d.framed.proj = γ i y) :
    d.colour = (e i).1 := by
  obtain ⟨hcont, -, hset, hrib⟩ := h
  have hopen : γ i '' Ioo (lo i) (hi i) ⊆ colourSet P {(e i).1} := by
    rintro _ ⟨u, hu, rfl⟩
    have hm : γ i u ∈ (P.restrict U).ribbonSet :=
      hset ▸ mem_iUnion.2 ⟨i, u, Ioo_subset_Icc_self hu, rfl⟩
    obtain ⟨d', hd', e'⟩ := hm
    exact ⟨d', ⟨hd'.1, ((hrib d' hd').2 i u hu e').1⟩, e'⟩
  have hclosure : γ i y ∈ colourSet P {(e i).1} := by
    rw [← (isClosed_colourSet harcs _).closure_eq]
    refine closure_mono hopen (ContinuousOn.image_closure ?_ ⟨y, ?_, rfl⟩)
    · rw [closure_Ioo hi'.ne]
      exact hcont i
    · rwa [closure_Ioo hi'.ne]
  obtain ⟨d', ⟨hd', hc⟩, e'⟩ := hclosure
  exact (hone d hd d' hd' (hdy.trans e'.symm)).trans hc

/-- The strands of other colours, without the colour. -/
lemma IsStrands.eraseColour {n k : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → Space} (h : IsStrands (P.restrict U) e lo hi γ) (hone : HasOneColour P)
    (harcs : P.IsOfArcs) (hlt : ∀ i, lo i < hi i) (g : Fin k → Fin n) {e' : Fin k → TangleEnd κ}
    (he : ∀ j, e' j = e (g j)) (hg : ∀ j, (e' j).1 ≠ δ)
    (hcov : ∀ i, (e i).1 ≠ δ → ∃ j, g j = i) :
    IsStrands ((P.eraseColour δ).restrict U) e' (lo ∘ g) (hi ∘ g) fun j => γ (g j) := by
  obtain ⟨hcont, hh, hset, hrib⟩ := id h
  refine ⟨fun j => hcont (g j), fun j => hh (g j), Subset.antisymm ?_ (iUnion_subset fun j => ?_),
    fun d hd => ⟨(hrib d ⟨hd.1.1, hd.2⟩).1, fun j y hy hdy => ?_⟩⟩
  · rintro z ⟨d, ⟨⟨hd, hne⟩, hdU⟩, rfl⟩
    have hm : d.framed.proj ∈ (P.restrict U).ribbonSet := ⟨d, ⟨hd, hdU⟩, rfl⟩
    rw [hset] at hm
    obtain ⟨i, y, hy, e₀⟩ := mem_iUnion.1 hm
    obtain ⟨j, rfl⟩ := hcov i (h.colour_eq hone harcs (hlt i) hy hd e₀.symm ▸ hne)
    exact mem_iUnion.2 ⟨j, y, hy, e₀⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hm : γ (g j) y ∈ (P.restrict U).ribbonSet := hset ▸ mem_iUnion.2 ⟨g j, y, hy, rfl⟩
    obtain ⟨d, ⟨hd, hdU⟩, e₀⟩ := hm
    refine ⟨d, ⟨⟨hd, ?_⟩, hdU⟩, e₀⟩
    rw [h.colour_eq hone harcs (hlt _) hy hd e₀, ← he j]
    exact hg j
  · rw [he j]
    exact (hrib d ⟨hd.1.1, hd.2⟩).2 (g j) y hy hdy

/-- A region without strands of the colour loses nothing. -/
lemma IsStrands.eraseColour_restrict {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → Space} (h : IsStrands (P.restrict U) e lo hi γ) (hone : HasOneColour P)
    (harcs : P.IsOfArcs) (hlt : ∀ i, lo i < hi i) (hne : ∀ i, (e i).1 ≠ δ) :
    (P.eraseColour δ).restrict U = P.restrict U := by
  refine Prod.ext (Set.ext fun d => ⟨fun hd => ⟨hd.1.1, hd.2⟩, fun hd => ⟨⟨hd.1, ?_⟩, hd.2⟩⟩) rfl
  have hm : d.framed.proj ∈ (P.restrict U).ribbonSet := ⟨d, hd, rfl⟩
  rw [h.2.2.1] at hm
  obtain ⟨i, y, hy, e₀⟩ := mem_iUnion.1 hm
  rw [h.colour_eq hone harcs (hlt i) hy hd.1 e₀.symm]
  exact hne i

/-- Vertical strands without the colour are those of the other ends. -/
lemma IsVertical.eraseColour {s : List (TangleEnd κ)} (h : IsVertical (P.restrict U) s a b)
    (hone : HasOneColour P) (harcs : P.IsOfArcs) (hab : a < b) :
    IsVertical ((P.eraseColour δ).restrict U) (eraseEnds δ s) a b := by
  classical
  obtain ⟨hQ, γ, hγ, hord⟩ := h
  obtain ⟨g, hg, hget, hcov⟩ := exists_eraseEnds_index δ s
  refine ⟨hQ, _, hγ.eraseColour hone harcs (fun _ => hab) g hget (fun j => ?_) hcov,
    fun i j hij => hord _ _ (hg hij)⟩
  have := List.get_mem (eraseEnds δ s) j
  simpa using (List.mem_filter.1 this).2

/-- An elementary tangle without the colour is not changed. -/
lemma IsElementary.eraseColour_restrict {g : SlicedTangle.Generator κ Coupon}
    (h : IsElementary (P.restrict U) a b g) (hone : HasOneColour P) (harcs : P.IsOfArcs)
    (hne : ∀ e ∈ g.src ++ g.tgt, e.1 ≠ δ) : (P.eraseColour δ).restrict U = P.restrict U := by
  cases g with
  | crossing x y o =>
    obtain ⟨-, γ, m, hm, hγ, -⟩ := h
    exact hγ.eraseColour_restrict hone harcs (fun _ => hm.1.trans hm.2)
      (Fin.forall_fin_two.2 ⟨hne x (by simp [SlicedTangle.Generator.src]),
        hne y (by simp [SlicedTangle.Generator.src])⟩)
  | cup x =>
    obtain ⟨-, γ, m, hm, hγ, -⟩ := h
    exact hγ.eraseColour_restrict hone harcs (fun _ => hm.2)
      (Fin.forall_fin_two.2 ⟨hne x (by simp [SlicedTangle.Generator.tgt]),
        hne x.flip (by simp [SlicedTangle.Generator.tgt])⟩)
  | cap x =>
    obtain ⟨-, γ, m, hm, hγ, -⟩ := h
    exact hγ.eraseColour_restrict hone harcs (fun _ => hm.1)
      (Fin.forall_fin_two.2 ⟨hne x (by simp [SlicedTangle.Generator.src]),
        hne x.flip (by simp [SlicedTangle.Generator.src])⟩)
  | @coupon s t box =>
    obtain ⟨o, r, k, γ, -, hk, hao, hob, -, hγ, -⟩ := h
    refine hγ.eraseColour_restrict hone harcs (Fin.addCases (fun i => ?_) fun i => ?_)
      (Fin.addCases (fun i => ?_) fun i => ?_)
    · simpa using hao
    · simpa using hob
    · simpa using hne (s.get i) (List.mem_append_left _ (List.get_mem _ _))
    · simpa using hne (t.get i) (List.mem_append_right _ (List.get_mem _ _))

/-- An elementary tangle in which the colour takes part, no coupon, is without it a slab of
vertical strands. -/
lemma IsElementary.eraseColour_vertical {g : SlicedTangle.Generator κ Coupon}
    (h : IsElementary (P.restrict U) a b g) (hone : HasOneColour P) (harcs : P.IsOfArcs)
    (hg : ∀ ⦃s t⦄ (box : Coupon s t), g ≠ .coupon box)
    (hne : ¬ ∀ e ∈ g.src ++ g.tgt, e.1 ≠ δ) :
    IsVertical ((P.eraseColour δ).restrict U) (eraseEnds δ g.src) a b := by
  classical
  have hnil : ∀ {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → Space},
      IsStrands (P.restrict U) e lo hi γ → (∀ i, lo i < hi i) → (∀ i, (e i).1 = δ) →
      (P.restrict U).coupons = ∅ → ∀ s : List (TangleEnd κ), eraseEnds δ s = [] →
      IsVertical ((P.eraseColour δ).restrict U) (eraseEnds δ s) a b := by
    intro n e lo hi γ hγ hlt hall hQ s hs
    rw [hs]
    obtain ⟨h1, h2, h3, h4⟩ := hγ.eraseColour (δ := δ) hone harcs hlt
      (Fin.elim0 : Fin 0 → Fin n) (e' := fun i : Fin 0 => i.elim0) (fun j => j.elim0)
      (fun j => j.elim0) fun i hi => absurd (hall i) hi
    exact ⟨hQ, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0,
      h3.trans (by simp), fun d hd => ⟨(h4 d hd).1, fun i => i.elim0⟩⟩, fun i => i.elim0⟩
  cases g with
  | coupon box => exact absurd rfl (hg box)
  | cup x =>
    have hx : x.1 = δ := by
      by_contra hx
      exact hne (by
        simp [SlicedTangle.Generator.src, SlicedTangle.Generator.tgt, TangleEnd.flip, hx])
    obtain ⟨hQ, γ, m, hm, hγ, -⟩ := h
    exact hnil hγ (fun _ => hm.2) (Fin.forall_fin_two.2 ⟨hx, hx⟩) hQ _ rfl
  | cap x =>
    have hx : x.1 = δ := by
      by_contra hx
      exact hne (by
        simp [SlicedTangle.Generator.src, SlicedTangle.Generator.tgt, TangleEnd.flip, hx])
    obtain ⟨hQ, γ, m, hm, hγ, -⟩ := h
    exact hnil hγ (fun _ => hm.1) (Fin.forall_fin_two.2 ⟨hx, hx⟩) hQ _
      (by simp [eraseEnds, SlicedTangle.Generator.src, TangleEnd.flip, hx])
  | crossing x y o =>
    obtain ⟨hQ, γ, m, hm, hγ, -⟩ := h
    obtain ⟨f, hf, hget, hcov⟩ := exists_eraseEnds_index δ [x, y]
    have he : ∀ i : Fin 2, [x, y].get i = ![x, y] i := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    have hkeep : ∀ j, ((eraseEnds δ [x, y]).get j).1 ≠ δ := fun j => by
      simpa using (List.mem_filter.1 (List.get_mem (eraseEnds δ [x, y]) j)).2
    refine ⟨hQ, _, hγ.eraseColour hone harcs (fun _ => hm.1.trans hm.2) f
      (fun j => (hget j).trans (he _)) hkeep fun i hi => hcov i (by rwa [he i]), fun i j hij => ?_⟩
    have hi := congrArg Prod.fst (hget i) ▸ hkeep i
    have hj := congrArg Prod.fst (hget j) ▸ hkeep j
    have hlt : ((f i : Fin 2) : ℕ) < (f j : Fin 2) := hf hij
    have h2 : ((f j : Fin 2) : ℕ) < 2 := (f j).2
    rw [show f i = (⟨0, Nat.two_pos⟩ : Fin 2) from Fin.ext (by show ((f i : Fin 2) : ℕ) = 0; omega)]
      at hi
    rw [show f j = (⟨1, Nat.one_lt_two⟩ : Fin 2) from
      Fin.ext (by show ((f j : Fin 2) : ℕ) = 1; omega)] at hj
    exact absurd (by simp_all [SlicedTangle.Generator.src, SlicedTangle.Generator.tgt]) hne

/-- A slab of vertical strands below a word, on a regular level, joins it. -/
lemma IsWordPicture.prepend {w : List (SlicedTangle.Slice κ Coupon)} {s t : List (TangleEnd κ)}
    (hreg : IsRegularAt P c) (hac : a < c) (hcb : c ≤ b)
    (h₀ : IsVertical (P.restrict {z | z 1 ∈ Icc a c}) s a c) (hw : SlicedTangle.IsPath s w t)
    (h : IsWordPicture P w s c b) : IsWordPicture P w s a b := by
  cases w with
  | nil => exact h₀.join hreg hac hcb h
  | cons x w =>
    obtain ⟨c', hc', hx, hrest⟩ := h
    obtain rfl := hw.1
    exact ⟨c', ⟨hac.trans hc'.1, hc'.2⟩, hx.prepend hreg hac hc'.1.le h₀, hrest⟩

namespace RibbonTangle

variable {G : Tangle κ Coupon}

/-- A point of the strands has one colour. -/
lemma hasOneColour_ofGraph (G : Tangle κ Coupon) : HasOneColour (RibbonPicture.ofGraph G) := by
  intro d hd d' hd' h
  obtain ⟨e, t, ht, -, -, -, hp, -, hc⟩ := exists_of_mem_ribbons G hd
  obtain ⟨e', t', ht', -, -, -, hp', -, hc'⟩ := exists_of_mem_ribbons G hd'
  obtain ⟨rfl, -⟩ := curve_injOn G ht ht' (hp.symm.trans (h.trans hp'))
  exact hc.trans hc'.symm

/-- A quiet height is regular, also without a colour. -/
lemma isRegularAt_eraseColour (hG : G.numEnds = 0) (hflat : HasFlatCoupons G) {y : ℝ}
    (hy : IsQuiet G y) (δ : κ) : IsRegularAt ((RibbonPicture.ofGraph G).eraseColour δ) y := by
  rintro d ⟨hd, hne⟩ hdy
  obtain ⟨e, t, ht, r, hr, -, hp, hv, hc⟩ := exists_of_mem_ribbons G hd
  have hspeed : speed G e t 1 ≠ 0 := fun h0 =>
    hy.1 ⟨(e, t), ⟨ht, h0⟩, (congrArg (· 1) hp).symm.trans hdy⟩
  refine ⟨by rw [hv]; exact mul_ne_zero hr.ne' hspeed, fun W hW => ?_⟩
  have hdom : G.domain e ∈ 𝓝 t := by
    rcases e with i | i
    · exact univ_mem
    · have hend : ∀ b : Fin 2, ((b : ℕ) : ℝ) ≠ t := fun b hb => by
        rcases hε : G.endpoint (i, b) with ⟨k, q⟩ | k
        · obtain ⟨-, -, hq, -⟩ := G.attached i b k q hε
          refine hy.2.2 k ?_
          rw [← hdy, hp, ← hb, show G.curve (.inr i) ((b : ℕ) : ℝ) = _ from hq]
          exact port_height_mem hflat k q
        · exact (Fin.cast hG k).elim0
      exact Icc_mem_nhds (lt_of_le_of_ne ht.1 (by simpa using hend 0))
        (lt_of_le_of_ne ht.2 (fun h => hend 1 (by simpa using h.symm)))
  have hder : HasDerivAt (fun u => G.curve e u 1) (speed G e t 1) t :=
    (hasDerivWithinAt_coord G e 1 (paramSet_subset G e ht)).hasDerivAt hdom
  have hWt : ∀ᶠ u in 𝓝 t, u ∈ G.domain e ∧ G.curve e u ∈ W ∧
      (0 < speed G e u 1 ↔ 0 < speed G e t 1) := by
    have hs : ContinuousAt (fun u => speed G e u 1) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt.comp
        ((continuousOn_speed G e).continuousAt hdom)
    have hcur : ∀ᶠ u in 𝓝 t, G.curve e u ∈ W :=
      ((continuousOn_curve G e).continuousAt hdom).eventually_mem (hp ▸ hW)
    rcases lt_or_gt_of_ne hspeed with h | h
    · filter_upwards [hdom, hcur, hs.eventually_lt continuousAt_const h] with u h1 h2 h3
      exact ⟨h1, h2, iff_of_false h3.not_gt h.not_gt⟩
    · filter_upwards [hdom, hcur, continuousAt_const.eventually_lt hs h] with u h1 h2 h3
      exact ⟨h1, h2, iff_of_true h3 h⟩
  obtain ⟨u, ⟨hu, huW, hus⟩, hlt⟩ : ∃ u, (u ∈ G.domain e ∧ G.curve e u ∈ W ∧
      (0 < speed G e u 1 ↔ 0 < speed G e t 1)) ∧ G.curve e u 1 < G.curve e t 1 := by
    have hsl := hasDerivAt_iff_tendsto_slope.1 hder
    rcases lt_or_gt_of_ne hspeed with h | h
    · refine (((hWt.filter_mono nhdsWithin_le_nhds).and ?_) :
        ∀ᶠ u in 𝓝[>] t, _ ∧ G.curve e u 1 < G.curve e t 1).exists
      filter_upwards [(hsl.mono_left (nhdsWithin_mono t fun u (hu : t < u) => hu.ne')).eventually
        (gt_mem_nhds h), self_mem_nhdsWithin] with u h1 h2
      rw [slope_def_field, div_neg_iff] at h1
      have h2' : t < u := h2
      rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩ <;> linarith
    · refine (((hWt.filter_mono nhdsWithin_le_nhds).and ?_) :
        ∀ᶠ u in 𝓝[<] t, _ ∧ G.curve e u 1 < G.curve e t 1).exists
      filter_upwards [(hsl.mono_left (nhdsWithin_mono t fun u (hu : u < t) => hu.ne)).eventually
        (lt_mem_nhds h), self_mem_nhdsWithin] with u h1 h2
      rw [slope_def_field, div_pos_iff] at h1
      have h2' : u < t := h2
      rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩ <;> linarith
  refine ⟨ribbonPointAt G e u, ⟨⟨e, u, hu, 1, one_pos, ?_⟩, fun h => hne (hc.trans h)⟩, huW, ?_,
    hc.symm, ?_⟩
  · simp [ribbonPointAt]
  · rw [← hdy, hp]
    exact hlt
  · rw [hv]
    show (0 < speed G e u 1) ↔ _
    rw [hus]
    exact ⟨mul_pos hr, fun h => (pos_iff_pos_of_mul_pos h).1 hr⟩

/-- **A word in slabs meeting at quiet heights, without a colour, is the picture without it.** -/
theorem IsQuietWordPicture.eraseColour (hG : G.numEnds = 0) (hflat : HasFlatCoupons G) :
    ∀ {w : List (SlicedTangle.Slice κ Coupon)} {s t : List (TangleEnd κ)} {a b : ℝ},
      SlicedTangle.IsPath s w t → CouponsAvoid δ w → a < b → IsQuietWordPicture G w s a b →
        IsWordPicture ((RibbonPicture.ofGraph G).eraseColour δ) (w.filterMap (eraseSlice δ))
          (eraseEnds δ s) a b
  | [], _, _, _, _, _, _, hab, h =>
    IsVertical.eraseColour h (hasOneColour_ofGraph G) (RibbonPicture.isOfArcs_ofGraph G) hab
  | x :: w, _, _, a, b, hp, hw, _, ⟨c, hc, hq, hx, hrest⟩ => by
    classical
    obtain ⟨rfl, hp'⟩ := hp
    have hone := hasOneColour_ofGraph G
    have harcs := RibbonPicture.isOfArcs_ofGraph G
    have hw' : CouponsAvoid δ w := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    have ih := IsQuietWordPicture.eraseColour hG hflat hp' hw' hc.2 hrest
    have hpath := SlicedTangle.IsPath.erase hp' hw'
    obtain ⟨p, q, hpc, hqc, hpq, hz, hl, hm, hr⟩ := hx
    have hpts : ((RibbonPicture.ofGraph G).eraseColour δ).points ⊆
        (RibbonPicture.ofGraph G).points :=
      union_subset_union_left _ (image_mono fun d hd => hd.1)
    have hl' := hl.eraseColour (δ := δ) hone harcs hc.1
    have hr' := hr.eraseColour (δ := δ) hone harcs hc.1
    by_cases hgen : ∀ e ∈ x.gen.src ++ x.gen.tgt, e.1 ≠ δ
    · rw [List.filterMap_cons_some (show eraseSlice δ x = some _ from if_pos hgen)]
      refine ⟨c, hc, ⟨p, q, hpc, hqc, hpq, fun z hz' => hz z (hpts hz'), hl', ?_, hr'⟩, ?_⟩
      · rw [hm.eraseColour_restrict hone harcs hgen]
        exact hm
      · convert ih using 1
        show _ ++ (x.gen.tgt ++ _) = _
        rw [x.eraseEnds_tgt_eq, SlicedTangle.eraseEnds_eq_self δ fun e he =>
          hgen e (List.mem_append_right _ he)]
    · have hg := hw.ne_coupon List.mem_cons_self hgen
      rw [List.filterMap_cons_none (show eraseSlice δ x = none from if_neg hgen)]
      have hmid := hm.eraseColour_vertical hone harcs hg hgen
      have e : eraseEnds δ x.src = eraseEnds δ x.tgt := by
        rw [x.eraseEnds_src_eq, x.eraseEnds_tgt_eq, SlicedTangle.eraseEnds_gen_eq x.gen hg hgen]
      rw [e]
      refine IsWordPicture.prepend (isRegularAt_eraseColour hG hflat hq δ) hc.1 hc.2.le ?_ hpath ih
      rw [← e, x.eraseEnds_src_eq]
      refine (congrArg (IsVertical · _ _ _) (RibbonPicture.restrict_congr _ fun z hz' => ?_)).mp
        (hl'.append (hmid.append hr' ?_) ?_)
      · simp only [mem_union, mem_ofPred_eq]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact h
        · intro hI
          obtain ⟨h1, h2⟩ := hz z (hpts hz') hI
          rcases lt_or_gt_of_ne h1 with h' | h'
          · exact .inl ⟨hI, h'⟩
          rcases lt_or_gt_of_ne h2 with h'' | h''
          exacts [.inr (.inl ⟨hI, h', h''⟩), .inr (.inr ⟨hI, h''⟩)]
      · rintro u ⟨-, -, hu⟩ v ⟨-, hv⟩ he
        rw [← he] at hv
        linarith
      · rintro u ⟨hu1, hu⟩ v (⟨-, hv, -⟩ | ⟨-, hv⟩) he <;> rw [← he] at hv
        · linarith
        · linarith [hpq _ hu1]

end RibbonTangle

/-- **A drawing with quiet levels, without a colour that no coupon has, is the drawing of the
word without it.** -/
theorem IsDrawing.eraseColour {G : Tangle κ Coupon} {d : SlicedTangle κ Coupon [] []}
    (hd : IsDrawing (RibbonPicture.ofGraph G) d) (hG : G.numEnds = 0)
    (hflat : RibbonTangle.HasFlatCoupons G)
    (hq : RibbonTangle.IsQuietWordPicture G d.slices [] (-1) 1) (hedge : ∀ i, G.edgeColour i ≠ δ)
    (hav : CouponsAvoid δ d.slices) :
    IsDrawing (RibbonPicture.ofGraph (G.eraseColour δ))
      (⟨d.slices.filterMap (eraseSlice δ), SlicedTangle.IsPath.erase d.isPath hav⟩ :
        SlicedTangle κ Coupon (eraseEnds δ []) (eraseEnds δ [])) := by
  rw [RibbonPicture.ofGraph_eraseColour G δ hedge]
  refine ⟨fun z hz => hd.1 z (union_subset_union_left _ (image_mono fun d hd => hd.1) hz),
    hq.eraseColour hG hflat d.isPath hav (by norm_num), ?_⟩
  rw [← RibbonPicture.ofGraph_eraseColour G δ hedge]
  exact RibbonPicture.isOfArcs_ofGraph _

end Canon.Skein

end
