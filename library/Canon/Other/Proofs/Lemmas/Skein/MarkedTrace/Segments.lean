import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndReorder
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Reheight
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.TriangleValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Existence
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.TriangleEdges

/-!
# The segments of a levelled diagram

A normal diagram stays normal with new heights that tell apart its points on each interior edge.
In a levelled diagram, with points above one half told apart by height and the lower points of a
face with a boundary side ordered alike on the two other sides, the segments in each piece have
an order in which the upper ones, and in such faces all of them, pass one above the other and
above the rest.

## Main results

* `Canon.SurfaceGluing.IsNormal.exists_isNormal_of_heights`
* `Canon.SurfaceGluing.IsNormal.exists_segmentOrder`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

open Skein

namespace SurfaceGluing.IsNormal

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}

/-- An embedded diagram with the shadow of a normal one, transverse where it is and with
different heights at different points on each interior edge, is normal. -/
theorem exists_isNormal_of_heights (h : G.IsNormal Tp α β) (hG : G.IsCompatible T Tp π)
    {α' : Tangle S.punctured} (hd : α'.IsEmbeddedDiagram)
    (hsh : Prod.fst '' α'.image = Prod.fst '' α.image)
    (htr : ∀ b r, IsTransverseAt b r α.strands → IsTransverseAt b r α'.strands)
    (hinj : ∀ e, ¬T.gluing.IsBoundaryEdge e →
      InjOn Prod.snd {z ∈ α'.image | (z.1 : S.carrier) ∈ (T.edge e).inner}) :
    ∃ β', G.IsNormal Tp α' β' := by
  obtain ⟨b, hb, hzero⟩ := G.exists_levelBands
  have hcuts := mem_offCut_of_cutBands hzero
  have hα := isAdmissible_of_isPreimage hb hcuts (fun c => ⟨c, (hzero c).subset⟩)
    (fun k x c y hx hxc hy => hG.exists_sameBoundaryEdge_over hx hxc hy) h.isPreimage
  have hadm : IsAdmissible b (fun _ => 0) α'.strands := fun d =>
    { transverse := htr _ _ (hα d).transverse
      upright := fun c t ht _ => by
        cases c
        exacts [hd.1 _ t, hd.2.1 _ t ht]
      heights := fun c c' s hs s' hs' hx hx' e => by
        obtain ⟨j, hj⟩ := hG.2.2 d
        have hj' : ¬T.gluing.IsBoundaryEdge j := fun hbd => by
          have hx₀ : ((α'.strands c s).proj.1 : S.carrier) ∈ (T.edge j).inner :=
            hj ▸ (hzero d).subset hx
          exact Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
            (G.cutArc_isInterior d (hj.symm.subset hx₀)) ((T.gluing_isBoundaryEdge_iff _).1 hbd hx₀)
        refine α'.isTangle_strands.sameTime_of_proj_eq hs hs' (hinj j hj' ?_ ?_ e)
        exacts [⟨⟨_, strands_mem_support hs, rfl⟩, hj ▸ (hzero d).subset hx⟩,
          ⟨⟨_, strands_mem_support hs', rfl⟩, hj ▸ (hzero d).subset hx'⟩] }
  obtain ⟨β', hβ'⟩ := exists_isPreimage_of_isAdmissible hb hcuts
    (fun k x y hs hp hc => hG.eq_of_sameBoundaryEdge hs hp hc) hadm
  exact ⟨β', h.of_shadow_eq hsh hd hβ'⟩

/-- The height along a segment of a diagram. -/
private theorem continuousOn_height (γ : Tangle S.punctured) (i : Fin γ.numArcs) :
    ContinuousOn (fun t => (γ.arc i t).height) (Icc 0 1) :=
  (contMDiff_height.comp_contMDiffOn (γ.isTangleBand.smooth i)).continuousOn

/-- **The order of the segments of a levelled diagram.** The upper segments, and in faces with a
boundary side all segments, run one above the other and above all others. -/
theorem exists_segmentOrder (h : G.IsNormal Tp α β) (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π)
    (hbdry : ∀ z ∈ α.image, (𝓡∂ 2).IsBoundaryPoint z.1 → 1 / 2 < z.2)
    (hhalf : ∀ z ∈ α.image, z.2 ≠ 1 / 2)
    (htop : ∀ z ∈ α.image, ∀ z' ∈ α.image, 1 / 2 < z.2 → z.2 = z'.2 → z = z')
    (hlow : ∀ k, (∃ e, T.gluing.IsBoundaryEdge (π k e)) → ∀ p q : (β k).End,
      (∀ b, ((β k).endPoint (p.1, b)).height < 1 / 2) →
      (∀ b, ((β k).endPoint (q.1, b)).height < 1 / 2) →
      (Tp k).endEdge (β k) p = (Tp k).endEdge (β k) q →
      (∀ b, ¬T.gluing.IsBoundaryEdge (π k ((Tp k).endEdge (β k) (p.1, b)))) →
      (∀ b, ¬T.gluing.IsBoundaryEdge (π k ((Tp k).endEdge (β k) (q.1, b)))) →
      ((β k).endPoint p).height < ((β k).endPoint q).height →
      ((β k).endPoint (p.1, !p.2)).height < ((β k).endPoint (q.1, !q.2)).height) :
    ∃ (upper raised b : ∀ k, Fin (β k).numArcs → Bool) (r : ∀ k, Fin (β k).numArcs → ℤ),
      (∀ k, Function.Injective (r k)) ∧
      (∀ k i, ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β k) (i, b k i) ∧
        (Tp k).side f n = (Tp k).endEdge (β k) (i, !b k i)) ∧
      (∀ k i, upper k i = true → raised k i = true) ∧
      (∀ k p k' p', G.thickProj k ((β k).endPoint p).proj =
        G.thickProj k' ((β k').endPoint p').proj → upper k p.1 = upper k' p'.1) ∧
      (∀ k p, T.gluing.IsBoundaryEdge (π k ((Tp k).endEdge (β k) p)) → upper k p.1 = true) ∧
      (∀ k e, T.gluing.IsBoundaryEdge (π k e) → ∀ i, raised k i = true) ∧
      ∀ k i j, raised k j = true → (raised k i = true → r k i < r k j) →
        (β k).IsBelow i j := by
  classical
  have hd : ∀ k, (β k).IsEmbeddedDiagram := fun k =>
    h.isPreimage.isEmbeddedDiagram h.isEmbeddedDiagram k
  have hmem : ∀ k i, ∀ t ∈ Icc (0 : ℝ) 1, G.thickProj k ((β k).arc i t).proj ∈ α.image :=
    fun k i t ht => ⟨_, (h.isPreimage k).subset (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)),
      rfl⟩
  let ht₀ : ∀ k, Fin (β k).numArcs → Bool → ℝ := fun k i x => ((β k).endPoint (i, x)).height
  -- a segment stays on one side of one half
  have hside : ∀ k i x, 1 / 2 < ht₀ k i false ↔ 1 / 2 < ht₀ k i x := fun k i x => by
    cases x
    · rfl
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, ((β k).arc i t).height ≠ 1 / 2 :=
      fun t ht => hhalf _ (hmem k i t ht)
    constructor <;> intro hlt <;> by_contra hle
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one (continuousOn_height (β k) i)
        ⟨not_lt.1 hle, hlt.le⟩
      exact hne t ht e
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one (continuousOn_height (β k) i)
        ⟨not_lt.1 hle, hlt.le⟩
      exact hne t ht e
  let upper : ∀ k, Fin (β k).numArcs → Bool := fun k i => decide (1 / 2 < ht₀ k i false)
  have hupper : ∀ k (p : (β k).End),
      upper k p.1 = true ↔ 1 / 2 < ((β k).endPoint p).height := fun k p => by
    simp only [upper, decide_eq_true_eq]
    exact hside k p.1 p.2
  have hlower : ∀ k (p : (β k).End), upper k p.1 ≠ true → ((β k).endPoint p).height < 1 / 2 :=
    fun k p hp => lt_of_le_of_ne (not_lt.1 fun h' => hp ((hupper k p).2 h'))
      (hhalf _ (hmem k p.1 _ (endTime_mem p.2)))
  have hbd : ∀ k p, T.gluing.IsBoundaryEdge (π k ((Tp k).endEdge (β k) p)) →
      upper k p.1 = true := fun k p he => (hupper k p).2 <| hbdry _
    (hmem k p.1 _ (endTime_mem p.2))
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 ((T.gluing_isBoundaryEdge_iff _).1 he
        ((hG.1 k _).subset ⟨_, (Tp k).endOnEdge_endEdge (β k) p, rfl⟩)))
  let raised : ∀ k, Fin (β k).numArcs → Bool := fun k i =>
    upper k i || decide (∃ e, T.gluing.IsBoundaryEdge (π k e))
  choose b hb using fun k i => IdealTriangulation.exists_side_succ_of_ne (htri k) (Tp k)
    ((Tp k).endEdge (β k)) (h.endEdge_ne k i)
  -- the lower segments of a face with a boundary side run between the two other sides
  have hmid : ∀ k, (∃ e, T.gluing.IsBoundaryEdge (π k e)) → ∀ i j, upper k i ≠ true →
      upper k j ≠ true → ∀ x, (Tp k).endEdge (β k) (i, xor x (b k i)) =
        (Tp k).endEdge (β k) (j, xor x (b k j)) := by
    intro k ⟨e₀, he₀⟩ i j hi hj x
    obtain ⟨hF, hinj⟩ := (htri k).numFaces_eq_one_and_side_injective (Tp k)
    have : Subsingleton (Fin (Tp k).numFaces) := hF ▸ inferInstance
    obtain ⟨⟨f₀, m⟩, hm⟩ := (Tp k).gluing.exists_side_eq e₀
    obtain ⟨f, n, hn₁, hn⟩ := hb k i
    obtain ⟨f', n', hn₁', hn'⟩ := hb k j
    obtain rfl := Subsingleton.elim f f₀
    obtain rfl := Subsingleton.elim f' f
    have key : ∀ {i : Fin (β k).numArcs} {y : Bool} {n : Fin 3}, upper k i ≠ true →
        (Tp k).side f' n = (Tp k).endEdge (β k) (i, y) → n ≠ m := fun {i y n} hi hn e =>
      hi (hbd k (i, y) (by
        rw [← hn, e]
        exact (congrArg (fun e => T.gluing.IsBoundaryEdge (π k e)) hm).mpr he₀))
    have hnn : n = n' := (show ∀ a c m : Fin 3, a ≠ m → a + 1 ≠ m → c ≠ m → c + 1 ≠ m → a = c by
      decide) n n' m (key hi hn) (key hi hn₁) (key hj hn') (key hj hn₁')
    subst hnn
    cases x
    · simp only [Bool.false_xor]
      exact hn₁.symm.trans hn₁'
    · simp only [Bool.true_xor]
      exact hn.symm.trans hn'
  -- the middle of the heights of an upper segment, the height of the first end of a lower one
  let key : ∀ k, Fin (β k).numArcs → ℝ := fun k i =>
    if upper k i = true then (ht₀ k i false + ht₀ k i true) / 2 else ht₀ k i (!b k i)
  let lx : ∀ k, Fin (β k).numArcs → ℝ ×ₗ Fin (β k).numArcs := fun k i => toLex (key k i, i)
  let r : ∀ k, Fin (β k).numArcs → ℤ := fun k i =>
    (({j | lx k j < lx k i} : Finset (Fin (β k).numArcs)).card : ℤ)
  have hr : ∀ k i j, lx k i < lx k j → r k i < r k j := fun k i j hij => by
    refine Int.ofNat_lt.2 (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun l hl => ?_).2
      ⟨i, by simp [hij], by simp⟩))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact hl.trans hij
  have hkey : ∀ k i j, r k i < r k j → i ≠ j ∧ key k i ≤ key k j := fun k i j hij => by
    rcases lt_trichotomy (lx k i) (lx k j) with hl | hl | hl
    · refine ⟨fun e => absurd (e ▸ hij) (lt_irrefl _), ?_⟩
      rcases Prod.Lex.toLex_lt_toLex.1 hl with hk | ⟨hk, -⟩
      exacts [hk.le, hk.le]
    · exact absurd hij (by simp [r, hl])
    · exact absurd hij (hr k j i hl).not_gt
  -- an upper height at an interior time is taken only once
  have honce : ∀ k i j, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      1 / 2 < ((β k).arc i t).height → ((β k).arc i t).height = ((β k).arc j s).height →
      i = j := fun k i j t ht s hs hlt e => by
    have hit := Ioo_subset_Icc_self ht
    have e₁ := congrArg Prod.fst (htop _ (hmem k i t hit) _ (hmem k j s hs) hlt e)
    have hint := (β k).isTangleBand.arc_interior i t ht
    have := G.injective_off_cut ⟨k, ((β k).arc i t).proj.1⟩ ⟨k, ((β k).arc j s).proj.1⟩ e₁
      fun c hc => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint
        ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
          ((G.fibre_cut _ ⟨c, hc⟩).2 ⟨k, _⟩ rfl))
    exact ((hd k).2.2.2.2 i j t hit s hs (eq_of_heq (Sigma.mk.inj this).2)).1
  -- the height intervals of the upper segments do not overlap
  let lo : ∀ k, Fin (β k).numArcs → ℝ := fun k i => min (ht₀ k i false) (ht₀ k i true)
  let hi : ∀ k, Fin (β k).numArcs → ℝ := fun k i => max (ht₀ k i false) (ht₀ k i true)
  have hattain : ∀ k i y, lo k i < y → y < hi k i →
      ∃ t ∈ Ioo (0 : ℝ) 1, ((β k).arc i t).height = y := fun k i y h₁ h₂ => by
    rcases le_total (ht₀ k i false) (ht₀ k i true) with hle | hle
    · simp only [lo, hi, min_eq_left hle, max_eq_right hle] at h₁ h₂
      exact intermediate_value_Ioo zero_le_one (continuousOn_height (β k) i) ⟨h₁, h₂⟩
    · simp only [lo, hi, min_eq_right hle, max_eq_left hle] at h₁ h₂
      exact intermediate_value_Ioo' zero_le_one (continuousOn_height (β k) i) ⟨h₁, h₂⟩
  have hapart : ∀ k i j, upper k i = true → upper k j = true → i ≠ j →
      hi k i ≤ lo k j ∨ hi k j ≤ lo k i := by
    intro k i j hui huj hij
    by_contra! hover
    have hlo : ∀ l, upper k l = true → 1 / 2 < lo k l := fun l hl =>
      lt_min ((hupper k (l, false)).1 hl) ((hupper k (l, true)).1 hl)
    have hlohi : ∀ l, lo k l ≤ hi k l := fun l => min_le_max
    -- of two overlapping intervals one contains a height of the other inside
    have hclash : ∀ i j, upper k i = true → i ≠ j → ∀ y, lo k i < y → y < hi k i →
        (∃ s ∈ Icc (0 : ℝ) 1, ((β k).arc j s).height = y) → False :=
      fun i j hui hij y h₁ h₂ ⟨s, hs, e⟩ => by
        obtain ⟨t, ht, et⟩ := hattain k i y h₁ h₂
        exact hij (honce k i j t ht s hs (et ▸ (hlo i hui).trans h₁) (et.trans e.symm))
    have hend : ∀ l, ∃ s ∈ Icc (0 : ℝ) 1, ((β k).arc l s).height = lo k l := fun l => by
      rcases min_choice (ht₀ k l false) (ht₀ k l true) with e | e
      exacts [⟨_, endTime_mem false, e.symm⟩, ⟨_, endTime_mem true, e.symm⟩]
    rcases lt_trichotomy (lo k i) (lo k j) with hlt | heq | hlt
    · exact hclash i j hui hij _ hlt hover.1 (hend j)
    · obtain ⟨y, hy₁, hy₂⟩ := exists_between
        (lt_min (show lo k i < hi k i by linarith [hover.2]) (show lo k i < hi k j from hover.2))
      obtain ⟨s, hs, es⟩ := hattain k j y (heq ▸ hy₁) (hy₂.trans_le (min_le_right _ _))
      exact hclash i j hui hij y hy₁ (hy₂.trans_le (min_le_left _ _))
        ⟨s, Ioo_subset_Icc_self hs, es⟩
    · exact hclash j i huj hij.symm _ hlt hover.2 (hend i)
  refine ⟨upper, raised, b, r, fun k i j e => ?_, hb, fun k i hu => by simp [raised, hu],
    fun k p k' p' e => ?_, hbd, fun k e he i => by
      simp only [raised, Bool.or_eq_true, decide_eq_true_eq]
      exact .inr ⟨e, he⟩,
    fun k i j hrj hlt => ⟨?_, ?_⟩⟩
  · rcases lt_trichotomy (lx k i) (lx k j) with hl | hl | hl
    exacts [absurd e (hr k i j hl).ne, (Prod.mk.inj (toLex.injective hl)).2,
      absurd e.symm (hr k j i hl).ne]
  · rw [Bool.eq_iff_iff, hupper, hupper]
    exact (congrArg (fun z : S.punctured × ℝ => 1 / 2 < z.2) e).to_iff
  · intro s hs t ht e
    obtain ⟨rfl, -⟩ := (hd k).2.2.2.2 i j s hs t ht e
    exact absurd (hlt hrj) (lt_irrefl _)
  · intro x y hxy
    have hne : i ≠ j := fun e => absurd (hlt (e ▸ hrj)) (by simp [e])
    have hedge : (Tp k).endEdge (β k) (i, x) = (Tp k).endEdge (β k) (j, y) := by
      rcases hxy with hxy | hxy
      · exact ((Tp k).endEdge_eq_iff.2 ((Tp k).mem_edge_of_sameBoundaryEdge hxy
          ((Tp k).endOnEdge_endEdge (β k) (i, x)))).symm
      · exact (Tp k).endEdge_eq_iff.2 ((Tp k).mem_edge_of_sameBoundaryEdge hxy
          ((Tp k).endOnEdge_endEdge (β k) (j, y)))
    have hneq : ∀ {x y}, (Tp k).endEdge (β k) (i, x) = (Tp k).endEdge (β k) (j, y) →
        ht₀ k i x ≠ ht₀ k j y := fun {x y} he e => by
      have hc := (Tangle.sameBoundaryEdge_iff_endComponent_eq (T := β k) (i, x) (j, y)).1
        ((Tp k).sameBoundaryEdge_of_mem_edge ((β k).isTangleBand.end_boundary i x)
          ((Tp k).endOnEdge_endEdge (β k) (i, x))
          (he ▸ (Tp k).endOnEdge_endEdge (β k) (j, y)))
      exact hne (congrArg Prod.fst (Tangle.injective_endComponent_height (T := β k)
        (a₁ := (i, x)) (a₂ := (j, y)) (Prod.ext hc (Subtype.ext e))))
    show ht₀ k i x < ht₀ k j y
    by_cases huj : upper k j = true
    · by_cases hui : upper k i = true
      · have hk := (hkey k i j (hlt (by simp [raised, hui]))).2
        simp only [key, hui, huj, if_true] at hk
        have hsum : ∀ l, lo k l + hi k l = ht₀ k l false + ht₀ k l true := fun l =>
          min_add_max _ _
        have hle : ∀ l z, lo k l ≤ ht₀ k l z ∧ ht₀ k l z ≤ hi k l := fun l z => by
          cases z <;> simp [lo, hi]
        refine lt_of_le_of_ne ?_ (hneq hedge)
        rcases hapart k i j hui huj hne with hij | hji
        · exact (hle i x).2.trans (hij.trans (hle j y).1)
        · linarith [hsum i, hsum j, hle i x, hle j y, hle i (!x), hle j (!y)]
      · exact (hlower k (i, x) hui).trans ((hupper k (j, y)).1 huj)
    · have hex : ∃ e, T.gluing.IsBoundaryEdge (π k e) := by simpa [raised, huj] using hrj
      have hk := hkey k i j (hlt (by simp [raised, hex]))
      by_cases hui : upper k i = true
      · have := (hupper k (i, false)).1 hui
        have := (hupper k (i, true)).1 hui
        have := hlower k (j, !b k j) huj
        simp only [key, if_pos hui, if_neg huj] at hk
        linarith [hk.2]
      simp only [key, if_neg hui, if_neg huj] at hk
      have hout := hmid k hex i j hui huj true
      simp only [Bool.true_xor] at hout
      have hlt' := lt_of_le_of_ne hk.2 (hneq hout)
      have hnb : ∀ l, upper k l ≠ true → ∀ z,
          ¬T.gluing.IsBoundaryEdge (π k ((Tp k).endEdge (β k) (l, z))) :=
        fun l hl z he => hl (hbd k (l, z) he)
      have hflip := hlow k hex (i, !b k i) (j, !b k j)
        (fun z => hlower k (i, z) hui) (fun z => hlower k (j, z) huj) hout
        (hnb i hui) (hnb j huj) hlt'
      simp only [Bool.not_not] at hflip
      have hin := hmid k hex i j hui huj false
      simp only [Bool.false_xor] at hin
      have hx' : x = b k i ∨ x = !b k i := by cases x <;> cases b k i <;> simp
      have hy' : y = b k j ∨ y = !b k j := by cases y <;> cases b k j <;> simp
      have hdiff : ∀ l z, (Tp k).endEdge (β k) (l, z) ≠ (Tp k).endEdge (β k) (l, !z) :=
        fun l z => by cases z; exacts [h.endEdge_ne k l, (h.endEdge_ne k l).symm]
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact hflip
      · exact absurd (hin.symm.trans hedge) (hdiff j _)
      · exact absurd (hout.symm.trans hedge) (hdiff j _).symm
      · exact hlt'

end SurfaceGluing.IsNormal

end Canon

end
