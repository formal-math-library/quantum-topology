import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnFamilyChart
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnPolygonNear
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnPolygonTracking
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.GeneralPosition

/-!
# The word of fine polygons in a family that shows a drawing

When a family of ribbon graphs shows at a time the picture of a word of slices, the inscribed
polygons with many pieces have near regular layouts whose word is that word up to isotopy.

## Main statements

* `Canon.Skein.RibbonLevel.Strands.Family.exists_isNear_word`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel.Strands.Family

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {K : Strands κ Coupon} {F : K.Family} {s : ℝ} {N : ℕ} {L : Layout (K.shape N)}

/-- No line along a run begins at the height of a passing vertex. -/
theorem lo_polygonChart_ne_height (hR : F.IsRibbon s)
    (hfin : {z : K.Curve × ℝ | z.2 ∈ paramSet z.1 ∧ F.IsCut s z.1 z.2}.Finite)
    (hlong : ∀ p : F.Run s, 2 ≤ (N + 1 : ℝ) * (p.stop - p.start))
    (hL : L.IsAdmissible) (hs : L.HasSlopes) (hreg : L.IsRegular)
    (hKO : F.KeepsOrder s L fun z => z 1) {a : (K.shape N).EventNode} {x : TangleEnd κ}
    (ha : (L.eventAt a).event = .pass x) (i : Fin (polygonChart L hfin).size) :
    (polygonChart L hfin).lo i ≠ L.height a := by
  intro hi
  obtain ⟨strand, hC⟩ := exists_isRead_polygonChart hlong hfin hs hKO (L := L)
  have hlt := (isGraphs_polygonChart hlong hfin hs hKO (L := L)).2
  set p := (runEquiv hfin).symm i with hp
  have ends := fun p : F.Run s => p.lineLo_hi_eq hlong hfin hs hKO (L := L)
  have e : p.line L (p.node L false) 1 = L.height a := (ends p).1.1.symm.trans hi
  have at_a : p.line L (p.node L false) = L.pos (Shape.eventNode a) := by
    obtain ⟨n, hn⟩ := exists_pos_eq_grid (K := K) (N := N) p.curve (p.node L false)
    rw [Run.line_intCast, hn] at e ⊢
    rw [Layout.node_eq_of_height hL hreg e]
  have hlop : p.path (p.turnParam false) 1 = p.lo := p.lo_hi_eq.1.symm
  obtain ⟨q, hne, hq⟩ : ∃ q, q ≠ p ∧
      q.path (q.turnParam false) = p.path (p.turnParam false) := by
    by_cases hend : p.curve.isRight → p.turnParam false ≠ 0 ∧ p.turnParam false ≠ 1
    · obtain ⟨q, hne, -, hq⟩ := Run.exists_adjacent hfin p (t := p.turnParam false)
        (by cases hb : p.strandEnd.2 == false <;> simp [Run.turnParam, hb]) hend
      obtain ⟨-, h⟩ := hq hlop
      rw [q.place_lo_hi.1, p.place_lo_hi.1] at h
      exact ⟨q, hne, h⟩
    · exfalso
      rcases hc : p.curve with j | j
      · simp [hc] at hend
      simp only [hc, Sum.isRight_inr, forall_const, not_and_or, not_not] at hend
      have hpe : p.path (p.turnParam false) = (F.edge j (s, p.turnParam false)).1 := by
        simp [Run.path, hc, curve]
      rcases hR.endParam_cases j hend with ⟨c, hcp⟩ | hcp | hcp
      · rw [(Run.line_node_eq_coupon hR).1 c (hpe.trans hcp)] at e
        obtain rfl : Sum.inr c = a := hreg ((L.height_eq _).trans e)
        simp [Layout.eventAt] at ha
      · have := (Run.line_node_eq_coupon (L := L) hR (p := p) (top := false)).2 _ (.inl rfl)
          ((congrArg (fun z : Point => z 1) hpe).trans hcp)
        linarith [(hL.height_mem a).1]
      · have := (Run.line_node_eq_coupon (L := L) hR (p := p) (top := false)).2 _ (.inr rfl)
          ((congrArg (fun z : Point => z 1) hpe).trans hcp)
        linarith [(hL.height_mem a).2]
  have start : ∀ r : F.Run s, r.line L (r.node L false) = L.pos (Shape.eventNode a) →
      ∃ j, strand ((L.eventAt a).above j) = runEquiv hfin r := fun r hr => by
    have h1 : (polygonChart L hfin).lo (runEquiv hfin r) = L.height a := by
      simp only [polygonChart, Chart.moved, Equiv.symm_apply_apply]
      rw [(ends r).1.1, hr, L.height_eq]
    refine hC.exists_above hL hs hreg h1.le (h1 ▸ hlt _) ?_
    simp only [polygonChart, Chart.moved, Equiv.symm_apply_apply] at h1 ⊢
    rw [← h1, (ends r).1.2, hr]
  obtain ⟨j, hj⟩ := start p at_a
  obtain ⟨j', hj'⟩ := start q ((Run.line_node_eq hR hq).trans at_a)
  have hjj : ∀ j : Fin (L.eventAt a).event.tgt.length, (j : ℕ) = 0 := fun j => by
    have := j.2
    simp only [ha] at this
    simpa [Event.tgt] using this
  obtain rfl : j = j' := Fin.ext ((hjj j).trans (hjj j').symm)
  exact hne ((runEquiv hfin).injective (hj'.symm.trans hj))

/-- The inscribed polygons with many pieces of a family that shows a word of slices have near
regular layouts with that word, if their near layouts are admissible. -/
theorem exists_isNear_word (hR : F.IsRibbon s)
    (hadm : ∀ᶠ N in atTop, ∃ η > 0, ∀ L, (F.polygon N s).IsNear L η → L.IsAdmissible)
        {P : SpacePicture κ Coupon} (hP : F.Shows s P)
    {w : List (Slice κ Coupon)} {l : List (TangleEnd κ)} (hw : IsWordPicture P w l (-1) 1)
    (hb : Function.Injective fun i => (F.bottom i).1.1)
    (ht : Function.Injective fun j => (F.top j).1.1) :
    ∀ᶠ N in atTop, ∀ η > 0, ∃ L, (F.polygon N s).IsNear L η ∧ L.IsRegular ∧
      WordIsotopic (levelEnds K.bottom F.bottom) (levelEnds K.top F.top) L.word w := by
  have hd := hP.isDrawnWord hR.coupon_injective hw
  have hfin := hd.finite_isCut hR
  have hlo : ∀ k, (runChart hfin).hi k ≠ -1 := fun k => by
    obtain ⟨u, hu, hu₁, -⟩ := ((runEquiv hfin).symm k).exists_param
      (left_mem_Icc.2 ((runEquiv hfin).symm k).lo_lt_hi.le)
    have := (hR.height_mem _ fun he => ((runEquiv hfin).symm k).subset_domain he hu).1
    rw [← Run.path, hu₁] at this
    exact (this.trans_lt ((runEquiv hfin).symm k).lo_lt_hi).ne'
  obtain ⟨hword, -⟩ := hd.isWord_runChart hR hfin le_rfl (by norm_num) hlo
  obtain ⟨R, hRfin, htrack⟩ := exists_tracking hR hP.1 hfin
  obtain ⟨σ, hσ₁, hσ₂⟩ := (htrack.and
    (Chart.IsWord.eventually_of_isTracking (isGraphs_runChart hfin).1 (by norm_num) hword)).exists
  obtain ⟨ρ, ⟨hρ₁, hρ₂⟩, hρ : 0 < ρ⟩ :=
    ((hσ₁.and hσ₂).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  filter_upwards [hadm, eventually_isFramedLeft hR hP.1,
    eventually_dist_path_le hR hρ, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (6 / ρ)]
    with N hadm hframe hdist hN hρN η hη
  obtain ⟨η₁, hη₁, hadm⟩ := hadm
  obtain ⟨η', ⟨⟨⟨hfr, hdi⟩, hKO⟩, hKOR⟩, hη'⟩ :=
    ((((hframe.and hdist).and (eventually_keepsOrder hR N (φ := fun z : Point => z 1)
      (by fun_prop))).and (hRfin.eventually_all.2 fun r _ =>
        eventually_keepsOrder hR N (shear r).continuous)).and
      (Ioo_mem_nhdsGT (lt_min hη (lt_min hη₁ hρ)))).exists
  simp only [lt_min_iff] at hη'
  obtain ⟨hη'0, hη'η, hη'₁, hη'ρ⟩ := hη'
  obtain ⟨L, hL, hreg, hapart⟩ := (F.polygon N s).exists_isNear_apart hη'0
    (fun L hL => hadm L (hL.mono hη'₁.le)) hb ht fun k => exists_node_eventNode hN k
  have hLA := hadm L (hL.mono hη'₁.le)
  have hsl := hasSlopes_of_isRegular hN hLA hreg
  have hnear : F.IsLineNear s L ρ := fun e x u hxu hd' => by
    have hM : (0 : ℝ) < N + 1 := by positivity
    have h := hdi L hL e (x / (N + 1)) u (fun he => ⟨⟨div_nonneg (hxu he).1.1 hM.le,
      (div_le_one hM).2 (hxu he).1.2⟩, (hxu he).2⟩) (by
      rw [← abs_of_pos hM, ← abs_mul, abs_of_pos hM, sub_mul, div_mul_cancel₀ _ hM.ne']
      exact hd')
    have hx : (path L e (x / (N + 1))).1 =
        polyLine (fun l => (K.grid N L e l).1) (x / (N + 1) * (N + 1)) := rfl
    rwa [hx, div_mul_cancel₀ _ hM.ne'] at h
  obtain ⟨hlong, htr, hlo', hhi'⟩ := hρ₁ N L hsl (hKO L hL)
    (fun r hr => hKOR r hr L hL) hnear
    (by rw [div_le_iff₀ hρ] at hρN; nlinarith)
    (fun c => ((hL.2.2.2 c).le.trans hη'ρ.le))
  obtain ⟨hG, hlt⟩ := isGraphs_polygonChart hlong hfin hsl (hKO L hL) (L := L)
  obtain ⟨strand, hC⟩ := exists_isRead_polygonChart hlong hfin hsl (hKO L hL) (L := L)
  refine ⟨L, hL.mono hη'η.le, hreg, ?_⟩
  have key := hC.wordIsotopic_word hLA hsl (hfr L hL) hreg hlt hG
    (fun a x hax => hC.isApart_height hLA hsl hreg hax
      (fun i => lo_polygonChart_ne_height hR hfin hlong hLA hsl hreg (hKO L hL) hax i)
      (hapart a).1 (hapart a).2)
    (hρ₂ _ _ _ _ htr hlo' hhi')
  rwa [hL.1, hL.2.1] at key

end Canon.Skein.RibbonLevel.Strands.Family

end
