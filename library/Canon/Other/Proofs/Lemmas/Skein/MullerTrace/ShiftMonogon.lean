import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftArcHomotopy
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftProduct
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftSplit
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SlidDiagram
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcRemoval

/-!
# The values of monogons

The slid arc of a monogon is a trivial arc whose two ends have the sign `+`, so its value is zero.
A link with a monogon is, up to the orders of its ends, the monogon over the rest, so its value is
zero as well.

## Main declarations

* `Canon.MarkedSurface.ShiftBoxes.shiftValue_eq_zero_of_hasMonogon`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.ShiftBoxes

open Skein Skein.Shift

variable {S : MarkedSurface} (B : ShiftBoxes S) {R : Type*} [CommRing R] (v : Rˣ) {L : Link S}

/-- The landing places lie on circles of the boundary which hold marked points. -/
lemma hasMarkedCircle_edgePlace (p : S.marked) (u : EuclideanSpace ℝ (Fin 2)) {x : S.punctured}
    (hx : (x : S.carrier) = B.edgePlace p u) : HasMarkedCircle x := by
  set X := B.box p
  obtain ⟨hn, hc⟩ := B.edgePlace_mem p u
  have hmem : ∀ a ∈ Icc (-1 : ℝ) 1, !₂[0, a] ∈ X.coord '' X.nbhd := fun a ha =>
    X.mem_image _ (by simp) fun k => by
      fin_cases k
      · simp
      · exact abs_le.2 ⟨by simp; linarith [ha.1], by simp; linarith [ha.2]⟩
  set Seg := (fun a : ℝ => X.point !₂[0, a]) '' Icc (-1) 1
  have hSeg : IsPreconnected Seg := isPreconnected_Icc.image _
    (X.contMDiffOn_point.continuousOn.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => by
        fin_cases k
        · simpa using continuous_const
        · simpa using continuous_id')).continuousOn fun a ha => hmem a ha)
  have hsub : Seg ⊆ S.boundary := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨h1, h2⟩ := X.point_mem (hmem a ha)
    exact (X.coord_zero_iff _ h1).1 (by rw [h2]; simp)
  have hp : (p : S.carrier) ∈ Seg := ⟨0, by norm_num,
    (congrArg X.point (show !₂[(0 : ℝ), 0] = X.coord p by
      rw [X.coord_self]; ext k; fin_cases k <;> simp)).trans (X.point_coord _ X.mem_nbhd)⟩
  have he : (x : S.carrier) ∈ Seg := by
    obtain ⟨h1, h2⟩ := shiftAngle_mem (differential (𝓡∂ 2) (𝓡 2) X.coord p u 1 /
      differential (𝓡∂ 2) (𝓡 2) X.coord p u 0)
    refine ⟨_, ⟨by linarith, h2.le.trans (by norm_num)⟩, ?_⟩
    rw [hx, edgePlace]
  exact ⟨p, p.2, hSeg.subset_connectedComponentIn he hsub hp⟩

/-- A single simple arc from a marked point back to it which contracts to that point has value
zero. -/
theorem shiftValue_eq_zero_of_contractible (hn : L.numCurves = 1) (hL : L.IsCrossingless)
    {i : Fin L.numCurves} (hi : L.isArc i = true) {p : S.marked}
    (hp : ∀ b, L.curve i (endParam b) = p) {K : ℝ × ℝ → S.carrier}
    (hK : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1))
    (hK0 : ∀ t ∈ Icc (0 : ℝ) 1, K (0, t) = L.curve i t)
    (hK1 : ∀ t ∈ Icc (0 : ℝ) 1, K (1, t) = p)
    (hKe : ∀ s ∈ Icc (0 : ℝ) 1, K (s, 0) = p ∧ K (s, 1) = p) :
    B.shiftValue v L = 0 := by
  classical
  have hsub : Subsingleton (Fin L.numCurves) := Fin.subsingleton_iff_le_one.2 hn.le
  obtain ⟨G, F⟩ := exists_shiftField B L
  set α := B.shiftTangle L _ F.isShiftHeight.toIsLinkHeight
  let j : Fin α.numArcs := Fintype.equivFin (ArcIndex L) ⟨i, hi⟩
  have hj : arcOf L j = i := Subsingleton.elim _ _
  have hone : ∀ k : Fin α.numArcs, k = j := fun k =>
    (Fintype.equivFin (ArcIndex L)).symm.injective (Subtype.ext (Subsingleton.elim _ _))
  have hproj : ∀ t, (α.arc j t).proj.1 = B.slidePunctured L.toCurveDiagram i t := fun t => by
    show B.slidePunctured L.toCurveDiagram (arcOf L j) t = _
    rw [hj]
  obtain ⟨H, hH, hH0, hH1, hHe, hHm⟩ := B.exists_homotopy_slideCurve hi hp hK hK0 hK1 hKe
  let H' : ℝ × ℝ → S.punctured := fun q =>
    if h : H q ∈ S.marked then B.slidePunctured L.toCurveDiagram i 0 else ⟨H q, h⟩
  have hH' : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (H' q : S.carrier) = H q := fun q hq => by
    simp [H', dif_neg (hHm q hq)]
  have htriv : α.toTangle.IsTrivialArc j := by
    refine ⟨H', Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hH.congr hH'),
      fun t ht => Subtype.ext ?_, fun t ht => ?_, fun s hs => ⟨Subtype.ext ?_, Subtype.ext ?_⟩,
      fun q _ => ⟨fun k => ?_, fun k hk => absurd (hone k) hk⟩⟩
    · rw [hH' _ ⟨by simp, ht⟩, hH0 t ht, hproj]; rfl
    · refine ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val).2 ?_
      rw [hH' _ ⟨by simp, ht⟩]
      exact hH1 t ht
    · rw [hH' _ ⟨hs, by simp⟩, (hHe s hs).1, hproj]; rfl
    · rw [hH' _ ⟨hs, by simp⟩, (hHe s hs).2, hproj]; rfl
    · exact absurd ((loopOf_isArc L k).symm.trans ((Subsingleton.elim (loopOf L k) i) ▸ hi))
        Bool.false_ne_true
  have hend : (α.endPoint (j, false)).proj.1 =
      B.slidePunctured L.toCurveDiagram i (endParam false) := by
    show (α.arc j (endTime false)).proj.1 = _
    rw [hproj, arcTime_eq]
  have hmc : HasMarkedCircle (α.endPoint (j, false)).proj.1 :=
    B.hasMarkedCircle_edgePlace _ _
      ((congrArg Subtype.val hend).trans (B.slideCurve_end L.toCurveDiagram hi false))
  obtain ⟨g, hg, c, -, hmk, hc⟩ := StatedSkeinAlgebra.exists_smul_of_isTrivialArc (u := v)
    (B.isEmbeddedDiagram_shiftTangle hL F.isShiftHeight.toIsLinkHeight) htriv hmc
    fun s hs => absurd (hone s.1) hs
  rw [B.shiftValue_eq_smul_mk_of_order v F.isShiftHeight, ReducedStatedSkeinAlgebra.mk, hmk,
    hc rfl, zero_smul, map_zero, smul_zero]

/-- A link with a monogon has value zero. -/
theorem shiftValue_eq_zero_of_hasMonogon (h : L.HasMonogon) : B.shiftValue v L = 0 := by
  classical
  obtain ⟨i, hi, he, hoff, f, hf, hfe, hdis⟩ := h
  have hpar : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ∈ paramDomain (L.isArc i) := fun ht => by
    rw [hi]; exact ht
  -- the arc is simple
  set U : Set S.carrier := (⋃ j ∈ {j | j ≠ i}, L.toCurveDiagram.component j)ᶜ \ S.marked
  have hU : IsOpen U :=
    (((Set.toFinite _).isClosed_biUnion fun j _ =>
      (CurveDiagram.isCompact_component j).isClosed).isOpen_compl).sdiff
      S.marked.finite_toSet.isClosed
  have hX : Disjoint (f '' {z | ‖(z : ℂ)‖ = 1}) L.toCurveDiagram.crossingPoints := by
    refine CurveDiagram.disjoint_circle_crossingPoints hf hU (fun x hx hm => ⟨fun hc => ?_, hm⟩)
      (fun x ⟨hx, hxU⟩ => ?_) (hdis.mono_right subset_union_left)
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hc
      exact disjoint_left.1 (hoff j hj) hxj ⟨hfe.le hx, hm⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      by_cases e : j = i
      · exact hfe.ge (e ▸ hj)
      · exact absurd (mem_iUnion₂.2 ⟨j, e, hj⟩) hxU.1
  have hsimple : ∀ s ∈ innerDomain (L.isArc i), ∀ t ∈ innerDomain (L.isArc i),
      L.curve i s = L.curve i t → t = s := by
    intro s hs t ht e
    obtain ⟨k, rfl⟩ := CurveDiagram.isSimple_of_disjoint_crossingPoints
      (hX.mono_left ((CurveDiagram.innerComponent_eq i).trans_subset
        (sdiff_subset.trans hfe.ge))) hs ht e
    rw [hi] at hs ht
    have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
    have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : k = 0 := by omega
    simp
  have hmeet : ∀ j, ∀ s ∈ paramDomain (L.isArc j), ∀ t ∈ paramDomain (L.isArc i),
      L.curve j s = L.curve i t → L.curve i t ∉ S.marked → j = i := fun j s hs t ht e hm =>
    of_not_not fun hne => disjoint_left.1 (hoff j hne) ⟨s, hs, e⟩ ⟨mem_image_of_mem _ ht, hm⟩
  -- the same link with the monogon on top
  let M : Link S :=
    { toCurveDiagram := L.toCurveDiagram
      height := fun j t => if j = i then 2 else squash (L.height j t)
      continuous_height := fun j => by
        by_cases e : j = i
        · simp only [if_pos e]; exact continuous_const
        · simp only [if_neg e]; exact contDiff_squash.continuous.comp (L.continuous_height j)
      periodic_height := fun j hj t => by
        have hne : j ≠ i := fun e => by simp [e, hi] at hj
        simp only [if_neg hne]
        exact congrArg squash (L.periodic_height j hj t)
      height_ne := fun a b s hs t ht hst hne => by
        have hm : L.curve b t ∉ S.marked := L.toCurveDiagram.isTransverse.notMem_marked ht
        by_cases ea : a = i <;> by_cases eb : b = i
        · rw [ea] at hs hst
          rw [eb] at ht hst
          exact absurd ⟨ea.trans eb.symm, 0, by simp [hsimple s hs t ht hst]⟩ hne
        · rw [ea] at hs hst
          exact absurd (hmeet b t (innerDomain_subset _ ht) s (innerDomain_subset _ hs) hst.symm
            (L.isTransverse.notMem_marked hs)) eb
        · rw [eb] at ht hst hm
          exact absurd (hmeet a s (innerDomain_subset _ hs) t (innerDomain_subset _ ht) hst hm) ea
        · simp only [if_neg ea, if_neg eb]
          exact fun e => L.height_ne a b s hs t ht hst hne (squash_strictMono.injective e) }
  have hsame : L.SameCrossings M := by
    refine ⟨rfl, fun x hx => funext₂ fun u w => propext ?_⟩
    have hm : x ∉ S.marked := hx.elim id fun hb hm => hb (B.mem_boundary hm)
    have key : ∀ {a b : Fin L.numCurves} {s t : ℝ}, s ∈ paramDomain (L.isArc a) →
        t ∈ paramDomain (L.isArc b) → L.curve a s = x → L.curve b t = x →
        (L.height b t < L.height a s ↔ M.height b t < M.height a s) := by
      intro a b s t hs ht ha hb
      show _ ↔ (if b = i then (2 : ℝ) else squash (L.height b t)) <
        if a = i then (2 : ℝ) else squash (L.height a s)
      by_cases e : a = i ∨ b = i
      · obtain ⟨rfl, rfl⟩ : a = i ∧ b = i := by
          rcases e with rfl | rfl
          · exact ⟨rfl, hmeet b t ht s hs (hb.trans ha.symm) (ha ▸ hm)⟩
          · exact ⟨hmeet a s hs t ht (ha.trans hb.symm) (hb ▸ hm), rfl⟩
        obtain rfl := hsimple s (CurveDiagram.mem_innerDomain_of_notMem_marked hs (ha ▸ hm)) t
          (CurveDiagram.mem_innerDomain_of_notMem_marked ht (hb ▸ hm)) (ha.trans hb.symm)
        simp
      · rw [not_or] at e
        rw [if_neg e.1, if_neg e.2, squash_strictMono.lt_iff_lt]
    constructor <;> rintro ⟨a, s, hs, b, t, ht, ha, hb, hlt, hu, hw⟩
    exacts [⟨a, s, hs, b, t, ht, ha, hb, (key hs ht ha hb).1 hlt, hu, hw⟩,
      ⟨a, s, hs, b, t, ht, ha, hb, (key hs ht ha hb).2 hlt, hu, hw⟩]
  let e₂ := ⇑((Finset.univ.erase i).orderEmbOfFin rfl)
  have hr : range e₂ = (range fun _ : Fin 1 => i)ᶜ := by
    rw [Finset.range_orderEmbOfFin, range_const]; ext; simp
  set X := M.selectLink (fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  have hsup : Link.IsSuperposition X (M.selectLink e₂ (RelEmbedding.injective _)) M :=
    Link.isSuperposition_selectLink _ _ hr fun _ s _ b t _ _ => by
      show (if e₂ b = i then (2 : ℝ) else squash (L.height (e₂ b) t)) <
        if i = i then (2 : ℝ) else squash (L.height i s)
      rw [if_pos rfl, if_neg fun e => hr.le (mem_range_self b) ⟨0, e.symm⟩]
      linarith [(squash_mem (L.height (e₂ b) t)).2]
  -- the monogon contracts in its disc
  have hfc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z, f z = L.curve i t := fun t ht => by
    obtain ⟨z, -, hz⟩ := hfe.ge (mem_image_of_mem _ (hpar ht))
    exact ⟨z, hz⟩
  choose! e he' using hfc
  have hec : ContinuousOn e (Icc 0 1) := by
    refine hf.isInducing.continuousOn_iff.2 (ContinuousOn.congr ?_ he')
    simpa [hi, paramDomain] using L.isTransverse.continuousOn i
  have he0 : e 1 = e 0 := hf.injective (by
    rw [he' 1 (by norm_num), he' 0 (by norm_num)]; exact he.symm)
  let z : ℝ × ℝ → ℂ := fun q =>
    (1 - max 0 (min q.1 1)) • (e q.2 : ℂ) + max 0 (min q.1 1) • (e 0 : ℂ)
  have hz : ∀ q, z q ∈ closedBall (0 : ℂ) 1 := fun q =>
    (convex_closedBall (0 : ℂ) 1) (e q.2).2 (e 0).2
      (sub_nonneg.2 (max_le zero_le_one (min_le_right _ _))) (le_max_left _ _) (by ring)
  let K : ℝ × ℝ → S.carrier := fun q => f ⟨z q, hz q⟩
  have hK : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1) := by
    refine hf.continuous.comp_continuousOn (Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_)
    exact ((by fun_prop : Continuous fun q : ℝ × ℝ => 1 - max 0 (min q.1 1)).continuousOn.smul
      (continuous_subtype_val.comp_continuousOn
        (hec.comp continuousOn_snd fun q hq => hq.2))).add
      ((by fun_prop : Continuous fun q : ℝ × ℝ => max 0 (min q.1 1)).continuousOn.smul
        continuousOn_const)
  have hp0 : f (e 0) = L.curve i 0 := he' 0 (by norm_num)
  let p : S.marked := ⟨L.curve i (endParam false), L.isTransverse.end_mem_marked hi false⟩
  have hXc : X.IsCrossingless := fun a b s hs t ht hst => by
    refine ⟨Subsingleton.elim (α := Fin 1) a b, 0, ?_⟩
    simp [hsimple s hs t ht hst]
  have hp : ∀ b, X.curve (0 : Fin 1) (endParam b) = p := fun b => by
    cases b
    · rfl
    · exact he.symm
  rw [B.shiftValue_eq_smul_of_sameCrossings v hsame, ← B.shiftValue_mul v hsup,
    B.shiftValue_eq_zero_of_contractible v (L := X) rfl hXc (i := (0 : Fin 1)) hi hp hK
      (fun t ht => (congrArg f (Subtype.ext (by simp [z]))).trans (he' t ht))
      (fun t _ => (congrArg f (Subtype.ext (by simp [z]))).trans hp0)
      (fun s _ => ⟨(congrArg f (Subtype.ext (by simp [z, ← add_mul]))).trans hp0,
        (congrArg f (Subtype.ext (by simp [z, he0, ← add_mul]))).trans hp0⟩),
    zero_mul, smul_zero]

end Canon.MarkedSurface.ShiftBoxes

end
