import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcValue
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Boxing
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Restrict

/-!
# Removing an arc over a half plane chart

In the stated skein algebra an embedded diagram with an arc in the range of a half plane chart is
a multiple of the diagram without that arc, when over the range the other components keep to
finitely many heights outside the interval between the heights of its ends and no other end of
its edge has such a height. In positive order the latter is so if the arc is alone over the range.

## Main results

* `Canon.Skein.StatedSkeinAlgebra.exists_smul_of_arc_free`
* `Canon.Skein.StatedSkeinAlgebra.height_notMem_uIcc_of_isPositivelyOrdered`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {R : Type*} [CommRing R] {u : Rˣ}

namespace StatedSkeinAlgebra

section Chart

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F}
  {f : EuclideanHalfSpace 2 → F}

omit [T2Space F] in
/-- Finitely many heights outside an interval leave a wider interval of the thickening free. -/
private lemma exists_wider_interval {A : Set ℝ} (hA : A.Finite) {m M : ℝ} (hm : 0 < m)
    (hM : M < 1) (hmM : m < M) (hAmem : ∀ a ∈ A, a < m ∨ M < a) :
    ∃ c r, 0 < r ∧ 0 ≤ c - r ∧ c + r ≤ 1 ∧ c - r < m ∧ M < c + r ∧
      ∀ a ∈ A, a ∉ Ioo (c - r) (c + r) := by
  obtain ⟨ε, ⟨hε, hεm, hεM⟩, hεA⟩ : ∃ ε, (0 < ε ∧ ε < m ∧ M + ε < 1) ∧
      ∀ a ∈ A, a ≤ m - ε ∨ M + ε ≤ a := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ A, a ≤ m - ε ∨ M + ε ≤ a := by
      refine hA.eventually_all.2 fun a ha => ?_
      rcases hAmem a ha with h | h
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with ε hε using .inl (by linarith [hε.2])
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with ε hε using .inr (by linarith [hε.2])
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < m ∧ M + ε < 1 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hm (sub_pos.2 hM))] with ε hε
      exact ⟨hε.1, hε.2.trans_le (min_le_left _ _),
        by linarith [hε.2.trans_le (min_le_right m (1 - M))]⟩
    exact (h2.and h1).exists
  refine ⟨(m + M) / 2, (M - m) / 2 + ε, by linarith, by linarith, by linarith, by linarith,
    by linarith, fun a ha h => ?_⟩
  rcases hεA a ha with h' | h' <;> linarith [h.1, h.2]

/-- An arc of an embedded diagram in the range of a half plane chart is removed at the cost of a
factor, when over the range the other components have only finitely many heights, none between
those of its ends, and no other end on its edge has such a height. -/
theorem exists_smul_of_arc_free (hf : IsPositiveHalfPlaneChart o f) {α : StatedTangle F}
    (hd : α.toTangle.IsEmbeddedDiagram) (i : Fin α.numArcs)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).proj.1 ∈ range f) {A₀ : Set ℝ} (hA₀ : A₀.Finite)
    (hA₀gap : ∀ a ∈ A₀,
      a ∉ uIcc (α.endPoint (i, false)).height (α.endPoint (i, true)).height)
    (hloop : ∀ j t, (α.loop j t).proj.1 ∈ range f → (α.loop j t).height ∈ A₀)
    (harc : ∀ j, j ≠ i → ∀ t ∈ Icc (0 : ℝ) 1,
      (α.arc j t).proj.1 ∈ range f → (α.arc j t).height ∈ A₀)
    (hgap : ∀ s : α.End, s.1 ≠ i →
      SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint s).proj.1 →
      (α.endPoint s).height ∉
        uIcc (α.endPoint (i, false)).height (α.endPoint (i, true)).height) :
    ∃ (g : Fin (Fintype.card {j // j ≠ i}) → Fin α.numArcs) (hg : Injective g) (c : R),
      (∀ k, g k ≠ i) ∧
      mk o u α = c • mk o u ⟨α.toTangle.restrict id g injective_id hg,
        fun p => α.state (g p.1, p.2)⟩ := by
  classical
  set g : Fin (Fintype.card {j // j ≠ i}) → Fin α.numArcs :=
    fun k => ((Fintype.equivFin {j // j ≠ i}).symm k).1 with hgdef
  have hg : Injective g := Subtype.val_injective.comp (Equiv.injective _)
  have hgi : ∀ k, g k ≠ i := fun k => ((Fintype.equivFin {j // j ≠ i}).symm k).2
  have hgs : ∀ j, j ≠ i → ∃ k, g k = j := fun j hj =>
    ⟨Fintype.equivFin {j // j ≠ i} ⟨j, hj⟩, by simp [hgdef]⟩
  set β : StatedTangle F :=
    ⟨α.toTangle.restrict id g injective_id hg, fun p => α.state (g p.1, p.2)⟩
  -- the ends of the arc
  have hends : ∀ b,
      SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint (i, b)).proj.1 := fun b => by
    obtain ⟨v, hv⟩ := hr (endTime false) (endTime_mem false)
    obtain ⟨w, hw⟩ := hr (endTime b) (endTime_mem b)
    show SameBoundaryEdge (α.arc i (endTime false)).proj.1 (α.arc i (endTime b)).proj.1
    rw [← hv, ← hw]
    exact hf.sameBoundaryEdge
      (hf.zero_of_isBoundaryPoint (hv ▸ α.isTangleBand.end_boundary i false))
      (hf.zero_of_isBoundaryPoint (hw ▸ α.isTangleBand.end_boundary i b))
  obtain ⟨b, hb⟩ : ∃ b, (α.endPoint (i, !b)).height < (α.endPoint (i, b)).height := by
    rcases lt_or_gt_of_ne (α.isTangleBand.heights_ne (i, false) (i, true) (by simp) (hends true))
      with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  set m := (α.endPoint (i, !b)).height
  set M := (α.endPoint (i, b)).height
  set A : Set ℝ := (fun s => (α.endPoint s).height) ''
    {s : α.End |
      s.1 ≠ i ∧ SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint s).proj.1}
  obtain ⟨c, r, hr0, hlo, hhi, hcm, hcM, hA⟩ := exists_wider_interval (A := A ∪ A₀)
    (((toFinite _).image _).union hA₀) (α.isTangleBand.arc_height i _ (endTime_mem !b)).1
    (α.isTangleBand.arc_height i _ (endTime_mem b)).2 hb (by
      intro a ha
      have h : a ∉ uIcc (α.endPoint (i, false)).height (α.endPoint (i, true)).height := by
        rcases ha with ⟨s, hs, rfl⟩ | ha
        exacts [hgap s hs.1 hs.2, hA₀gap a ha]
      rw [show uIcc (α.endPoint (i, false)).height (α.endPoint (i, true)).height = Icc m M by
        cases b
        · exact uIcc_of_ge hb.le
        · exact uIcc_of_le hb.le, mem_Icc, not_and_or, not_le, not_le] at h
      exact h)
  have hz0 : SameBoundaryEdge (f (halfPlanePoint 0)) (α.endPoint (i, false)).proj.1 := by
    obtain ⟨v, hv⟩ := hr (endTime false) (endTime_mem false)
    show SameBoundaryEdge _ (α.arc i (endTime false)).proj.1
    rw [← hv]
    exact hf.sameBoundaryEdge (by simp [halfPlanePoint])
      (hf.zero_of_isBoundaryPoint (hv ▸ α.isTangleBand.end_boundary i false))
  have hcol : IsFreeColumn o f c r β := by
    refine ⟨hf, hr0, hlo, hhi, fun x z hz hk => ?_, fun k hk hs => ?_⟩
    · obtain ⟨k, hk, e⟩ := hk
      have e1 : k.proj.1 = f x := congrArg Prod.fst e
      have e2 : k.proj.2 = z := congrArg Prod.snd e
      refine hA k.proj.2 (.inr ?_) (e2 ▸ hz)
      rcases hk with hk | hk
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hk
        exact hloop j t ⟨x, e1.symm⟩
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hk
        exact harc (g j) (hgi j) t ht ⟨x, e1.symm⟩
    · rcases hk with hk | hk
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hk
        exact absurd (connectedComponentIn_subset _ _ hs)
          ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
            (α.isTangleBand.loop_interior j t))
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hk
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
        · exact hA _ (.inl ⟨(g j, false), ⟨hgi j, hz0.symm.trans hs⟩, rfl⟩)
        · exact hA _ (.inl ⟨(g j, true), ⟨hgi j, hz0.symm.trans hs⟩, rfl⟩)
        · exact absurd (connectedComponentIn_subset _ _ hs)
            ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
              (α.isTangleBand.arc_interior (g j) t ht'))
  -- the arc alone
  set α₁ : StatedTangle F :=
    ⟨α.toTangle.restrict (fun k : Fin 0 => k.elim0) (fun _ : Fin 1 => i) (fun k => k.elim0)
      (fun _ _ _ => Subsingleton.elim _ _), fun q => α.state (i, q.2)⟩
  have hα₁ : α₁.toTangle.IsUprightArc :=
    ⟨rfl, rfl, fun _ t ht => hd.2.1 i t ht, fun _ s hs t ht e => (hd.2.2.2.2 i i s hs t ht e).2⟩
  obtain ⟨ζ, L, hband, hζ, -, hinj, h0, hpos, -, -, -, -, -, -, -, hζf, -⟩ :=
    StatedTangle.exists_descendingArc hf hα₁ (fun _ => hr) (p := ((0 : Fin 1), b))
      (q := ((0 : Fin 1), !b)) hb
  set γ := edgeArc _ hband (α.state (i, b)) (α.state (i, !b))
  set τ : ℝ → ℝ := fun t => cond b (1 - t) t
  have hτs : ContDiff ℝ ∞ τ := by
    cases b <;> simp only [τ, Bool.cond_true, Bool.cond_false] <;> fun_prop
  have hτm : MapsTo τ (Icc 0 1) (Icc 0 1) := fun t ht => by
    cases b <;> simp only [τ, Bool.cond_true, Bool.cond_false, mem_Icc] <;>
      constructor <;> linarith [ht.1, ht.2]
  have hττ : ∀ t, τ (τ t) = t := fun t => by cases b <;> simp [τ]
  have hτend : ∀ d, τ (endTime d) = endTime (xor b d) := fun d => by
    cases b <;> cases d <;> simp [τ, endTime]
  set z : ℝ → ℝ := fun t => 2 * r * descent (5 / 8) (3 / 8) (τ t) + (c - r) with hz
  have hzmem : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ Ioo (c - r) (c + r) := fun t ht => by
    have := hτm ht
    exact hcol.height_mem (by unfold descent; constructor <;> linarith [this.1, this.2])
  -- the heights of the arc fall from its higher end inside the interval
  let H : α.toTangle.Heights :=
    { loopHeight := fun j t => (α.loop j t).height
      loopLength := fun j t => (α.loop j t).vector.2
      arcHeight := fun j => if j = i then z else fun t => (α.arc j t).height
      arcLength := fun j => if j = i then fun _ => 2 * r * (5 / 8 - 3 / 8) else
        fun t => (α.arc j t).vector.2
      contDiff_loopHeight := fun j => contMDiff_iff_contDiff.1
        (contMDiff_height.comp (α.isTangleBand.loops.smooth j))
      contDiff_loopLength := fun j => contMDiff_iff_contDiff.1
        (contMDiff_vectorSnd.comp (α.isTangleBand.loops.smooth j))
      contDiffOn_arcHeight := fun j => by
        split_ifs
        · exact (((contDiff_const.sub (contDiff_const.mul hτs)).const_smul (2 * r)).add
            contDiff_const).contDiffOn
        · exact contMDiffOn_iff_contDiffOn.1
            (contMDiff_height.comp_contMDiffOn (α.isTangleBand.smooth j))
      contDiffOn_arcLength := fun j => by
        split_ifs
        · exact contDiffOn_const
        · exact contMDiffOn_iff_contDiffOn.1
            (contMDiff_vectorSnd.comp_contMDiffOn (α.isTangleBand.smooth j))
      periodic_loopHeight := fun j t => by simp only [α.isTangleBand.loops.periodic j t]
      periodic_loopLength := fun j t => by simp only [α.isTangleBand.loops.periodic j t]
      loopHeight_mem := α.isTangleBand.loop_height
      arcHeight_mem := fun j t ht => by
        split_ifs
        · exact Ioo_subset_Ioo hlo hhi (hzmem t ht)
        · exact α.isTangleBand.arc_height j t ht
      loopLength_pos := fun j t => by
        obtain ⟨l, hl, e⟩ := hd.1 j t
        rw [e]; exact hl
      arcLength_pos := fun j t ht => by
        split_ifs
        · positivity
        · obtain ⟨l, hl, e⟩ := hd.2.1 j t ht
          simpa [e] using hl
      mul_pos := fun x y hne hxy => by
        have hkey : ¬(α.toTangle.pointAt x).proj.1 = (α.toTangle.pointAt y).proj.1 := fun e =>
          hne (by
            rcases x with ⟨j, s⟩ | ⟨j, s, hs⟩ <;> rcases y with ⟨k, t⟩ | ⟨k, t, ht⟩
            · obtain ⟨rfl, n, rfl⟩ := hd.2.2.1 j k s t e
              have hper := congrArg Bundle.TotalSpace.proj
                ((α.isTangleBand.loops.periodic j).int_mul n s)
              rw [mul_one] at hper
              exact hper.symm
            · exact absurd e (hd.2.2.2.1 j k s t ht)
            · exact absurd e.symm (hd.2.2.2.1 k j t s hs)
            · obtain ⟨rfl, rfl⟩ := hd.2.2.2.2 j k s hs t ht e
              rfl)
        replace hxy := hxy.resolve_left hkey
        have hbd := Tangle.isBoundaryPoint_of_sameBoundaryEdge hxy
        have hh := Tangle.height_ne_of_sameBoundaryEdge hne hxy
        rcases x with ⟨j, s⟩ | ⟨j, s⟩
        · exact absurd hbd.1 (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
            (α.isTangleBand.loop_interior j s))
        rcases y with ⟨k, t⟩ | ⟨k, t⟩
        · exact absurd hbd.2 (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
            (α.isTangleBand.loop_interior k t))
        have hend : ∀ (l : Fin α.numArcs) (w : Icc (0 : ℝ) 1),
            (𝓡∂ 2).IsBoundaryPoint (α.arc l w).proj.1 → ∃ d, w.1 = endTime d :=
          fun l w hw => by
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc w.2 with e | e | e
          · exact ⟨false, e⟩
          · exact ⟨true, e⟩
          · exact absurd (α.isTangleBand.arc_interior l w e)
              ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_right hw)
        obtain ⟨d, hd'⟩ := hend j s hbd.1
        obtain ⟨d', hd''⟩ := hend k t hbd.2
        simp only [Tangle.pointAt, Sum.elim_inr, hd', hd''] at hh hxy ⊢
        have hmem : ∀ l e, l ≠ i → SameBoundaryEdge (α.endPoint (i, false)).proj.1
            (α.endPoint (l, e)).proj.1 →
              (α.arc l (endTime e)).height ≤ c - r ∨ c + r ≤ (α.arc l (endTime e)).height :=
          fun l e hl hs => by
            by_contra hn
            push Not at hn
            exact hA _ (.inl ⟨(l, e), ⟨hl, hs⟩, rfl⟩) hn
        have hin : ∀ e, (α.arc i (endTime e)).height ∈
            Icc (α.arc i (endTime !b)).height (α.arc i (endTime b)).height := fun e => by
          show (α.endPoint (i, e)).height ∈ Icc m M
          cases b <;> cases e <;>
            simp only [m, M, Bool.not_true, Bool.not_false, mem_Icc] at hb ⊢ <;>
            constructor <;> linarith
        have hzin := fun e => hzmem (endTime e) (endTime_mem e)
        by_cases hj : j = i <;> by_cases hk : k = i
        · subst hj hk
          have hdd : d ≠ d' := fun e => hh (by rw [e])
          simp only [if_true, hz, hτend]
          have hMm : (α.arc k (endTime (!b))).height < (α.arc k (endTime b)).height := hb
          cases b <;> cases d <;> cases d' <;> first
            | exact absurd rfl hdd
            | (simp [descent, endTime] at hMm ⊢; nlinarith)
        · subst hj
          simp only [if_true, if_neg hk]
          rcases hmem k d' hk ((hends d).trans hxy) with h | h
          · exact mul_pos (by linarith [(hin d).1]) (by linarith [(hzin d).1])
          · exact mul_pos_of_neg_of_neg (by linarith [(hin d).2]) (by linarith [(hzin d).2])
        · subst hk
          simp only [if_true, if_neg hj]
          rcases hmem j d hj ((hends d').trans hxy.symm) with h | h
          · exact mul_pos_of_neg_of_neg (by linarith [(hin d').1]) (by linarith [(hzin d').1])
          · exact mul_pos (by linarith [(hin d').2]) (by linarith [(hzin d').2])
        · simp only [if_neg hj, if_neg hk]
          exact mul_self_pos.2 (sub_ne_zero.2 hh) }
  have hv : α.toTangle.IsVertical := ⟨hd.1, hd.2.1⟩
  have hins : ∀ t ∈ Icc (0 : ℝ) 1, insertPoint f c r
      (edgeFramed (ζ t) (descent (5 / 8) (3 / 8) t) 0 (5 / 8 - 3 / 8)) =
        H.arcStage 1 i (τ t) := by
    intro t ht
    refine framedPoint_ext ?_ ?_
    · rw [IsFreeColumn.proj_insertPoint]
      refine Prod.ext ?_ ?_
      · simp [Tangle.Heights.arcStage, vertPoint, insertMap, edgeFramed]
        exact hζf t ht
      · simp [insertMap, Tangle.Heights.arcStage, vertPoint, edgeFramed, H, hz, hττ]
    · rw [hcol.vector_insertPoint,
        show (edgeFramed (ζ t) (descent (5 / 8) (3 / 8) t) 0 (5 / 8 - 3 / 8)).vector =
          ((0 : EuclideanSpace ℝ (Fin 2)), (5 / 8 - 3 / 8 : ℝ)) by
            simp [edgeFramed, FramedPoint.vector]]
      simp [Tangle.Heights.arcStage, vertPoint, FramedPoint.vector, H]
      exact Prod.ext (map_zero _) rfl
  have hother : ∀ j ≠ i, ∀ t ∈ Icc (0 : ℝ) 1, H.arcStage 1 j t = α.arc j t :=
      fun j hj t ht => by
    obtain ⟨l, hl, e⟩ := hd.2.1 j t ht
    refine (show _ = vertPoint _ _ _ from ?_).trans (framedPoint_ext rfl (Prod.ext (congrArg
      Prod.fst e).symm rfl) : vertPoint (α.arc j t).proj.1 (α.arc j t).height
        (α.arc j t).vector.2 = α.arc j t)
    simp [Tangle.Heights.arcStage, H, hj]
  have hotherL : ∀ j t, H.loopStage 1 j t = α.loop j t := fun j t => by
    obtain ⟨l, hl, e⟩ := hd.1 j t
    refine (show _ = vertPoint _ _ _ from ?_).trans (framedPoint_ext rfl (Prod.ext (congrArg
      Prod.fst e).symm rfl) : vertPoint (α.loop j t).proj.1 (α.loop j t).height
        (α.loop j t).vector.2 = α.loop j t)
    simp [Tangle.Heights.loopStage, H]
  have him : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ t).im := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    exacts [(h0 false).ge, (h0 true).ge, (hpos t h).le]
  have hγ : γ.toTangle.IsUprightArc :=
    ⟨rfl, rfl,
      fun _ t _ => ⟨5 / 8 - 3 / 8, by norm_num, by simp [γ, edgeFramed, FramedPoint.vector]⟩,
      fun _ s hs t ht e => hinj hs ht <| edgeCoords_injective <| by
        simpa [γ, edgeFramed, val_edgeCoordsPoint (him _ hs), val_edgeCoordsPoint (him _ ht)] using
          congrArg Subtype.val e⟩
  have hiso : α.IsIsotopic (hcol.insert γ) := by
    refine .trans _ _ _ (Tangle.Heights.isIsotopic α H hv)
      (StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_)
    · rw [hcol.support_insert, hγ.support_eq 0, image_image]
      show (⋃ j, range (H.loopStage 1 j)) ∪ (⋃ j, H.arcStage 1 j '' Icc 0 1) =
        (⋃ j, range (α.loop j)) ∪ (⋃ k, α.arc (g k) '' Icc 0 1) ∪ _
      have hL : ∀ j, H.loopStage 1 j = α.loop j := fun j => funext (hotherL j)
      simp only [hL, union_assoc]
      congr 1
      ext k
      simp only [mem_iUnion, mem_union, mem_image]
      constructor
      · rintro ⟨j, t, ht, rfl⟩
        by_cases hj : j = i
        · subst hj
          exact .inr ⟨τ t, hτm ht, by rw [← hττ t, ← hins _ (hτm ht), hττ]⟩
        · obtain ⟨l, rfl⟩ := hgs j hj
          exact .inl ⟨l, t, ht, (hother _ hj t ht).symm⟩
      · rintro (⟨l, t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨g l, t, ht, hother _ (hgi l) t ht⟩
        · exact ⟨i, τ t, hτm ht, (hins t ht).symm⟩
    · rw [hcol.statedEnds_insert]
      simp only [StatedTangle.statedEnds, ← range_comp]
      have key : ∀ e, ((H.arcStage 1 i (endTime (xor b e))).proj, α.state (i, xor b e)) =
          (insertMap f c r
            (edgeFramed (ζ (endTime e)) (descent (5 / 8) (3 / 8) (endTime e)) 0
              (5 / 8 - 3 / 8)).proj, cond e (α.state (i, !b)) (α.state (i, b))) := fun e => by
        refine Prod.ext ?_ (by cases b <;> cases e <;> rfl)
        rw [← hτend, ← hins _ (endTime_mem e)]
        rfl
      ext x
      simp only [mem_union, mem_range, comp_apply]
      constructor
      · rintro ⟨⟨j, e⟩, rfl⟩
        by_cases hj : j = i
        · rw [hj]
          refine .inr ⟨((0 : Fin 1), xor b e), ?_⟩
          have h := key (xor b e)
          rw [show xor b (xor b e) = e by cases b <;> cases e <;> rfl] at h
          refine Eq.trans ?_ h.symm
          cases b <;> cases e <;> rfl
        · obtain ⟨l, rfl⟩ := hgs j hj
          exact .inl ⟨(l, e), Prod.ext (congrArg Bundle.TotalSpace.proj
            (hother _ hj _ (endTime_mem e))).symm rfl⟩
      · rintro (⟨⟨l, e⟩, rfl⟩ | ⟨⟨l, e⟩, rfl⟩)
        · exact ⟨(g l, e), Prod.ext (congrArg Bundle.TotalSpace.proj
            (hother _ (hgi l) _ (endTime_mem e))) rfl⟩
        · exact ⟨(i, xor b e), key e⟩
  exact ⟨g, hg, _, hgi, (mk_congr hiso).trans (hcol.mk_insert_uprightArc hγ
    (p := ((0 : Fin 1), false)) (q := ((0 : Fin 1), true))
    (show descent (5 / 8) (3 / 8) 1 < descent (5 / 8) (3 / 8) 0 by norm_num [descent]))⟩

end Chart

/-- In positive order an arc over a chart that meets no other component has no other end of its
edge between its ends in height. -/
lemma height_notMem_uIcc_of_isPositivelyOrdered {S : MarkedSurface}
    {ψ : EuclideanHalfSpace 2 → S.punctured}
    (hψ : IsPositiveHalfPlaneChart S.puncturedOrientation ψ) {T : Tangle S.punctured}
    (hp : T.IsPositivelyOrdered) {p q s : T.End} (hpr : (T.endPoint p).proj.1 ∈ range ψ)
    (hqr : (T.endPoint q).proj.1 ∈ range ψ) (hsr : (T.endPoint s).proj.1 ∉ range ψ)
    (hm : HasMarkedCircle (T.endPoint p).proj.1)
    (hs : SameBoundaryEdge (T.endPoint p).proj.1 (T.endPoint s).proj.1) :
    (T.endPoint s).height ∉ uIcc (T.endPoint p).height (T.endPoint q).height := by
  have hbd : ∀ e : T.End, (𝓡∂ 2).IsBoundaryPoint (T.endPoint e).proj.1 := fun e =>
    T.isTangleBand.end_boundary e.1 e.2
  obtain ⟨v, hv⟩ := hψ.eq_edgePoint (hbd p) hpr
  obtain ⟨w, hw⟩ := hψ.eq_edgePoint (hbd q) hqr
  set K : Set S.punctured := (ψ ∘ edgePoint) '' uIcc v w
  have hKr : K ⊆ range ψ := by rintro _ ⟨z, -, rfl⟩; exact mem_range_self _
  obtain ⟨χ, hχ, hχr⟩ := exists_edgeChart_compact (hbd p) hm
    (K := insert (T.endPoint s).proj.1 K)
    ((isCompact_uIcc.image (hψ.1.continuous.comp continuous_edgePoint)).insert _) (by
      rintro y (rfl | ⟨z, -, rfl⟩)
      · exact hs
      · rw [← hv]; exact hψ.sameBoundaryEdge_edgePoint v z)
  have hcoord : ∀ e : T.End, (T.endPoint e).proj.1 ∈ range χ →
      ∃ a, χ (edgePoint a) = (T.endPoint e).proj.1 := fun e he => hχ.eq_edgePoint (hbd e) he
  obtain ⟨a, ha⟩ := hcoord p (hχr (mem_insert _ _))
  obtain ⟨b, hb⟩ := hcoord q (hχr (mem_insert_of_mem _ (mem_insert_of_mem _
    ⟨w, right_mem_uIcc, hw⟩)))
  obtain ⟨d, hd⟩ := hcoord s (hχr (mem_insert_of_mem _ (mem_insert _ _)))
  have hemb : Topology.IsInducing (χ ∘ edgePoint) :=
    hχ.1.isEmbedding.isInducing.comp (Function.LeftInverse.isEmbedding
      (f := fun x : EuclideanHalfSpace 2 => x.1 1) (fun z => by simp [edgePoint_val])
      ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)
      continuous_edgePoint).isInducing
  have hD : IsPreconnected ((χ ∘ edgePoint) ⁻¹' K) := by
    refine hemb.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset fun y hy => ?_]
    · exact isPreconnected_uIcc.image _ (hψ.1.continuous.comp continuous_edgePoint).continuousOn
    · obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨z', hz'⟩ := hχ.eq_edgePoint (hψ.isBoundaryPoint_edgePoint z)
        (hχr (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨z, hz, rfl⟩)))
      exact ⟨z', hz'⟩
  have hsub : uIcc a b ⊆ (χ ∘ edgePoint) ⁻¹' K := hD.ordConnected.uIcc_subset
    ⟨v, left_mem_uIcc, hv.trans ha.symm⟩ ⟨w, right_mem_uIcc, hw.trans hb.symm⟩
  have hd' : d ∉ uIcc a b := fun h => hsr (hd ▸ hKr (hsub h))
  have hlt : ∀ {e e' : T.End} {x y : ℝ}, χ (edgePoint x) = (T.endPoint e).proj.1 →
      χ (edgePoint y) = (T.endPoint e').proj.1 → x < y →
        (T.endPoint e').height < (T.endPoint e).height := fun {e e' x y} hx hy hxy =>
    hp e' e (by
      show S.BoundaryPrecedes _ _
      rw [← hx, ← hy]
      exact hχ.boundaryPrecedes hxy)
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab, mem_Icc, not_and_or, not_le, not_le] at hd'
    rcases hd' with h | h
    · intro hc
      have h1 := hlt hd ha h
      have h2 := hlt hd hb (h.trans_le hab)
      rcases le_max_iff.1 hc.2 with h3 | h3 <;> linarith
    · intro hc
      have h1 := hlt ha hd (hab.trans_lt h)
      have h2 := hlt hb hd h
      rcases min_le_iff.1 hc.1 with h3 | h3 <;> linarith
  · rw [uIcc_of_ge hab, mem_Icc, not_and_or, not_le, not_le] at hd'
    rcases hd' with h | h
    · intro hc
      have h1 := hlt hd hb h
      have h2 := hlt hd ha (h.trans_le hab)
      rcases le_max_iff.1 hc.2 with h3 | h3 <;> linarith
    · intro hc
      have h1 := hlt hb hd (hab.trans_lt h)
      have h2 := hlt ha hd h
      rcases min_le_iff.1 hc.1 with h3 | h3 <;> linarith

end StatedSkeinAlgebra

end Canon.Skein

end
