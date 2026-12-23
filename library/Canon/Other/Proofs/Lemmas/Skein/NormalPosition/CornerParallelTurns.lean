import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FaceRotation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CornerTurns
import Canon.Other.Proofs.Lemmas.Skein.HalfPlaneArch
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ArcPartition
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.BoundaryChart
import Canon.Other.Proofs.Skein.Stated.Reduced

/-!
# An arc parallel to a corner arc turns round the corner

An arc of a normal diagram that is homotopic, its ends moving in the boundary edges, to the corner
arc at a marked point turns round this point: the homotopy and the shrinking of the half circle
lift to the word covering, so the arc has the word of the fan at the point. In the pieces of the
cutting all its segments turn to the same hand.

## Main results

* `Canon.IdealTriangulation.IsNormalWithColour.exists_turns_of_isParallelToCorner`: in the faces.
* `Canon.SurfaceGluing.IsNormal.exists_endEdge_of_turnsAcross`: from faces to pieces.
* `Canon.SurfaceGluing.IsNormal.exists_turns_of_isParallelToCorner`: in the pieces.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

open Skein TriangleGluing

variable {S : MarkedSurface}

/-- The point of the half plane with given coordinates depends continuously on them. -/
lemma Skein.continuous_planeCoords : Continuous fun q : ℝ × ℝ => planeCoords q.1 q.2 := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  simp only [comp_def, planeCoords, halfPlanePoint]
  fun_prop

/-- A connected set in the shadow of an embedded diagram that meets the shadow of an arc lies in
the shadow of this arc. -/
lemma Skein.Tangle.IsEmbeddedDiagram.subset_arcShadow {α : Tangle S.punctured}
    (h : α.IsEmbeddedDiagram) (i : Fin α.numArcs) {C : Set S.carrier} (hC : IsPreconnected C)
    (hsub : C ⊆ α.surfaceShadow) (hmeet : (C ∩ α.arcShadow i '' Icc 0 1).Nonempty) :
    C ⊆ α.arcShadow i '' Icc 0 1 := by
  set R := (⋃ l, range fun t => ((α.loop l t).proj.1 : S.carrier)) ∪
    ⋃ k : {k // k ≠ i}, α.arcShadow k.1 '' Icc 0 1 with hRdef
  have hR : IsClosed R := by
    refine (isClosed_iUnion_of_finite fun l => ?_).union
      (isClosed_iUnion_of_finite fun k =>
        (isCompact_Icc.image_of_continuousOn (α.continuousOn_arcShadow k.1)).isClosed)
    rw [show (fun t => ((α.loop l t).proj.1 : S.carrier)) =
      (fun z : S.punctured × ℝ => (z.1 : S.carrier)) ∘ α.closedPart.curve l from rfl, range_comp]
    exact (((FramedLink.periodic_curve α.closedPart l).compact_of_continuous one_ne_zero
      (FramedLink.contMDiff_curve α.closedPart l).continuous).image (by fun_prop)).isClosed
  have hcov : C ⊆ α.arcShadow i '' Icc 0 1 ∪ R := by
    intro x hx
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hsub hx
    rcases hq with hq | hq
    · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hq
      exact .inr (.inl (mem_iUnion.2 ⟨l, t, rfl⟩))
    · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hq
      by_cases hk : k = i
      · exact .inl ⟨t, ht, by rw [← hk]; rfl⟩
      · exact .inr (.inr (mem_iUnion.2 ⟨⟨k, hk⟩, t, ht, rfl⟩))
  intro x hx
  refine (hcov hx).resolve_right fun hxR => ?_
  obtain ⟨y, -, ⟨s, hs, rfl⟩, hy⟩ := isPreconnected_closed_iff.1 hC _ R
    (isCompact_Icc.image_of_continuousOn (α.continuousOn_arcShadow i)).isClosed hR hcov hmeet
    ⟨x, hx, hxR⟩
  obtain ⟨-, -, -, h₂, h₃⟩ := h
  rcases hy with hy | hy
  · obtain ⟨l, t, ht⟩ := mem_iUnion.1 hy
    exact h₂ l i t s hs (Subtype.ext ht)
  · obtain ⟨⟨k, hk⟩, t, ht, hts⟩ := mem_iUnion.1 hy
    exact hk (h₃ k i t ht s hs (Subtype.ext hts)).1

namespace IdealTriangulation.IsNormalWithColour

variable {T : IdealTriangulation S} {α : Tangle S.punctured} {c : Fin T.numFaces × Fin 3 → ℕ}

/-- **An arc parallel to a corner arc turns round the corner**: in every face it runs from a side
to the one before it, or in every face from a side to the one after it. -/
theorem exists_turns_of_isParallelToCorner (hn : T.IsNormalWithColour α c) {i : Fin α.numArcs}
    {p : S.carrier} (hp : α.IsParallelToCorner i p) :
    ∃ back : Bool, ∀ u ∈ Ioo (0 : ℝ) 1, α.arcShadow i u ∉ T.skeleton → ∃ a b d, u ∈ Ioo a b ∧
      T.TurnsAcross (α.arcShadow i) a b (if back then d else nextSide d)
        (if back then nextSide d else d) := by
  classical
  let : TopologicalSpace (FreeGroup (Fin T.numEdges)) := ⊥
  have : DiscreteTopology (FreeGroup (Fin T.numEdges)) := ⟨rfl⟩
  obtain ⟨ε, ε', β, j, ⟨hpS, ψ, hψ, h0, hone, hs, he⟩, r, Hm, hHc, hH0, hH1, hHb⟩ := hp
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set τ : ℝ → ℝ := fun u => if r then 1 - u else u with hτdef
  have hτ : MapsTo τ (Icc 0 1) (Icc 0 1) := fun u hu => by
    cases r
    exacts [hu, ⟨by simpa [τ] using hu.2, by simpa [τ] using hu.1⟩]
  have hτc : Continuous τ := by cases r <;> simp [τ] <;> fun_prop
  set δ : ℝ → S.carrier := fun u => ((β.arc j (τ u)).proj.1 : S.carrier) with hδdef
  have hδc : ContinuousOn δ (Icc 0 1) :=
    (β.toTangle.continuousOn_arcShadow j).comp hτc.continuousOn hτ
  -- the half circle in the coordinates of the chart
  have hq : ∀ u ∈ Icc (0 : ℝ) 1, ∃ z : EuclideanHalfSpace 2,
      ψ z = δ u ∧ z.1 0 ^ 2 + z.1 1 ^ 2 = 1 / 4 := by
    intro u hu
    obtain ⟨q, ⟨hq0, hq1, -⟩, hqe⟩ := hs.subset
      (mem_image_of_mem _ (show β.arc j (τ u) ∈ β.support from
        .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ (hτ hu)⟩)))
    refine ⟨halfPlanePoint q, congrArg (fun v => v.1.1) hqe, ?_⟩
    rw [val_halfPlanePoint hq0]
    simpa using hq1
  choose! z hzψ hz using hq
  have hzc : ContinuousOn z (Icc 0 1) := hψ.1.isEmbedding.continuousOn_iff.2 (hδc.congr hzψ)
  -- its two ends
  have hpos : ∀ b : Bool, z (endTime b) = planeCoords 0 (-(1 / 2)) ∨
      z (endTime b) = planeCoords 0 (1 / 2) := by
    intro b
    obtain ⟨b', hb'⟩ : ∃ b', τ (endTime b) = endTime b' := by
      cases r
      · exact ⟨b, rfl⟩
      · exact ⟨!b, by cases b <;> simp [τ, endTime]⟩
    have hmem := he.subset (mem_image_of_mem _
      (show ((β.endPoint (j, b')).proj, β.state (j, b')) ∈ β.statedEnds from ⟨(j, b'), rfl⟩))
    have hψe : ψ (z (endTime b)) = ((β.endPoint (j, b')).proj.1 : S.carrier) :=
      (hzψ _ (endTime_mem b)).trans (by simp only [δ, hb']; rfl)
    rcases hmem with h | h
    · exact .inl (hψ.1.injective (hψe.trans (congrArg (fun v => v.1.1) h)))
    · exact .inr (hψ.1.injective (hψe.trans (congrArg (fun v => v.1.1) (mem_singleton_iff.1 h))))
  have hends : z 0 ≠ z 1 := by
    intro e
    have key : ∀ b b' : Bool, ψ (z 0) = ((β.endPoint (j, b)).proj.1 : S.carrier) →
        ψ (z 0) = ((β.endPoint (j, b')).proj.1 : S.carrier) → b = b' := by
      intro b b' h h'
      have hb := he.subset (mem_image_of_mem _
        (show ((β.endPoint (j, b)).proj, β.state (j, b)) ∈ β.statedEnds from ⟨(j, b), rfl⟩))
      have hb' := he.subset (mem_image_of_mem _
        (show ((β.endPoint (j, b')).proj, β.state (j, b')) ∈ β.statedEnds from ⟨(j, b'), rfl⟩))
      have hne : ψ (halfPlanePoint !₂[0, -(1 / 2), 0]) ≠ ψ (halfPlanePoint !₂[0, 1 / 2, 0]) :=
        fun e => by
          have := (halfPlanePoint_inj (by simp) (by simp) (hψ.1.injective e)).2
          norm_num at this
      have hx : (β.endPoint (j, b)).proj.2 = (β.endPoint (j, b')).proj.2 := by
        rcases hb with hb | hb <;> rcases hb' with hb' | hb' <;>
          simp only [mem_singleton_iff, Prod.mk.injEq] at hb hb'
        · exact hb.1.2.trans hb'.1.2.symm
        · exact absurd (hb.1.1.symm.trans ((h.symm.trans h').trans hb'.1.1)) hne
        · exact absurd (hb'.1.1.symm.trans ((h'.symm.trans h).trans hb.1.1)) hne
        · exact hb.1.2.trans hb'.1.2.symm
      have := β.toTangle.endPoint_injective (p := (j, b)) (q := (j, b'))
        (Prod.ext (Subtype.ext (h.symm.trans h')) hx)
      exact (Prod.mk.inj this).2
    have e₀ := hzψ 0 h01
    have e₁ := hzψ 1 h11
    rw [← e] at e₁
    cases r
    · exact Bool.false_ne_true (key false true (e₀.trans (by simp [δ, τ]; rfl))
        (e₁.trans (by simp [δ, τ]; rfl)))
    · exact Bool.false_ne_true (key false true (e₁.trans (by simp [δ, τ]; rfl))
        (e₀.trans (by simp [δ, τ]; rfl)))
  obtain ⟨e₁, he₁, hz₀, hz₁⟩ : ∃ e₁ : ℝ, e₁ ≠ 0 ∧ z 0 = planeCoords 0 (-e₁) ∧
      z 1 = planeCoords 0 e₁ := by
    rcases hpos false with a | a <;> rcases hpos true with b | b <;>
      simp only [endTime] at a b
    · exact absurd (a.trans b.symm) hends
    · exact ⟨1 / 2, by norm_num, a, b⟩
    · exact ⟨-(1 / 2), by norm_num, by rw [neg_neg]; exact a, b⟩
    · exact absurd (a.trans b.symm) hends
  -- the half circle shrinks to the marked point
  set F : ℝ × ℝ → S.carrier :=
    fun q => ψ (planeCoords (q.2 * (z q.1).1 0) (q.2 * (z q.1).1 1)) with hFdef
  set P : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ioc 0 1
  have hcoord : ∀ k : Fin 2, ContinuousOn (fun q : ℝ × ℝ => q.2 * (z q.1).1 k) P := fun k =>
    continuousOn_snd.mul ((((EuclideanSpace.proj k).continuous.comp continuous_subtype_val)
      |>.comp_continuousOn hzc).comp continuousOn_fst fun q hq => hq.1)
  have hFc : ContinuousOn F P :=
    (hψ.1.continuous.comp continuous_planeCoords).comp_continuousOn ((hcoord 0).prodMk (hcoord 1))
  have hzero : ∀ {v w : ℝ}, 0 ≤ v → ψ (planeCoords v w) ∈ S.marked → v = 0 ∧ w = 0 := by
    intro v w hv hm
    have h := hψ.1.injective ((hone _ hm).trans h0.symm)
    obtain ⟨a, b⟩ := halfPlanePoint_inj (by simpa using hv) (by simp) h
    exact ⟨by simpa using a, by simpa using b⟩
  have hFm : ∀ q ∈ P, F q ∉ S.marked := fun q hq hm => by
    obtain ⟨a, b⟩ := hzero (mul_nonneg hq.2.1.le (z q.1).2) hm
    have := hz q.1 hq.1
    rw [(mul_eq_zero.1 a).resolve_left hq.2.1.ne',
      (mul_eq_zero.1 b).resolve_left hq.2.1.ne'] at this
    norm_num at this
  have hFone : ∀ u ∈ Icc (0 : ℝ) 1, F (u, 1) = δ u := fun u hu => by
    rw [← hzψ u hu]
    refine congrArg ψ (Subtype.ext ?_)
    ext k
    fin_cases k
    · simpa using planeCoords_zero (u := (z u).1 0) (v := (z u).1 1) (z u).2
    · simpa using planeCoords_one (u := (z u).1 0) (v := (z u).1 1) (z u).2
  -- the homotopy and its lift
  set K : ℝ × ℝ → S.carrier := fun q => (Hm q : S.carrier) with hKdef
  have hQ : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := (convex_Icc 0 1).prod (convex_Icc 0 1)
  obtain ⟨k, hk⟩ := T.exists_mem_chartSet (Hm (0, 0))
  obtain ⟨L₁, hL₁c, hL₁, -⟩ := exists_lift_on_convex (T := T) (w := T.freeSheets) hQ
    (continuous_subtype_val.comp_continuousOn hHc : ContinuousOn K _) (fun q _ => (Hm q).2)
    (x₀ := (0, 0)) ⟨h01, h01⟩
    (congrArg Subtype.val (T.crossingProj_sheetPoint T.freeSheets hk 1))
  have hH1' : ∀ u ∈ Icc (0 : ℝ) 1, K (1, u) = δ u := fun u hu =>
    congrArg Subtype.val (hH1 u hu)
  obtain ⟨L₂, hL₂c, hL₂, hL₂0⟩ := exists_lift_on_convex (T := T) (w := T.freeSheets)
    ((convex_Icc 0 1).prod (convex_Ioc 0 1)) hFc hFm (x₀ := (0, 1))
    ⟨h01, right_mem_Ioc.2 zero_lt_one⟩ (e := L₁ (1, 0))
    ((hL₁ _ ⟨h11, h01⟩).trans ((hH1' 0 h01).trans (hFone 0 h01).symm))
  have hjoin : EqOn (fun u => L₂ (u, 1)) (fun u => L₁ (1, u)) (Icc 0 1) := by
    refine (T.isCoveringMap_crossingProj T.freeSheets).eqOn_of_comp_eqOn isPreconnected_Icc
      (hL₂c.comp (by fun_prop) fun u hu => ⟨hu, right_mem_Ioc.2 zero_lt_one⟩)
      (hL₁c.comp (by fun_prop) fun u hu => ⟨h11, hu⟩) (fun u hu => Subtype.ext ?_) h01 hL₂0
    show (T.crossingProj _ (L₂ (u, 1))).1 = (T.crossingProj _ (L₁ (1, u))).1
    rw [hL₂ _ ⟨hu, right_mem_Ioc.2 zero_lt_one⟩, hL₁ _ ⟨h11, hu⟩, hFone u hu]
    exact (hH1' u hu).symm
  -- the boundary path through the marked point
  set g : ℝ → S.carrier := fun x => ψ (planeCoords 0 (x * e₁)) with hgdef
  set G : ℝ → T.CrossingSpace T.freeSheets :=
    fun x => if 0 ≤ x then L₂ (1, x) else L₂ (0, -x) with hGdef
  have hgF : ∀ x : ℝ, F (1, x) = g x ∧ F (0, -x) = g x := fun x => by
    simp [F, g, hz₀, hz₁, planeCoords_zero, planeCoords_one]
  have hg0 : g 0 = p := by
    rw [← h0]
    exact congrArg ψ (by simp [planeCoords, halfPlanePoint])
  have hgm : ∀ x, g x ∈ S.marked → x = 0 := fun x hx =>
    (mul_eq_zero.1 (hzero le_rfl hx).2).resolve_right he₁
  obtain ⟨ρ, hρ, hnear⟩ : ∃ ρ > (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) ρ,
      q ∈ P ∧ F q ∈ T.cuspNhd T.depth p := by
    have hc : ContinuousAt (fun q : ℝ × ℝ => ψ (planeCoords q.1 q.2)) 0 :=
      (hψ.1.continuous.comp continuous_planeCoords).continuousAt
    have hval : ψ (planeCoords (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2) = p := by
      rw [← h0]
      exact congrArg ψ (by simp [planeCoords, halfPlanePoint])
    have hN : T.cuspNhd T.depth p ∈ 𝓝 (ψ (planeCoords (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2)) := by
      rw [hval]
      exact (T.isOpen_cuspNhd T.depth p).mem_nhds (T.mem_cuspNhd T.isSmallDepth_depth.1 hpS)
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_mem hN)
    refine ⟨min ρ 1, lt_min hρ one_pos, fun q hq =>
      ⟨⟨hq.1, hq.2.1, hq.2.2.le.trans (min_le_right _ _)⟩,
      hball (y := (q.2 * (z q.1).1 0, q.2 * (z q.1).1 1)) ?_⟩⟩
    have hq2 := hq.2.2.trans_le (min_le_left ρ 1)
    have habs : ∀ k : Fin 2, |(z q.1).1 k| ≤ 1 := fun k => by
      rw [← sq_le_one_iff_abs_le_one]
      have := hz q.1 hq.1
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
        nlinarith [sq_nonneg ((z q.1).1 0), sq_nonneg ((z q.1).1 1)]
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_of_pos hq.2.1]
    exact ⟨(mul_le_of_le_one_right hq.2.1.le (habs 0)).trans_lt hq2,
      (mul_le_of_le_one_right hq.2.1.le (habs 1)).trans_lt hq2⟩
  obtain ⟨cusp, hcusp⟩ := exists_cusp_of_isPreconnected (T := T) (w := T.freeSheets) (v := p)
    (isPreconnected_Icc.prod isPreconnected_Ioo) (hL₂c.mono fun q hq => (hnear q hq).1)
    (fun q hq => by rw [hL₂ q (hnear q hq).1]; exact (hnear q hq).2)
    ((nonempty_Icc.2 zero_le_one).prod (nonempty_Ioo.2 hρ))
  have hB : T.IsBoundaryPathLift g G := by
    refine ⟨?_, fun x _ y _ e => ?_, fun x _ => hψ.isBoundaryPoint (planeCoords_zero le_rfl),
      fun h => by simpa using hgm _ h, fun h => by simpa using hgm _ h, ?_, fun x hx hxm => ?_,
      fun q _ hqm => ?_⟩
    · exact ((hψ.1.continuous.comp continuous_planeCoords).comp
        (by fun_prop : Continuous fun x : ℝ => ((0 : ℝ), x * e₁))).continuousOn
    · exact mul_right_cancel₀ he₁ (planeCoords_inj le_rfl le_rfl (hψ.1.injective e)).2
    · intro x hx
      rcases lt_trichotomy x 0 with h | rfl | h
      · refine (((hL₂c.comp (f := fun x : ℝ => ((0 : ℝ), -x)) (s := Ico (-1) 0) (by fun_prop)
          fun y hy => ⟨h01, by linarith [hy.2], by linarith [hy.1]⟩) x ⟨hx.1.1, h⟩).congr
          (fun y hy => if_neg (not_le.2 hy.2)) (if_neg (not_le.2 h))).mono_of_mem_nhdsWithin ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h), eventually_mem_nhdsWithin]
          with y hy hy' using ⟨hy'.1.1, hy⟩
      · exact absurd (show g 0 ∈ S.marked from hg0.symm ▸ hpS) hx.2
      · refine (((hL₂c.comp (f := fun x : ℝ => ((1 : ℝ), x)) (s := Ioc 0 1) (by fun_prop)
          fun y hy => ⟨h11, hy⟩) x ⟨h, hx.1.2⟩).congr
          (fun y hy => if_pos hy.1.le) (if_pos h.le)).mono_of_mem_nhdsWithin ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h), eventually_mem_nhdsWithin]
          with y hy hy' using ⟨hy, hy'.1.2⟩
    · have hx0 : x ≠ 0 := fun e => hxm (e ▸ hg0.symm ▸ hpS)
      by_cases h : 0 ≤ x
      · simp only [G, if_pos h]
        rw [hL₂ _ ⟨h11, lt_of_le_of_ne h (Ne.symm hx0), hx.2⟩, (hgF x).1]
      · simp only [G, if_neg h]
        rw [hL₂ _ ⟨h01, by linarith [not_le.1 h], by linarith [hx.1]⟩, (hgF x).2]
    · obtain rfl := hgm q hqm
      refine ⟨cusp, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_neg_of_pos hρ) hρ),
        eventually_mem_nhdsWithin] with x hx hx0
      by_cases h : 0 ≤ x
      · simp only [G, if_pos h]
        exact hcusp _ ⟨h11, lt_of_le_of_ne h (Ne.symm hx0), hx.2⟩
      · simp only [G, if_neg h]
        exact hcusp _ ⟨h01, by linarith [not_le.1 h], by linarith [hx.1]⟩
  -- the ends slide in boundary sides
  obtain ⟨s, H, t, hc⟩ := hn.exists_crossesAlong i
  have hγ : ∀ u ∈ Icc (0 : ℝ) 1, (T.crossingProj T.freeSheets (L₁ (0, u))).1 = α.arcShadow i u :=
    fun u hu => by
      rw [hL₁ _ ⟨h01, hu⟩]
      exact congrArg Subtype.val (hH0 u hu)
  have hside : ∀ b : Bool, ∀ k : Fin T.numFaces × Fin 3, (T.edge (T.side k.1 k.2)).IsBoundary →
      K (1, endTime b) ∈ (T.edge (T.side k.1 k.2)).inner →
      α.arcShadow i (endTime b) ∈ (T.edge (T.side k.1 k.2)).inner ∧
        T.sheet T.freeSheets (.inr (T.side k.1 k.2)) (L₁ (1, endTime b)) =
          T.sheet T.freeSheets (.inr (T.side k.1 k.2)) (L₁ (0, endTime b)) := by
    intro b k hk hin
    obtain ⟨h₁, h₂⟩ := sheet_eq_of_mem_boundary (T := T) (w := T.freeSheets) isPreconnected_Icc
      (L := fun s => L₁ (s, endTime b))
      (hL₁c.comp (f := fun s : ℝ => (s, endTime b)) (by fun_prop) fun s hs => ⟨hs, endTime_mem b⟩)
      (fun s hs => by
        rw [hL₁ _ ⟨hs, endTime_mem b⟩]
        exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (hHb b s hs))
      h11 h01 hk (by rwa [hL₁ _ ⟨h11, endTime_mem b⟩])
    exact ⟨hγ _ (endTime_mem b) ▸ h₁, h₂⟩
  have hG₁ : G 1 = L₁ (1, 1) := (if_pos zero_le_one).trans (hjoin h11)
  have hG₀ : G (-1) = L₁ (1, 0) := by
    simp only [G, show ¬(0 : ℝ) ≤ -1 by norm_num, if_false, neg_neg]
    exact hjoin h01
  refine hB.exists_turns (p := 0) ⟨by norm_num, zero_le_one⟩ (hg0.symm ▸ hpS)
    (fun x _ => hgm x) hc (hL₁c.comp (f := fun u : ℝ => ((0 : ℝ), u)) (by fun_prop)
      fun u hu => ⟨h01, hu⟩) hγ (fun k hk hin => ?_) fun k hk hin => ?_
  · rw [hG₀]
    refine hside false k hk ?_
    rwa [show endTime false = 0 from rfl, hH1' 0 h01, ← hFone 0 h01, ← neg_neg (1 : ℝ),
      (hgF (-1)).2]
  · rw [hG₁]
    refine hside true k hk ?_
    rwa [show endTime true = 1 from rfl, hH1' 1 h11, ← hFone 1 h11, (hgF 1).1]

end IdealTriangulation.IsNormalWithColour

open IdealTriangulation in
/-- A segment runs through one face: between the times of its ends the arc is off the edges, and a
piece of the arc across a face that meets this interval is the segment, whose ends lie on the
sides of the piece, turned into the edges of the segment's piece. -/
theorem SurfaceGluing.IsNormal.exists_endEdge_of_turnsAcross {G : SurfaceGluing S}
    {T : IdealTriangulation S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
    {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} {α : Tangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (hn : G.IsNormal Tp α β)
    (hpiece : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    {i : Fin α.numArcs} {k : Fin G.numPieces} {j : Fin (β k).numArcs} {c : Bool} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h₁ : (α.arc i t).proj.1 = G.proj k ((β k).endPoint (j, c)).proj.1)
    (h₂ : (α.arc i t').proj.1 = G.proj k ((β k).endPoint (j, !c)).proj.1) (hlt : t' < t) :
    (α.arcShadow i t' ∈ T.skeleton ∧ α.arcShadow i t ∈ T.skeleton ∧
      ∀ v ∈ Ioo t' t, α.arcShadow i v ∉ T.skeleton) ∧
    ∀ {ta tb v : ℝ} {s₁ s₂ : Fin T.numFaces × Fin 3},
      T.TurnsAcross (α.arcShadow i) ta tb s₁ s₂ → v ∈ Ioo ta tb → v ∈ Ioo t' t →
      ta = t' ∧ tb = t ∧ ∃ f d, (Tp k).side f (s₁.2 + d) = (Tp k).endEdge (β k) (j, !c) ∧
        (Tp k).side f (s₂.2 + d) = (Tp k).endEdge (β k) (j, c) := by
  classical
  obtain ⟨K, ψ, E, hK⟩ := exists_pieces_over_faces hpiece hG
  set γ := α.arcShadow i with hγdef
  have hγ : ContinuousOn γ (Icc 0 1) := α.continuousOn_arcShadow i
  have hinj : InjOn γ (Icc 0 1) := fun s hs r hr e =>
    (hn.isEmbeddedDiagram.2.2.2.2 i i s hs r hr (Subtype.ext e)).2
  set a : ℝ → (G.piece k).punctured := fun x => ((β k).arc j x).proj.1 with hadef
  have hac : ContinuousOn a (Icc 0 1) :=
    continuous_fst.comp_continuousOn ((β k).contMDiffOn_arcCurve j).continuousOn
  set σ : ℝ → S.carrier := fun x => (G.proj k (a x) : S.carrier) with hσdef
  have hσc : ContinuousOn σ (Icc 0 1) :=
    (continuous_subtype_val.comp (G.proj_contMDiff k).continuous).comp_continuousOn hac
  have hσt : γ t = σ (endTime c) := congrArg Subtype.val h₁
  have hσt' : γ t' = σ (endTime !c) := congrArg Subtype.val h₂
  -- the segment covers the arc between the two times
  have hC : σ '' Icc 0 1 ⊆ γ '' Icc 0 1 :=
    hn.isEmbeddedDiagram.subset_arcShadow i (isPreconnected_Icc.image σ hσc)
      (image_subset_iff.2 fun x hx => ⟨_, ⟨_,
        (hn.isPreimage k).subset (.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hx⟩)), rfl⟩, rfl⟩)
      ⟨γ t, ⟨_, endTime_mem c, hσt.symm⟩, mem_image_of_mem _ ht⟩
  have hbetween : ∀ v ∈ Icc t' t, ∃ x ∈ Icc (0 : ℝ) 1, σ x = γ v := by
    intro v hv
    have hI : IsPreconnected (invFunOn γ (Icc 0 1) '' (σ '' Icc 0 1)) :=
      (isPreconnected_Icc.image σ hσc).image _
        ((continuousOn_invFunOn isCompact_Icc hγ hinj).mono hC)
    obtain ⟨_, ⟨x, hx, rfl⟩, hxv⟩ := hI.ordConnected.out
      ⟨_, ⟨_, endTime_mem !c, hσt'.symm⟩, hinj.leftInvOn_invFunOn ht'⟩
      ⟨_, ⟨_, endTime_mem c, hσt.symm⟩, hinj.leftInvOn_invFunOn ht⟩ hv
    exact ⟨x, hx, by rw [← hxv, invFunOn_eq (hC (mem_image_of_mem _ hx))]⟩
  have hends : ∀ b, σ (endTime b) ∈ T.skeleton := fun b => .inr (mem_iUnion.2
    ⟨_, proj_mem_inner hG ((Tp k).endOnEdge_endEdge (β k) (j, b))⟩)
  have hoff : ∀ x ∈ Ioo (0 : ℝ) 1, σ x ∉ T.skeleton := by
    intro x hx
    rcases exists_edge_or_offCut (Tp := Tp) k (a x) with ⟨e, he⟩ | ⟨ho, g, hg⟩
    · exact absurd ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
        (edge_isBoundary hpiece k e he))
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          ((β k).isTangleBand.arc_interior j x hx))
    · exact notMem_skeleton_of_openFace hpiece hG hg ho
  have hoff' : ∀ v ∈ Ioo t' t, γ v ∉ T.skeleton := by
    intro v hv
    obtain ⟨x, hx, hxv⟩ := hbetween v (Ioo_subset_Icc_self hv)
    have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨ht'.1.trans hv.1.le, hv.2.le.trans ht.2⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx
    · cases c
      · exact absurd (hinj hvI ht (hxv.symm.trans hσt.symm)) hv.2.ne
      · exact absurd (hinj hvI ht' (hxv.symm.trans hσt'.symm)) hv.1.ne'
    · cases c
      · exact absurd (hinj hvI ht' (hxv.symm.trans hσt'.symm)) hv.1.ne'
      · exact absurd (hinj hvI ht (hxv.symm.trans hσt.symm)) hv.2.ne
    · exact hxv ▸ hoff x hx
  refine ⟨⟨hσt' ▸ hends !c, hσt ▸ hends c, hoff'⟩, fun {ta tb v s₁ s₂} hr hvI hv => ?_⟩
  have hfree : ∀ u ∈ Ioo ta tb, γ u ∉ T.skeleton := fun u hu =>
    (T.disjoint_openFace_skeleton _).notMem_of_mem_left (hr.mapsTo hu)
  have hsk : γ ta ∈ T.skeleton ∧ γ tb ∈ T.skeleton :=
    ⟨.inr (mem_iUnion.2 ⟨_, hr.left_mem⟩), .inr (mem_iUnion.2 ⟨_, hr.right_mem⟩)⟩
  obtain rfl : ta = t' := by
    rcases lt_trichotomy ta t' with h | h | h
    · exact absurd (hσt' ▸ hends !c) (hfree t' ⟨h, hv.1.trans hvI.2⟩)
    · exact h
    · exact absurd hsk.1 (hoff' ta ⟨h, hvI.1.trans hv.2⟩)
  obtain rfl : tb = t := by
    rcases lt_trichotomy tb t with h | h | h
    · exact absurd hsk.2 (hoff' tb ⟨hv.1.trans hvI.2, h⟩)
    · exact h
    · exact absurd (hσt ▸ hends c) (hfree t ⟨hvI.1.trans hv.2, h⟩)
  obtain ⟨hψc, hψ, hE, hrot⟩ := hK s₁.1
  obtain ⟨x, hx, hxv⟩ := hbetween v (Ioo_subset_Icc_self hv)
  obtain ⟨w, hw, hwv⟩ := hr.mapsTo hv
  have hwt := stdTriangleInterior_subset_truncatedTriangle hw
  obtain rfl : K s₁.1 = k := congrArg Sigma.fst (G.eq_of_proj_eq (x := ⟨_, ψ s₁.1 w⟩)
    (y := ⟨k, a x⟩) (Subtype.ext ((hψ w hwt).trans (hwv.trans hxv.symm)))
    (mem_offCut_of_notMem_skeleton hG (by rw [hψ w hwt, hwv]; exact hoff' v hv)))
  -- at each of the two times the end lies on the side of the sector
  have key : ∀ (m : Fin 3) (b : Bool) (r : ℝ) (F : Filter ℝ), F.NeBot → r ∈ Icc ta tb →
      F ≤ 𝓝[Icc ta tb] r → γ r = σ (endTime b) → (∀ᶠ u in F, u ∈ Ioo ta tb) →
      (∀ᶠ u in F, γ u ∈ T.face s₁.1 '' stdTriangleSector m) →
      (Tp (K s₁.1)).endEdge (β (K s₁.1)) (j, b) = E s₁.1 m := by
    intro m b r F hF hrI hle hrb hIoo hsec
    have hsub : Icc ta tb ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht'.1 ht.2
    set Y := stdTriangleClosedSector m ∩ T.face s₁.1 ⁻¹' (γ '' Icc ta tb)
    have hY : IsCompact Y := (isCompact_stdTriangleClosedSector m).of_isClosed_subset
      (((T.face_continuousOn _).mono fun z hz => hz.1).preimage_isClosed_of_isClosed
        (isCompact_stdTriangleClosedSector m).isClosed
        (isCompact_Icc.image_of_continuousOn (hγ.mono hsub)).isClosed) inter_subset_left
    have hYt : Y ⊆ truncatedTriangle := fun z ⟨hz, u, hu, huz⟩ => ⟨hz.1, fun hz' =>
      (α.arc i u).proj.1.2 (show γ u ∈ S.marked from huz ▸ (T.face_mem_marked_iff hz.1).2 hz')⟩
    set X := Icc (0 : ℝ) 1 ∩ a ⁻¹' (ψ s₁.1 '' Y)
    have hX : IsCompact X := isCompact_Icc.of_isClosed_subset
      (hac.preimage_isClosed_of_isClosed isClosed_Icc
        (hY.image_of_continuousOn (hψc.mono hYt)).isClosed) inter_subset_left
    have hev : ∀ᶠ u in F, γ u ∈ σ '' X := by
      filter_upwards [hIoo, hsec] with u hu ⟨y, hy, hyu⟩
      obtain ⟨x, hx, hxu⟩ := hbetween u (Ioo_subset_Icc_self hu)
      have hyY : y ∈ Y := ⟨stdTriangleSector_subset_closedSector m hy,
        mem_preimage.2 (hyu ▸ mem_image_of_mem γ (Ioo_subset_Icc_self hu))⟩
      refine ⟨x, ⟨hx, y, hyY, eq_of_proj_eq_same
        (Subtype.ext ((hψ y (hYt hyY)).trans (hyu.trans hxu.symm)))
        (mem_offCut_of_notMem_skeleton hG ?_)⟩, hxu⟩
      rw [hψ y (hYt hyY), hyu]
      exact hoff' u hu
    obtain ⟨x, ⟨hx, y, hyY, hyx⟩, hxr⟩ :=
      ((hX.image_of_continuousOn (hσc.mono inter_subset_left)).isClosed).mem_of_tendsto
        (((hγ.mono hsub) r hrI).tendsto.mono_left hle) hev
    have hin := proj_mem_inner hG ((Tp (K s₁.1)).endOnEdge_endEdge (β (K s₁.1)) (j, b))
    obtain rfl : x = endTime b := by
      have hne : σ (endTime !b) ≠ σ (endTime b) := fun e => by
        cases b <;> cases c <;> simp only [Bool.not_false, Bool.not_true] at e hσt hσt' <;>
          linarith [hinj ht ht' (by rw [hσt, hσt', e])]
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx'
      · cases b
        exacts [rfl, absurd (hxr.trans hrb) hne]
      · cases b
        exacts [absurd (hxr.trans hrb) hne, rfl]
      · exact absurd (show σ x ∈ T.skeleton from hxr ▸ hrb ▸ hends b) (hoff x hx')
    have hface : T.face s₁.1 y = σ (endTime b) := by
      rw [← hψ y (hYt hyY), hyx]
    obtain ⟨l, hl, -⟩ := T.exists_side_of_face_mem_inner hyY.1.1
      (show T.face s₁.1 y ∈ (T.edge _).inner by rw [hface]; exact hin)
    obtain rfl := eq_of_mem_side_of_mem_closedSector hl hyY.1
    exact (Tp _).endEdge_eq_iff.2 (by
      show ((a (endTime b) : (G.piece (K s₁.1)).punctured) : (G.piece (K s₁.1)).carrier) ∈ _
      rw [← hyx]
      exact (hE l).2 y hl)
  have hfirst := key s₁.2 (!c) ta (𝓝[>] ta) inferInstance (left_mem_Icc.2 hlt.le)
    ((nhdsWithin_Ioc_eq_nhdsGT hlt).symm.trans_le (nhdsWithin_mono _ Ioc_subset_Icc_self)) hσt'
    (Ioo_mem_nhdsGT hlt) hr.left_sector
  have hsecond := key s₂.2 c tb (𝓝[<] tb) inferInstance (right_mem_Icc.2 hlt.le)
    ((nhdsWithin_Ico_eq_nhdsLT hlt).symm.trans_le (nhdsWithin_mono _ Ico_subset_Icc_self)) hσt
    (Ioo_mem_nhdsLT hlt) (hr.fst_eq ▸ hr.right_sector)
  obtain ⟨hF, -⟩ := (hpiece (K s₁.1)).numFaces_eq_one_and_side_injective (Tp (K s₁.1))
  obtain ⟨d, hd⟩ := hrot (⟨0, by omega⟩ : Fin (Tp (K s₁.1)).numFaces)
  refine ⟨rfl, rfl, ⟨0, by omega⟩, d, ?_⟩
  rw [hd] at hfirst hsecond
  exact ⟨hfirst.symm, hsecond.symm⟩

open IdealTriangulation in
/-- **In the pieces all segments of an arc parallel to a corner arc turn to the same hand**, `d`
telling whether the later end of a segment is on the side after that of the earlier one. -/
theorem SurfaceGluing.IsNormal.exists_turns_of_isParallelToCorner {G : SurfaceGluing S}
    {T : IdealTriangulation S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
    {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} {α : Tangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (hn : G.IsNormal Tp α β)
    (hpiece : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    {i : Fin α.numArcs} {p : S.carrier} (hp : α.IsParallelToCorner i p) :
    ∃ d : Bool, ∀ k (j : Fin (β k).numArcs) (c : Bool) (t t' : ℝ), t ∈ Icc (0 : ℝ) 1 →
      t' ∈ Icc (0 : ℝ) 1 → (α.arc i t).proj.1 = G.proj k ((β k).endPoint (j, c)).proj.1 →
      (α.arc i t').proj.1 = G.proj k ((β k).endPoint (j, !c)).proj.1 → t' < t →
      ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β k) (j, if d then c else !c) ∧
        (Tp k).side f n = (Tp k).endEdge (β k) (j, if d then !c else c) := by
  obtain ⟨col, hcol⟩ := hn.exists_isNormalWithColour hpiece hG
  obtain ⟨back, hback⟩ := hcol.exists_turns_of_isParallelToCorner hp
  refine ⟨back, fun k j c t t' ht ht' h₁ h₂ hlt => ?_⟩
  obtain ⟨⟨-, -, hoff⟩, key⟩ := hn.exists_endEdge_of_turnsAcross hpiece hG ht ht' h₁ h₂ hlt
  obtain ⟨v, hv⟩ : (Ioo t' t).Nonempty := nonempty_Ioo.2 hlt
  obtain ⟨ta, tb, q, hvI, hr⟩ :=
    hback v ⟨ht'.1.trans_lt hv.1, hv.2.trans_le ht.2⟩ (hoff v hv)
  obtain ⟨-, -, f, d, e₁, e₂⟩ := key hr hvI hv
  refine ⟨f, q.2 + d, ?_⟩
  cases back <;>
    simp only [if_true, if_false, Bool.false_eq_true, nextSide_snd] at e₁ e₂ ⊢ <;>
    rw [add_right_comm q.2 d 1]
  · exact ⟨e₁, e₂⟩
  · exact ⟨e₂, e₁⟩

end Canon

end
