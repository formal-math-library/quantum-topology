import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryVertices
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CornerTurns
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FanWalk
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.SlideCusps
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.UnslideIsotopy
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.CornerParallelTurns

/-!
# A normal diagram on a slid edge

A normal diagram over the slide of one arc that is arc homotopic to an edge is one arc: it meets
the edges as often as the shifted edge and turns twice.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.crossingCount_and_turnsTwice`
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology

namespace Canon.MarkedSurface.ShiftBoxes

open Skein IdealTriangulation

variable {S : MarkedSurface} (B : ShiftBoxes S) {D : CurveDiagram S} {T : IdealTriangulation S}
  {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- **A normal diagram on a slid edge**: it is one arc, which crosses the edges as often as the
shifted edge and turns twice. -/
theorem crossingCount_and_turnsTwice (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {i : Fin D.numCurves} (hone : ∀ i', i' = i)
    (hi : D.isArc i = true) {f : Fin T.numFaces} {k : Fin 3} {b : Bool}
    (hh : IsArcHomotopic (D.curve i) fun u => T.edge (T.side f k) (bif b then 1 - u else u))
    {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured} (hn : G.IsNormal Tp α β)
    (himg : Prod.fst '' α.image = B.slidImage D) :
    (∀ e, (T.crossingCount α e : ℤ) = T.gluing.edgeVector (T.side f k) e) ∧
      α.numLoops = 0 ∧ ∃ j : Fin α.numArcs, (∀ j', j' = j) ∧
        ∃ τ, T.TurnsTwice (α.arcShadow j) τ := by
  classical
  let : TopologicalSpace (FreeGroup (Fin T.numEdges)) := ⊥
  have : DiscreteTopology (FreeGroup (Fin T.numEdges)) := ⟨rfl⟩
  set γ₀ := B.slideCurve D i
  have hdom : paramDomain (D.isArc i) = Icc 0 1 := by rw [hi]; rfl
  have hγ₀c : ContinuousOn γ₀ (Icc 0 1) := hdom ▸ (B.contMDiffOn_slideCurve D i).continuousOn
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hshadow : α.surfaceShadow = γ₀ '' Icc 0 1 := by
    rw [Tangle.surfaceShadow, ← image_image Subtype.val Prod.fst, himg]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i', u, hu, rfl⟩ := mem_iUnion.1 hy
      obtain rfl := hone i'
      exact ⟨u, hdom ▸ hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨B.slidePunctured D i u, mem_iUnion.2 ⟨i, u, hdom.symm ▸ hu, rfl⟩, rfl⟩
  have hbd : ∀ c, γ₀ (endParam c) ∈ S.boundary := fun c => by
    show B.slideCurve D i (endParam c) ∈ S.boundary
    rw [B.slideCurve_end D hi c]
    exact B.edgePlace_mem_boundary _ _
  have hint : ∀ u ∈ Ioo (0 : ℝ) 1, γ₀ u ∉ S.boundary := fun u hu => by
    have hu' : u ∈ innerDomain (D.isArc i) := by rw [hi]; exact hu
    show B.slideCurve D i u ∉ S.boundary
    rw [B.slideCurve_inner D hu']
    exact B.slide_notMem_boundary (notMem_boundary_inner D hu')
  -- the arc
  obtain ⟨j, hj⟩ : ∃ j, α.arcShadow j '' Icc 0 1 = γ₀ '' Icc 0 1 := by
    obtain ⟨_, ⟨w, hw, rfl⟩, hw0⟩ := hshadow.symm.subset (mem_image_of_mem γ₀ h01)
    obtain ⟨p, hp⟩ := α.exists_endPoint_of_mem_support hw
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
        ((show (w.proj.1 : S.carrier) = γ₀ 0 from hw0) ▸ hbd false))
    refine ⟨p.1, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hshadow.subset (α.arcShadow_mem p.1 hu)
    · refine hn.isEmbeddedDiagram.subset_arcShadow p.1 (isPreconnected_Icc.image _ hγ₀c)
        hshadow.symm.subset ⟨γ₀ 0, mem_image_of_mem _ h01, _, endTime_mem p.2, ?_⟩
      rw [← hw0, ← hp]
      rfl
  set γ := α.arcShadow j
  have hγc : ContinuousOn γ (Icc 0 1) := α.continuousOn_arcShadow j
  have hγi : InjOn γ (Icc 0 1) := fun s hs u hu e =>
    (hn.isEmbeddedDiagram.2.2.2.2 j j s hs u hu (Subtype.ext e)).2
  have harcs : ∀ j', j' = j := fun j' => by
    obtain ⟨u, hu, e⟩ := hshadow.subset (α.arcShadow_mem j' h01)
    obtain ⟨v, hv, e'⟩ := hj.symm.subset ⟨u, hu, e⟩
    exact (hn.isEmbeddedDiagram.2.2.2.2 j' j 0 h01 v hv (Subtype.ext e'.symm)).1
  have hloops : α.numLoops = 0 := by
    by_contra h0
    let l : Fin α.numLoops := ⟨0, Nat.pos_of_ne_zero h0⟩
    obtain ⟨v, hv, e⟩ := hj.symm.subset (hshadow.subset
      ⟨_, ⟨α.loop l 0, .inl (mem_iUnion.2 ⟨l, 0, rfl⟩), rfl⟩, rfl⟩)
    exact hn.isEmbeddedDiagram.2.2.2.1 l j 0 v hv (Subtype.ext e.symm)
  -- the slid arc in the times of the arc
  set φ : ℝ → ℝ := fun u => invFunOn γ (Icc 0 1) (γ₀ u)
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, γ₀ u ∈ γ '' Icc 0 1 := fun u hu =>
    hj.symm.subset (mem_image_of_mem _ hu)
  have hφc : ContinuousOn φ (Icc 0 1) :=
    (continuousOn_invFunOn isCompact_Icc hγc hγi).comp hγ₀c hmem
  have hφI : MapsTo φ (Icc 0 1) (Icc 0 1) := fun u hu => invFunOn_mem (hmem u hu)
  have hφe : ∀ u ∈ Icc (0 : ℝ) 1, γ (φ u) = γ₀ u := fun u hu => invFunOn_eq (hmem u hu)
  have hγb : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ S.boundary → u = 0 ∨ u = 1 := fun u hu hb => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with h | h | h
    exacts [.inl h, .inr h, absurd ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 hb)
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (α.isTangleBand.arc_interior j u h))]
  have hγend : ∀ c, γ (endParam c) ∈ S.boundary := fun c =>
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
      (show (𝓡∂ 2).IsBoundaryPoint (α.endPoint (j, c)).proj.1 from
        α.isTangleBand.end_boundary j c)
  have hφ : (φ 0 = 0 ∧ φ 1 = 1) ∨ (φ 0 = 1 ∧ φ 1 = 0) := by
    have hsurj : ∀ v ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, φ u = v := fun v hv => by
      obtain ⟨u, hu, e⟩ := hj.subset (mem_image_of_mem γ hv)
      exact ⟨u, hu, hγi (hφI hu) hv ((hφe u hu).trans e)⟩
    have hends : ∀ c, φ (endParam c) = 0 ∨ φ (endParam c) = 1 := fun c => by
      have hc : endParam c ∈ Icc (0 : ℝ) 1 := by cases c <;> simp [endParam]
      exact hγb _ (hφI hc) ((hφe _ hc).symm ▸ hbd c)
    have hpre : ∀ c, φ 0 = endParam c ∨ φ 1 = endParam c := fun c => by
      obtain ⟨u, hu, e⟩ := hsurj (endParam c) (by cases c <;> simp [endParam])
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | h
      · exact .inl e
      · exact .inr e
      · exact absurd (hφe u hu ▸ e.symm ▸ hγend c) (hint u h)
    rcases hends false with h | h <;> rcases hends true with h' | h' <;>
      simp only [endParam] at h h' <;> have hf := hpre false <;> have ht := hpre true <;>
      simp_all [endParam]
  -- the lift
  obtain ⟨col, hcol⟩ := hn.exists_isNormalWithColour htri hG
  obtain ⟨s, H, t, hc⟩ := hcol.exists_crossesAlong j
  obtain ⟨hs0, ht1⟩ := hc.ends_mem
  have hside : ∀ {c} {r : Fin T.numFaces × Fin 3},
      γ (endParam c) ∈ (T.edge (T.side r.1 r.2)).inner →
      (T.edge (T.side r.1 r.2)).IsBoundary := fun {c r} h =>
    (T.edge _).isInterior_or_isBoundary.resolve_left fun hi' =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hi' h) (hγend c)
  have hs := hside (c := false) hs0
  have ht := hside (c := true) ht1
  obtain ⟨k₀, hk₀⟩ := T.exists_mem_chartSet (α.endPoint (j, false)).proj.1
  obtain ⟨L, hLc, hL, -⟩ := exists_lift_on_convex (T := T) (w := T.freeSheets) (convex_Icc 0 1)
    hγc (fun u _ => (α.arc j u).proj.1.2) (x₀ := 0) h01
    (congrArg Subtype.val (T.crossingProj_sheetPoint T.freeSheets hk₀ 1))
  have hLφ : ∀ u ∈ Icc (0 : ℝ) 1,
      (T.crossingProj T.freeSheets ((L ∘ φ) u)).1 = B.slideCurve D i u := fun u hu =>
    (hL _ (hφI hu)).trans (hφe u hu)
  have hw : ∀ {r : Fin T.numFaces × Fin 3}, (T.edge (T.side r.1 r.2)).IsBoundary →
      T.sideWeight r = 1 := fun h => T.sideWeight_of_isBoundary h
  have hsheet := hc.sheet_eq T hLc hL
  rw [hw hs, hw ht, inv_one, one_mul, one_mul] at hsheet
  obtain ⟨y, hy⟩ : ∃ y, s(T.cuspMk T.freeSheets f k y, T.cuspMk T.freeSheets f (k + 1) y) =
      s(T.cuspMk T.freeSheets s.1 (s.2 + 1)
          (T.sheet T.freeSheets (.inr (T.side s.1 s.2)) (L 0)),
        T.cuspMk T.freeSheets t.1 (t.2 + 1)
          (T.sheet T.freeSheets (.inr (T.side t.1 t.2)) (L 1))) := by
    rcases hφ with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · obtain ⟨y, hy⟩ := B.exists_cuspMk_eq_of_slideCurve hi hh (hLc.comp hφc hφI) hLφ hs ht
        (by rw [show B.slideCurve D i 0 = _ from (hφe 0 h01).symm, e₀]; exact hs0)
        (by rw [show B.slideCurve D i 1 = _ from (hφe 1 h11).symm, e₁]; exact ht1)
      exact ⟨y, by simpa [e₀, e₁] using hy⟩
    · obtain ⟨y, hy⟩ := B.exists_cuspMk_eq_of_slideCurve hi hh (hLc.comp hφc hφI) hLφ ht hs
        (by rw [show B.slideCurve D i 0 = _ from (hφe 0 h01).symm, e₀]; exact ht1)
        (by rw [show B.slideCurve D i 1 = _ from (hφe 1 h11).symm, e₁]; exact hs0)
      exact ⟨y, hy.trans (by simp only [comp_apply, e₀, e₁]; exact Sym2.eq_swap)⟩
  rw [hsheet] at hy
  obtain ⟨hcount, hturn⟩ := hc.ncard_and_turn_of_edge_cusps
    (T.not_transGen_nextCorner fun p hp => B.mem_boundary hp) hs ht hy
  refine ⟨fun e => ?_, hloops, j, harcs, hturn⟩
  rw [← hcount e, IdealTriangulation.crossingCount]
  refine congrArg Nat.cast ?_
  rw [← (hγi.mono fun u hu => hu.1 :
    InjOn γ {u | u ∈ Icc (0 : ℝ) 1 ∧ γ u ∈ (T.edge e).inner}).ncard_image]
  refine congrArg Set.ncard (Set.ext fun x => ⟨fun ⟨hx, hxe⟩ => ?_, ?_⟩)
  · obtain ⟨u, hu, rfl⟩ := hj.symm.subset (hshadow.subset hx)
    exact ⟨u, ⟨hu, hxe⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hue⟩, rfl⟩
    exact ⟨α.arcShadow_mem j hu, hue⟩

end Canon.MarkedSurface.ShiftBoxes

end
