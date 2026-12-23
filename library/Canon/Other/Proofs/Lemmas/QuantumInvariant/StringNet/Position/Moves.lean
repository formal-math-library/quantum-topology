import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Dilation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.EmbeddedSquare
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.GraphMove
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.PartMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Position.Defs

/-!
# Moving coloured graphs by maps of a surface

An injective continuous map of an oriented surface that keeps the part `U`, fixes the boundary
points and keeps positive maps positive carries coloured graphs in `U` to coloured graphs, and a
family of such maps that starts at the identity carries them by isotopies. An isotopy of the plane
with compact support, carried into the surface by a positive chart, is such a family.

## Main definitions

* `Canon.StringNet.IsMove`, `Canon.StringNet.IsMoveFamily`: the maps and the families.
* `Canon.StringNet.ColouredGraph.mapMove`: the moved graph.
* `Canon.StringNet.GraphData.map`: graph data moved by a map.
* `Canon.StringNet.chartTransfer`: a map of the plane carried into the surface by a chart.

## Main results

* `Canon.StringNet.GraphData.AgreeOutside.mapMove`: agreement goes along with a move.
* `Canon.StringNet.ColouredGraph.isIsotopic_mapMove`: a family moves a graph by an isotopy.
* `Canon.StringNet.exists_isMoveFamily_chartTransfer`: supported isotopies give families.
-/

open CategoryTheory MonoidalCategory Set Function Filter
open scoped Topology

noncomputable section

namespace Canon.StringNet

universe s v u

variable {S : Type s} [TopologicalSpace S] {o : SurfaceOrientation S} {U Q : Set S}

/-- A continuous injective map of the surface that keeps `U` and the interior, fixes `Q` and
keeps positive maps positive. -/
structure IsMove (o : SurfaceOrientation S) (U Q : Set S) (Φ : S → S) : Prop where
  /-- It is continuous. -/
  continuous : Continuous Φ
  /-- It is injective. -/
  injective : Injective Φ
  /-- It keeps `U`. -/
  mapsTo : MapsTo Φ U U
  /-- It keeps the interior of the surface. -/
  mapsTo_interior : MapsTo Φ (manifoldInterior 2 S) (manifoldInterior 2 S)
  /-- It fixes `Q`. -/
  fixes : ∀ x ∈ Q, Φ x = x
  /-- It keeps positive maps positive. -/
  positive : ∀ (h : ℂ → S) p, o.IsPositiveAt h p → o.IsPositiveAt (Φ ∘ h) p

/-- A family of moves that starts at the identity. -/
structure IsMoveFamily (o : SurfaceOrientation S) (U Q : Set S) (H : ℝ → S → S) : Prop where
  /-- It is continuous. -/
  continuous : Continuous (uncurry H)
  /-- At every time it is a move. -/
  isMove : ∀ t, IsMove o U Q (H t)
  /-- It starts at the identity. -/
  zero : ∀ x, H 0 x = x

/-- The composite of two moves is a move. -/
theorem IsMove.comp {Φ Ψ : S → S} (hΦ : IsMove o U Q Φ) (hΨ : IsMove o U Q Ψ) :
    IsMove o U Q (Φ ∘ Ψ) where
  continuous := hΦ.continuous.comp hΨ.continuous
  injective := hΦ.injective.comp hΨ.injective
  mapsTo := hΦ.mapsTo.comp hΨ.mapsTo
  mapsTo_interior := hΦ.mapsTo_interior.comp hΨ.mapsTo_interior
  fixes x hx := by rw [comp_apply, hΨ.fixes x hx, hΦ.fixes x hx]
  positive h p hp := hΦ.positive _ p (hΨ.positive h p hp)

/-- The identity is a move. -/
theorem isMove_id : IsMove o U Q id :=
  ⟨continuous_id, injective_id, mapsTo_id _, mapsTo_id _, fun _ _ => rfl, fun _ _ h => h⟩

/-- The constant family at the identity. -/
theorem isMoveFamily_id : IsMoveFamily o U Q fun _ => id :=
  ⟨continuous_snd, fun _ => isMove_id, fun _ => rfl⟩

/-- Composites at equal times of two families form a family. -/
theorem IsMoveFamily.comp {H K : ℝ → S → S} (hH : IsMoveFamily o U Q H)
    (hK : IsMoveFamily o U Q K) : IsMoveFamily o U Q fun t => H t ∘ K t :=
  ⟨hH.continuous.comp (continuous_fst.prodMk hK.continuous), fun t => (hH.isMove t).comp
      (hK.isMove t),
    fun x => by rw [comp_apply, hK.zero, hH.zero]⟩

/-- A move carries embedded squares to embedded squares. -/
theorem IsMove.isEmbeddedSquare [T2Space S] {Φ : S → S} (hΦ : IsMove o U Q Φ) {h : ℂ → S}
    (hh : IsEmbeddedSquare o (U \ Q) h) : IsEmbeddedSquare o (U \ Q) (Φ ∘ h) where
  isEmbedding := isEmbedding_domRestrict (hΦ.continuous.comp_continuousOn hh.continuousOn)
    fun _ ha _ hb e => hh.injOn ha hb (hΦ.injective e)
  mapsTo _ hz := ⟨hΦ.mapsTo (hh.mapsTo hz).1, fun hq =>
    (hh.mapsTo hz).2 (hΦ.injective (hΦ.fixes _ hq) ▸ hq)⟩
  positive z hz := hΦ.positive h z (hh.positive z hz)

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [T2Space S] {B : BoundaryValue S C} (G : ColouredGraph o U B) {Φ : S → S}

/-- A graph moved by a map. -/
def ColouredGraph.mapMove (hΦ : IsMove o U (range B.point) Φ) : ColouredGraph o U B where
  toGraphData := { G.toGraphData with
    vertex := fun v => Φ (G.vertex v)
    edge := fun e t => Φ (G.edge e t) }
  vertex_injective := hΦ.injective.comp G.vertex_injective
  continuousOn_edge e := hΦ.continuous.comp_continuousOn (G.continuousOn_edge e)
  edge_zero e := congrArg Φ (G.edge_zero e)
  edge_one e := by
    show Φ (G.edge e 1) = _
    rw [G.edge_one]
    rcases G.target e with v | b
    · rfl
    · exact hΦ.fixes _ ⟨b, rfl⟩
  edge_injOn e a ha b hb h := G.edge_injOn e ha hb (hΦ.injective h)
  edge_mem e t ht := by
    refine ⟨⟨hΦ.mapsTo (G.edge_mem e t ht).1.1, hΦ.mapsTo_interior (G.edge_mem e t ht).1.2⟩, ?_⟩
    rintro (⟨v, hv⟩ | ⟨b, hb⟩)
    · exact (G.edge_mem e t ht).2 (Or.inl ⟨v, hΦ.injective hv⟩)
    · exact (G.edge_mem e t ht).2
        (Or.inr ⟨b, hΦ.injective ((hΦ.fixes _ ⟨b, rfl⟩).trans hb)⟩)
  edge_disjoint e e' hne t ht t' ht' h :=
    G.edge_disjoint e e' hne t ht t' ht' (hΦ.injective h)
  existsUnique_leg := G.existsUnique_leg
  leg_colour := G.leg_colour
  nodup_halfEdges := G.nodup_halfEdges
  mem_halfEdges := G.mem_halfEdges
  star v := by
    obtain ⟨h, hh, ⟨z, hz, hze⟩, hp⟩ := G.star v
    refine ⟨Φ ∘ h, ⟨isEmbedding_domRestrict (hΦ.continuous.comp_continuousOn hh.continuousOn)
      fun a ha b hb e => hh.injOn ha hb (hΦ.injective e), fun a ha => ⟨hΦ.mapsTo (hh.mapsTo ha).1,
        fun ⟨b, hb⟩ => (hh.mapsTo ha).2 ⟨b, hΦ.injective ((hΦ.fixes _ ⟨b, rfl⟩).trans hb)⟩⟩,
      fun a ha => hΦ.positive h a (hh.positive a ha)⟩, ⟨z, hz, congrArg Φ hze⟩, ?_⟩
    exact ({ vertexMap := id, edgeMap := id, scale := fun _ => 1
             scale_mem := fun _ => by norm_num
             scale_end := fun _ _ _ => rfl
             vertex_eq := fun _ => rfl
             edge_eq := fun _ t _ => by simp
             colour_eq := fun _ => rfl
             halfEdges_eq := fun _ => by simp
             vertexColour_eq := fun _ => ⟨rfl, by simp⟩
             vertex_cover := fun v _ => ⟨v, rfl⟩
             edge_cover := fun e t ht _ => ⟨e, t, ht, rfl⟩ } :
      G.toGraphData.PartMap { G.toGraphData with
        vertex := fun v => Φ (G.vertex v)
        edge := fun e t => Φ (G.edge e t) } Φ U).presents
      hΦ.injective
      (fun v a ha hd => by have := (G.mem_halfEdges v a).1 ha; rwa [hd] at this)
      (fun w hw => (hh.mapsTo hw).1) hp

/-- A family of moves carries a graph by an isotopy. -/
theorem ColouredGraph.isIsotopic_mapMove {H : ℝ → S → S}
    (hH : IsMoveFamily o U (range B.point) H) : G.IsIsotopic (G.mapMove (hH.isMove 1)) := by
  refine ⟨fun t v => H t (G.vertex v), fun t e s => H t (G.edge e s), fun v => ?_, fun e => ?_,
    ⟨funext fun v => hH.zero _, funext fun e => funext fun s => hH.zero _⟩,
    fun t _ => ⟨G.mapMove (hH.isMove t), rfl⟩, rfl⟩
  · exact (hH.continuous.comp (continuous_id.prodMk continuous_const) :
      Continuous fun t : ℝ => H t (G.vertex v)).continuousOn
  · exact hH.continuous.comp_continuousOn (f := fun y : ℝ × ℝ => (y.1, G.edge e y.2))
      (continuous_fst.continuousOn.prodMk
        ((G.continuousOn_edge e).comp continuous_snd.continuousOn fun y hy => hy.2))

/-- Graph data moved by a map of the surface. -/
abbrev GraphData.map (G : GraphData B) (Φ : S → S) : GraphData B :=
  { G with
    vertex := fun v => Φ (G.vertex v)
    edge := fun e t => Φ (G.edge e t) }

omit [TopologicalSpace S] in
/-- What occurs outside a set occurs outside its image after both graphs are moved. -/
theorem GraphData.OccursOutside.map {G G' : GraphData B} {K : Set S}
    (h : G.OccursOutside G' K) (Φ : S → S) : (G.map Φ).OccursOutside (G'.map Φ) (Φ '' K) := by
  refine ⟨fun e a ha b hb hab hout => ?_, fun v hv => ?_⟩
  · obtain ⟨e', ψ, h1, h2, h3, h4, h5⟩ := h.1 e a ha b hb hab fun t ht hm =>
      hout t ht ⟨_, hm, rfl⟩
    exact ⟨e', ψ, h1, h2, h3, h4, fun t ht => congrArg Φ (h5 t ht)⟩
  · obtain ⟨v', h1, he, h2, h3⟩ := h.2 v fun hm => hv ⟨_, hm, rfl⟩
    refine ⟨v', congrArg Φ h1, he, h2, fun i a hia => ?_⟩
    obtain ⟨a', ha', ε, hε, ψ, p1, p2, p3, p4, p5⟩ := h3 i a hia
    exact ⟨a', ha', ε, hε, ψ, p1, p2, p3, p4, fun t ht => congrArg Φ (p5 t ht)⟩

/-- A moved graph presents the moved pictures. -/
theorem ColouredGraph.presents_mapMove (G : ColouredGraph o U B) (hΦ : IsMove o U (range B.point) Φ)
    {h : ℂ → S} (hh : MapsTo h unitSquare U) {L : List (TangleEnd C)} {N : SlicedNet C L}
    (hp : G.Presents h N) : (G.mapMove hΦ).Presents (Φ ∘ h) N :=
  ({ vertexMap := id, edgeMap := id, scale := fun _ => 1
     scale_mem := fun _ => by norm_num
     scale_end := fun _ _ _ => rfl
     vertex_eq := fun _ => rfl
     edge_eq := fun _ t _ => by simp [ColouredGraph.mapMove]
     colour_eq := fun _ => rfl
     halfEdges_eq := fun _ => by simp [ColouredGraph.mapMove]
     vertexColour_eq := fun _ => ⟨rfl, by simp [ColouredGraph.mapMove]⟩
     vertex_cover := fun v _ => ⟨v, rfl⟩
     edge_cover := fun e t ht _ => ⟨e, t, ht, rfl⟩ } :
    G.toGraphData.PartMap (G.mapMove hΦ).toGraphData Φ U).presents
    hΦ.injective
    (fun v a ha hd => by have := (G.mem_halfEdges v a).1 ha; rwa [hd] at this) hh hp

/-- Moved graphs agree outside the moved set. -/
theorem GraphData.AgreeOutside.mapMove {G G' : ColouredGraph o U B} {K : Set S}
    (hK : G.AgreeOutside G'.toGraphData K) (hΦ : IsMove o U (range B.point) Φ) :
    (G.mapMove hΦ).AgreeOutside (G'.mapMove hΦ).toGraphData (Φ '' K) :=
  ⟨hK.1.map Φ, hK.2.map Φ⟩

/-- A point is moved into the moved graph only from the graph. -/
theorem ColouredGraph.map_mem_support_iff (hΦ : IsMove o U (range B.point) Φ) {x : S} :
    Φ x ∈ (G.mapMove hΦ).support ↔ x ∈ G.support := by
  simp [GraphData.support, ColouredGraph.mapMove, hΦ.injective.eq_iff]

/-- The moved graph is transversal to the moved cuts. -/
theorem ColouredGraph.isTransversal_mapMove {κ : Type*} {a a' : κ → ℝ → S}
    (hΦ : IsMove o U (range B.point) Φ) (hG : G.IsTransversal o U a)
    (ha : ∀ i, EqOn (a' i) (Φ ∘ a i) (Icc 0 1)) :
    (G.mapMove hΦ).IsTransversal o U a' := by
  have himg : ∀ i, a' i '' Icc 0 1 = Φ '' (a i '' Icc 0 1) := fun i => by
    rw [(ha i).image_eq, image_comp]
  refine ⟨fun v i hv => hG.vertex_notMem v i ?_, fun i => (hG.finite i).subset fun t ht =>
      ⟨ht.1, ?_⟩,
    fun i t ht hm => ?_⟩
  · rw [himg] at hv
    obtain ⟨x, hx, hxv⟩ := hv
    exact hΦ.injective hxv ▸ hx
  · have h := ht.2
    rwa [ha i ht.1, comp_apply, G.map_mem_support_iff hΦ] at h
  · rw [ha i (Ioo_subset_Icc_self ht), comp_apply, G.map_mem_support_iff hΦ] at hm
    obtain ⟨h, hh, hc, hz⟩ := hG.crossing i t ht hm
    refine ⟨Φ ∘ h, ⟨isEmbedding_domRestrict (hΦ.continuous.comp_continuousOn hh.continuousOn)
      fun a ha b hb e => hh.injOn ha hb (hΦ.injective e), fun a ha => ⟨hΦ.mapsTo (hh.mapsTo ha).1,
        fun ⟨b, hb⟩ => (hh.mapsTo ha).2 ⟨b, hΦ.injective ((hΦ.fixes _ ⟨b, rfl⟩).trans hb)⟩⟩,
      fun a ha => hΦ.positive h a (hh.positive a ha)⟩, ?_, fun z hz' => ⟨?_, fun j => ?_⟩⟩
    · rw [comp_apply, hc, ha i (Ioo_subset_Icc_self ht), comp_apply]
    · exact (G.map_mem_support_iff hΦ).trans (hz z hz').1
    · rw [himg, comp_apply, hΦ.injective.mem_set_image]
      exact (hz z hz').2 j

end Graph

section Transfer

open scoped Classical in
/-- A map of the plane carried into the surface by a chart, the identity off the chart. -/
def chartTransfer (P : OpenPartialHomeomorph ℂ S) (h : ℂ → ℂ) (x : S) : S :=
  if x ∈ P.target then P (h (P.symm x)) else x

variable (P : OpenPartialHomeomorph ℂ S) {K : Set ℂ} {h : ℂ → ℂ}

theorem chartTransfer_apply {z : ℂ} (hz : z ∈ P.source) :
    chartTransfer P h (P z) = P (h z) := by
  rw [chartTransfer, if_pos (P.map_source hz), P.left_inv hz]

/-- An injective map that fixes the points off a part of the source keeps the source. -/
theorem mapsTo_source_of_fix (hK : K ⊆ P.source) (hi : Injective h) (hf : ∀ z ∉ K, h z = z) :
    MapsTo h P.source P.source := fun z hz => by
  by_contra hne
  exact hne (by rw [hi (hf _ fun hm => hne (hK hm))]; exact hz)

/-- Off the image of the support the carried map is the identity. -/
theorem chartTransfer_of_notMem (hf : ∀ z ∉ K, h z = z) {x : S} (hx : x ∉ P '' K) :
    chartTransfer P h x = x := by
  by_cases hT : x ∈ P.target
  · rw [chartTransfer, if_pos hT, hf _ fun hm => hx ⟨_, hm, P.right_inv hT⟩, P.right_inv hT]
  · exact if_neg hT

theorem injective_chartTransfer (hK : K ⊆ P.source) (hi : Injective h) (hf : ∀ z ∉ K, h z = z) :
    Injective (chartTransfer P h) := fun x y e => by
  have hm := mapsTo_source_of_fix P hK hi hf
  unfold chartTransfer at e
  by_cases hx : x ∈ P.target <;> by_cases hy : y ∈ P.target
  · rw [if_pos hx, if_pos hy] at e
    exact P.symm.injOn hx hy (hi (P.injOn (hm (P.map_target hx)) (hm (P.map_target hy)) e))
  · rw [if_pos hx, if_neg hy] at e
    exact absurd (e ▸ P.map_source (hm (P.map_target hx))) hy
  · rw [if_neg hx, if_pos hy] at e
    exact absurd (e ▸ P.map_source (hm (P.map_target hy))) hx
  · rwa [if_neg hx, if_neg hy] at e

variable [T2Space S] {Hc : ℝ → ℂ → ℂ}

/-- The carried family of a family of maps with a common compact support is continuous. -/
theorem continuous_chartTransfer (hK : K ⊆ P.source) (hKc : IsCompact K)
    (hc : Continuous (uncurry Hc)) (hi : ∀ t, Injective (Hc t))
    (hf : ∀ t, ∀ z ∉ K, Hc t z = z) :
    Continuous fun x : ℝ × S => chartTransfer P (Hc x.1) x.2 := by
  have hT : IsClosed (P '' K) := (hKc.image_of_continuousOn (P.continuousOn.mono hK)).isClosed
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  by_cases hx : x ∈ P '' K
  · obtain ⟨z, hz, rfl⟩ := hx
    have hmem : P z ∈ P.target := P.map_source (hK hz)
    have h1 : ContinuousAt (fun y : ℝ × S => P (Hc y.1 (P.symm y.2))) (t, P z) :=
      (P.continuousAt (mapsTo_source_of_fix P hK (hi t) (hf t) (P.map_target hmem))).comp
        (f := fun y : ℝ × S => Hc y.1 (P.symm y.2))
        (hc.continuousAt.comp (f := fun y : ℝ × S => (y.1, P.symm y.2))
          (continuousAt_fst.prodMk ((P.continuousAt_symm hmem).comp
            (f := Prod.snd) (x := (t, P z)) continuousAt_snd)))
    refine h1.congr ?_
    filter_upwards [continuousAt_snd.eventually_mem (P.open_target.mem_nhds hmem)] with y hy
    rw [chartTransfer, if_pos hy]
  · refine continuousAt_snd.congr ?_
    filter_upwards [continuousAt_snd.eventually_mem (hT.isOpen_compl.mem_nhds hx)] with y hy
    exact (chartTransfer_of_notMem P (hf y.1) hy).symm

/-- A compactly supported isotopy of the plane, carried into the surface by a positive chart
whose part over the support is in `U` away from `Q`, is a family of moves. -/
theorem exists_isMoveFamily_chartTransfer (hP : ∀ z ∈ P.source, o.IsPositiveAt P z)
    (hK : K ⊆ P.source) (hKc : IsCompact K) (hKU : P '' K ⊆ U \ Q)
    (hc : Continuous (uncurry Hc)) (hi : ∀ t, Injective (Hc t)) (h0 : ∀ z, Hc 0 z = z)
    (hf : ∀ t, ∀ z ∉ K, Hc t z = z) :
    IsMoveFamily o U Q fun t => chartTransfer P (Hc t) := by
  have hcont := continuous_chartTransfer P hK hKc hc hi hf
  have hKK : ∀ t, MapsTo (Hc t) K K := fun t z hz => by
    by_contra hne
    exact hne (by rw [hi t (hf t _ hne)]; exact hz)
  have hpres : ∀ t p, IsPlaneOrientationPreservingAt (Hc t) p := fun t =>
    isPlaneOrientationPreservingAt_of_isotopy (fun s => Hc (s * t))
      (hc.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd))
      (fun s _ => hi _) (funext fun z => by simp [h0]) (by simp)
  refine ⟨hcont, fun t => ?_, fun x => ?_⟩
  · have hm := mapsTo_source_of_fix P hK (hi t) (hf t)
    have hin : ∀ x ∈ P '' K, chartTransfer P (Hc t) x ∈ P '' K := by
      rintro _ ⟨z, hz, rfl⟩
      rw [chartTransfer_apply P (hK hz)]
      exact mem_image_of_mem P (hKK t hz)
    refine ⟨hcont.comp (Continuous.prodMk_right t),
      injective_chartTransfer P hK (hi t) (hf t), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
      fun g p hg => ?_⟩
    · by_cases hxK : x ∈ P '' K
      · exact (hKU (hin x hxK)).1
      · rwa [chartTransfer_of_notMem P (hf t) hxK]
    · by_cases hxK : x ∈ P '' K
      · obtain ⟨z, hz, he⟩ := hin x hxK
        exact he ▸ (hP z (hK hz)).1
      · rwa [chartTransfer_of_notMem P (hf t) hxK]
    · exact chartTransfer_of_notMem P (hf t) fun hxK => (hKU hxK).2 hx
    · by_cases hxK : g p ∈ P '' K
      · obtain ⟨z, hz, he⟩ := hxK
        have hmem : g p ∈ P.target := he ▸ P.map_source (hK hz)
        have hk : IsPlaneOrientationPreservingAt (P.symm ∘ g) p :=
          SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp
            (e := P.symm) (by simpa using hP _ (P.map_target hmem)) hg (by simpa using hmem)
        have hHt : Continuous (Hc t) := hc.comp (Continuous.prodMk_right t)
        have hout : o.IsPositiveAt (P ∘ Hc t) (P.symm (g p)) :=
          (hP _ (hm (P.map_target hmem))).comp (hpres t _) hHt.continuousAt
            (P.open_source.mem_nhds (hm (P.map_target hmem))) P.continuousOn P.injOn
        refine (hout.comp (f := P.symm ∘ g) hk ((P.continuousAt_symm hmem).comp hg.2.1)
          (P.open_source.mem_nhds (P.map_target hmem)) (P.continuousOn.comp hHt.continuousOn hm)
          fun a ha b hb e => hi t (P.injOn (hm ha) (hm hb) e)).congr ?_
        filter_upwards [hg.2.1.eventually_mem (P.open_target.mem_nhds hmem)] with y hy
        simp [chartTransfer, hy]
      · refine hg.congr ?_
        filter_upwards [hg.2.1.eventually_mem
          ((hKc.image_of_continuousOn (P.continuousOn.mono hK)).isClosed.isOpen_compl.mem_nhds hxK)]
          with y hy
        exact (chartTransfer_of_notMem P (hf t) hy).symm
  · by_cases hx : x ∈ P.target
    · simp [chartTransfer, hx, h0]
    · exact if_neg hx

end Transfer

end Canon.StringNet
