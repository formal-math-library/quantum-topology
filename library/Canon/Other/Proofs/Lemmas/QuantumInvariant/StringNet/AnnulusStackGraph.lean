import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusStack
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Dilation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.EmbeddedSquare
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.JunctionStar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.PartMap

/-!
# A stack of annulus graphs is a coloured graph

The two graphs are parts of their stack, and each junction has a small disc in which the stack is
a straight two-valent vertex.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe v u

section

variable {S : Type*} [TopologicalSpace S] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

omit [TopologicalSpace S] in
/-- The colour of a vertex given by its index in a finite type. -/
theorem GraphData.ofFintype_vertexColour_heq {B : BoundaryValue S C} {P E : Type} [Fintype P]
    [Fintype E] {vertex : P → S} {edge : E → ℝ → S} {source : E → P}
    {target : E → P ⊕ Fin B.size} {colour : E → C} {halfEdges : P → List (TangleEnd E)}
    {φ : ∀ p, 𝟙_ C ⟶ endsObject id ((halfEdges p).map fun a => (colour a.1, a.2))} (p : P) :
    HEq ((GraphData.ofFintype vertex edge source target colour halfEdges φ).vertexColour
      (Fintype.equivFin P p)) (φ p) :=
  (comp_eqToHom_heq _ _).trans (congr_arg_heq φ ((Fintype.equivFin P).symm_apply_apply p))

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {V W X : BoundaryValue Circle C}
  (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W))
  (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X))

namespace Stack

omit [PivotalCategory C] in
/-- The part filled by an inner edge is an initial part. -/
theorem innerScale_mem (e : Fin G.numEdges) : innerScale G e ∈ Ioc (0 : ℝ) 1 := by
  unfold innerScale; split_ifs <;> norm_num

omit [PivotalCategory C] in
/-- The part filled by an outer edge is an initial part. -/
theorem outerScale_mem (e : Fin F.numEdges) : outerScale F e ∈ Ioc (0 : ℝ) 1 := by
  unfold outerScale; split_ifs <;> norm_num

theorem mem_radialMap_image_annulus {f : ℝ → ℝ} (hf : IsRadiusChange f) {z : ℂ}
    (hz : z ∈ radialMap f '' annulus) : ‖z‖ ∈ f '' Ioo (1 : ℝ) 2 := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨‖w‖, hw, (norm_radialMap hf w).symm⟩

theorem vertexColour_inner (p : Fin G.numVertices) :
    ∃ he : G.ends p = (stackData G F).ends (innerVertex G F p),
      G.vertexColour p ≫ eqToHom (congrArg (endsObject id) he) =
        (stackData G F).vertexColour (innerVertex G F p) := by
  refine ⟨?_, ?_⟩
  · rw [GraphData.ends, GraphData.ends, halfEdges_inner, List.map_map]
    simp [Function.comp_def, colour_inner]
  · refine eq_of_heq ((comp_eqToHom_heq _ _).trans ?_)
    simp only [stackData, collarInsertion, innerVertex, place]
    refine (HEq.trans ?_ (GraphData.ofFintype_vertexColour_heq _).symm)
    exact (comp_eqToHom_heq _ _).symm

theorem vertexColour_outer (p : Fin F.numVertices) :
    ∃ he : F.ends p = (stackData G F).ends (outerVertex G F p),
      F.vertexColour p ≫ eqToHom (congrArg (endsObject id) he) =
        (stackData G F).vertexColour (outerVertex G F p) := by
  refine ⟨?_, ?_⟩
  · rw [GraphData.ends, GraphData.ends, halfEdges_outer, List.map_map]
    simp [Function.comp_def, colour_outer]
  · refine eq_of_heq ((comp_eqToHom_heq _ _).trans ?_)
    simp only [stackData, collarInsertion, outerVertex, place]
    refine (HEq.trans ?_ (GraphData.ofFintype_vertexColour_heq _).symm)
    exact (comp_eqToHom_heq _ _).symm

theorem vertexColour_junction (x : Fin W.size) :
    ∃ he : [((W.colour x : C), false), ((W.colour x)ᘁ, false)] =
        (stackData G F).ends (junction G F x),
      junctionColour (W.colour x) ≫ eqToHom (congrArg (endsObject id) he) =
        (stackData G F).vertexColour (junction G F x) := by
  refine ⟨?_, ?_⟩
  · rw [GraphData.ends, halfEdges_junction]
    simp [colour_inner, colour_outer, innerLeg, outerLeg, ColouredGraph.colour_leg]
  · refine eq_of_heq ((comp_eqToHom_heq _ _).trans ?_)
    simp only [stackData, collarInsertion, junction, place]
    refine (HEq.trans ?_ (GraphData.ofFintype_vertexColour_heq _).symm)
    exact (comp_eqToHom_heq _ _).symm

/-- The inner graph as a part of the stack. -/
def innerPart : G.toGraphData.PartMap (stackData G F) (radialMap innerRadius) annulus where
  vertexMap := innerVertex G F
  edgeMap := innerEdge G F
  scale := innerScale G
  scale_mem := innerScale_mem G
  scale_end e v h := if_neg fun ⟨x, hx⟩ => by
    rw [hx, innerLeg, G.target_leg] at h
    exact Sum.inr_ne_inl h
  vertex_eq := vertex_inner G F
  edge_eq e t ht := by
    rcases inner_cases G F e with ⟨x, he, -, -, hedge⟩ | ⟨hne, -, hedge⟩
    · rw [innerScale, if_pos ⟨x, he⟩, hedge _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        if_pos (by linarith [ht.2]), show 2 * (1 / 2 * t) = t by ring]
    · rw [innerScale, if_neg fun ⟨x, hx⟩ => hne x hx, one_mul, hedge t ht]
  colour_eq := colour_inner G F
  halfEdges_eq := halfEdges_inner G F
  vertexColour_eq := vertexColour_inner G F
  vertex_cover v hv := by
    obtain ⟨r, hr, hr'⟩ := mem_radialMap_image_annulus isRadiusChange_innerRadius hv
    have hr2 := (innerRadius_mem (r := r)).2.1 hr
    rcases exists_place G F v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨p, rfl⟩
    · linarith [(norm_vertex_outer G F p).1, hr2.2, hr']
    · linarith [norm_vertex_junction G F x, hr2.2, hr']
  edge_cover e' t ht hm := by
    obtain ⟨r, hr, hr'⟩ := mem_radialMap_image_annulus isRadiusChange_innerRadius hm
    have hr2 := (innerRadius_mem (r := r)).2.1 hr
    rw [hr'] at hr2
    rcases exists_arc G F e' with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rcases inner_cases G F f with ⟨x, -, -, -, hedge⟩ | ⟨-, -, hedge⟩
      · rw [hedge t ht] at hr2
        rw [hedge t ht]
        split_ifs with h
        · exact ⟨f, 2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
        · rw [if_neg h, norm_annulusPoint _ (by linarith [ht.1])] at hr2
          linarith [hr2.2, not_le.1 h]
      · exact ⟨f, t, ht, hedge t ht⟩
    · exfalso
      rcases outer_cases G F f with ⟨x, -, -, -, hedge⟩ | ⟨-, -, hedge⟩
      · rw [hedge t ht] at hr2
        split_ifs at hr2 with h
        · rw [norm_radialMap isRadiusChange_outerRadius] at hr2
          linarith [hr2.2, ((outerRadius_mem (r := ‖F.edge f (2 * t)‖)).1
            (F.edge_mem_closedAnnulus f ⟨by linarith [ht.1], by linarith⟩)).1]
        · rw [norm_annulusPoint _ (by linarith [ht.2])] at hr2
          linarith [hr2.2, ht.2]
      · rw [hedge t ht, norm_radialMap isRadiusChange_outerRadius] at hr2
        linarith [hr2.2, ((outerRadius_mem (r := ‖F.edge f t‖)).1
          (F.edge_mem_closedAnnulus f ht)).1]

/-- The outer graph as a part of the stack. -/
def outerPart : F.toGraphData.PartMap (stackData G F) (radialMap outerRadius) annulus where
  vertexMap := outerVertex G F
  edgeMap := outerEdge G F
  scale := outerScale F
  scale_mem := outerScale_mem F
  scale_end e v h := if_neg fun ⟨x, hx⟩ => by
    rw [hx, outerLeg, F.target_leg] at h
    exact Sum.inr_ne_inl h
  vertex_eq := vertex_outer G F
  edge_eq e t ht := by
    rcases outer_cases G F e with ⟨x, he, -, -, hedge⟩ | ⟨hne, -, hedge⟩
    · rw [outerScale, if_pos ⟨x, he⟩, hedge _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        if_pos (by linarith [ht.2]), show 2 * (1 / 2 * t) = t by ring]
    · rw [outerScale, if_neg fun ⟨x, hx⟩ => hne x hx, one_mul, hedge t ht]
  colour_eq := colour_outer G F
  halfEdges_eq := halfEdges_outer G F
  vertexColour_eq := vertexColour_outer G F
  vertex_cover v hv := by
    obtain ⟨r, hr, hr'⟩ := mem_radialMap_image_annulus isRadiusChange_outerRadius hv
    have hr2 := (outerRadius_mem (r := r)).2.1 hr
    rcases exists_place G F v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩
    · linarith [(norm_vertex_inner G F p).2, hr2.1, hr']
    · exact ⟨p, rfl⟩
    · linarith [norm_vertex_junction G F x, hr2.1, hr']
  edge_cover e' t ht hm := by
    obtain ⟨r, hr, hr'⟩ := mem_radialMap_image_annulus isRadiusChange_outerRadius hm
    have hr2 := (outerRadius_mem (r := r)).2.1 hr
    rw [hr'] at hr2
    rcases exists_arc G F e' with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · exfalso
      rcases inner_cases G F f with ⟨x, -, -, -, hedge⟩ | ⟨-, -, hedge⟩
      · rw [hedge t ht] at hr2
        split_ifs at hr2 with h
        · rw [norm_radialMap isRadiusChange_innerRadius] at hr2
          linarith [hr2.1, ((innerRadius_mem (r := ‖G.edge f (2 * t)‖)).1
            (G.edge_mem_closedAnnulus f ⟨by linarith [ht.1], by linarith⟩)).2]
        · rw [norm_annulusPoint _ (by linarith [ht.1])] at hr2
          linarith [hr2.1, ht.2]
      · rw [hedge t ht, norm_radialMap isRadiusChange_innerRadius] at hr2
        linarith [hr2.1, ((innerRadius_mem (r := ‖G.edge f t‖)).1
          (G.edge_mem_closedAnnulus f ht)).2]
    · rcases outer_cases G F f with ⟨x, -, -, -, hedge⟩ | ⟨-, -, hedge⟩
      · rw [hedge t ht] at hr2
        rw [hedge t ht]
        split_ifs with h
        · exact ⟨f, 2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
        · rw [if_neg h, norm_annulusPoint _ (by linarith [ht.2])] at hr2
          linarith [hr2.1, not_le.1 h]
      · exact ⟨f, t, ht, hedge t ht⟩

theorem star_inner (p : Fin G.numVertices) : ∃ h : ℂ → ℂ,
    IsEmbeddedSquare SurfaceOrientation.plane (annulus \ range (annulusValue V X).point) h ∧
    (stackData G F).vertex (innerVertex G F p) ∈ h '' unitSquare ∧
    (stackData G F).Presents h (.vertex [] [] .empty ((stackData G F).ends (innerVertex G F p))
      ((stackData G F).vertexColour (innerVertex G F p))) := by
  obtain ⟨h, hh, ⟨z, hz, hze⟩, hp⟩ := G.star p
  obtain ⟨he, hc⟩ := vertexColour_inner G F p
  refine ⟨radialMap innerRadius ∘ h,
    ⟨isEmbedding_domRestrict
      ((continuous_radialMap isRadiusChange_innerRadius).comp_continuousOn hh.continuousOn)
      fun a ha b hb e => hh.injOn ha hb
        (radialMap_injective isRadiusChange_innerRadius e), fun w hw => ?_, fun w hw => ?_⟩,
    ⟨z, hz, by rw [Function.comp_apply, hze, vertex_inner]⟩, ?_⟩
  · have hmem := (innerRadius_mem (r := ‖h w‖)).2.1 (hh.mapsTo hw).1
    rw [← norm_radialMap isRadiusChange_innerRadius] at hmem
    refine ⟨⟨hmem.1, hmem.2.trans (by norm_num)⟩, fun ⟨b, hb⟩ => ?_⟩
    rw [Function.comp_apply] at hb
    rcases norm_annulusValue_point (V := V) (W := X) b with ⟨hn, -⟩ | ⟨hn, -⟩ <;>
      rw [hb] at hn <;> linarith [hmem.1, hmem.2]
  · exact isPositiveAt_radialMap_comp isRadiusChange_innerRadius (hh.positive w hw)
      ((hh.continuousOn.mono openUnitSquare_subset_unitSquare).continuousAt
        (isOpen_openUnitSquare.mem_nhds hw))
  · exact GraphData.presents_vertex_congr he hc ((innerPart G F).presents
      (radialMap_injective isRadiusChange_innerRadius)
      (fun v a ha hd => by have := (G.mem_halfEdges v a).1 ha; rwa [hd] at this)
      (fun w hw => (hh.mapsTo hw).1) hp)

theorem star_outer (p : Fin F.numVertices) : ∃ h : ℂ → ℂ,
    IsEmbeddedSquare SurfaceOrientation.plane (annulus \ range (annulusValue V X).point) h ∧
    (stackData G F).vertex (outerVertex G F p) ∈ h '' unitSquare ∧
    (stackData G F).Presents h (.vertex [] [] .empty ((stackData G F).ends (outerVertex G F p))
      ((stackData G F).vertexColour (outerVertex G F p))) := by
  obtain ⟨h, hh, ⟨z, hz, hze⟩, hp⟩ := F.star p
  obtain ⟨he, hc⟩ := vertexColour_outer G F p
  refine ⟨radialMap outerRadius ∘ h,
    ⟨isEmbedding_domRestrict
      ((continuous_radialMap isRadiusChange_outerRadius).comp_continuousOn hh.continuousOn)
      fun a ha b hb e => hh.injOn ha hb
        (radialMap_injective isRadiusChange_outerRadius e), fun w hw => ?_, fun w hw => ?_⟩,
    ⟨z, hz, by rw [Function.comp_apply, hze, vertex_outer]⟩, ?_⟩
  · have hmem := (outerRadius_mem (r := ‖h w‖)).2.1 (hh.mapsTo hw).1
    rw [← norm_radialMap isRadiusChange_outerRadius] at hmem
    refine ⟨⟨lt_trans (by norm_num) hmem.1, hmem.2⟩, fun ⟨b, hb⟩ => ?_⟩
    rw [Function.comp_apply] at hb
    rcases norm_annulusValue_point (V := V) (W := X) b with ⟨hn, -⟩ | ⟨hn, -⟩ <;>
      rw [hb] at hn <;> linarith [hmem.1, hmem.2]
  · exact isPositiveAt_radialMap_comp isRadiusChange_outerRadius (hh.positive w hw)
      ((hh.continuousOn.mono openUnitSquare_subset_unitSquare).continuousAt
        (isOpen_openUnitSquare.mem_nhds hw))
  · exact GraphData.presents_vertex_congr he hc ((outerPart G F).presents
      (radialMap_injective isRadiusChange_outerRadius)
      (fun v a ha hd => by have := (F.mem_halfEdges v a).1 ha; rwa [hd] at this)
      (fun w hw => (hh.mapsTo hw).1) hp)

theorem star_junction (x : Fin W.size) : ∃ h : ℂ → ℂ,
    IsEmbeddedSquare SurfaceOrientation.plane (annulus \ range (annulusValue V X).point) h ∧
    (stackData G F).vertex (junction G F x) ∈ h '' unitSquare ∧
    (stackData G F).Presents h (.vertex [] [] .empty ((stackData G F).ends (junction G F x))
      ((stackData G F).vertexColour (junction G F x))) := by
  classical
  let K : Set ℂ := ⋃ y ∈ ({x}ᶜ : Set (Fin W.size)), annulusPoint (W.point y) '' Icc (1 / 4) (1 / 2)
  have hK : IsClosed K := Set.Finite.isClosed_biUnion (Set.toFinite _) fun y _ =>
    (isCompact_Icc.image (by unfold annulusPoint; fun_prop)).isClosed
  have hKu : annulusPoint (W.point x) (3 / 8) ∉ K := by
    simp only [K, mem_iUnion, not_exists]
    rintro y hy ⟨t, ht, hyt⟩
    have hn := congrArg norm hyt
    rw [norm_annulusPoint _ (by linarith [ht.2]), norm_annulusPoint _ (by norm_num)] at hn
    obtain rfl : t = 3 / 8 := by linarith
    exact hy (W.point_injective (annulusPoint_injective (by norm_num) hyt))
  have hseg : ∀ y τ, τ ∈ Icc (1 / 4 : ℝ) (1 / 2) → annulusPoint (W.point y) τ ∈ K ∨
      ∃ τ' ∈ Icc (1 / 4 : ℝ) (1 / 2), annulusPoint (W.point y) τ = annulusPoint (W.point x) τ' := by
    intro y τ hτ
    rcases eq_or_ne y x with rfl | hy
    · exact .inr ⟨τ, hτ, rfl⟩
    · exact .inl (mem_biUnion (x := y) hy ⟨τ, hτ, rfl⟩)
  refine exists_junctionSquare (stackData G F) (c := id) (U := annulus) (X := W.colour x)
    continuousOn_id (injOn_id _)
    (fun z _ => SurfaceOrientation.isPositiveAt_plane continuousAt_id
      (isPlaneOrientationPreservingAt_id z))
    (fun z hz => ⟨hz, ?_⟩) (W.point x) hK hKu (vertex_junction G F x)
    (halfEdges_junction G F x) ?_ ?_ (fun t ht hle => ?_) (fun t ht hle => ?_)
    (vertexColour_junction G F x) (fun e' t ht z hz hb he => ?_) fun v z hz hb hv => ?_
  · rintro ⟨b, hb⟩
    rcases norm_annulusValue_point (V := V) (W := X) b with ⟨hn, -⟩ | ⟨hn, -⟩ <;>
      simp only [hb, id_eq] at hn <;> linarith [hz.1, hz.2]
  · rw [colour_inner, innerLeg, G.colour_leg, annulusValue_colour]
    rfl
  · rw [colour_outer, outerLeg, F.colour_leg, annulusValue_colour]
    rfl
  · rcases inner_cases G F (innerLeg G x) with ⟨y, hy, -, -, hedge⟩ | ⟨hne, -, -⟩
    swap
    · exact absurd rfl (hne x)
    obtain rfl : x = y := by
      simpa using (annulusEnd V W).symm.injective (Sum.inr_injective
        ((G.target_leg _).symm.trans ((congrArg G.target hy).trans (G.target_leg _))))
    exact (hedge t ht).trans (if_neg hle)
  · rcases outer_cases G F (outerLeg F x) with ⟨y, hy, -, -, hedge⟩ | ⟨hne, -, -⟩
    swap
    · exact absurd rfl (hne x)
    obtain rfl : x = y := by
      simpa using (annulusEnd W X).symm.injective (Sum.inr_injective
        ((F.target_leg _).symm.trans ((congrArg F.target hy).trans (F.target_leg _))))
    exact (hedge t ht).trans (if_neg hle)
  · obtain rfl : z = (stackData G F).edge e' t := he.symm
    obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
    rcases exists_arc G F e' with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rcases inner_cases G F f with ⟨y, -, -, -, hedge⟩ | ⟨-, -, hedge⟩
      · rw [hedge t ht] at hb1 ⊢
        split_ifs at hb1 ⊢ with hle
        · rw [norm_radialMap isRadiusChange_innerRadius] at hb1
          linarith [((innerRadius_mem (r := ‖G.edge f (2 * t)‖)).1
            (G.edge_mem_closedAnnulus f ⟨by linarith [ht.1], by linarith⟩)).2]
        · exact hseg y _ ⟨by linarith [ht.2], by linarith [not_le.1 hle]⟩
      · rw [hedge t ht, norm_radialMap isRadiusChange_innerRadius] at hb1
        linarith [((innerRadius_mem (r := ‖G.edge f t‖)).1 (G.edge_mem_closedAnnulus f ht)).2]
    · rcases outer_cases G F f with ⟨y, -, -, -, hedge⟩ | ⟨-, -, hedge⟩
      · rw [hedge t ht] at hb2 ⊢
        split_ifs at hb2 ⊢ with hle
        · rw [norm_radialMap isRadiusChange_outerRadius] at hb2
          linarith [((outerRadius_mem (r := ‖F.edge f (2 * t)‖)).1
            (F.edge_mem_closedAnnulus f ⟨by linarith [ht.1], by linarith⟩)).1]
        · exact hseg y _ ⟨by linarith [not_le.1 hle], by linarith [ht.2]⟩
      · rw [hedge t ht, norm_radialMap isRadiusChange_outerRadius] at hb2
        linarith [((outerRadius_mem (r := ‖F.edge f t‖)).1 (F.edge_mem_closedAnnulus f ht)).1]
  · obtain rfl : z = (stackData G F).vertex v := hv.symm
    obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
    rcases exists_place G F v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨y, rfl⟩
    · linarith [(norm_vertex_inner G F p).2]
    · linarith [(norm_vertex_outer G F p).1]
    · rw [vertex_junction]
      rcases eq_or_ne y x with rfl | hy
      · exact .inr rfl
      · exact .inl (mem_biUnion (x := y) hy ⟨3 / 8, ⟨by norm_num, by norm_num⟩, rfl⟩)

end Stack

/-- The stack of two annulus graphs as a coloured graph. -/
@[reducible]
def stackGraph : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V X) where
  toGraphData := stackData G F
  vertex_injective := Stack.vertex_injective G F
  continuousOn_edge e := by
    have hR : ∀ {f : ℝ → ℝ} {γ : ℝ → ℂ}, IsRadiusChange f → ContinuousOn γ (Icc 0 1) →
        ∀ a b : ℝ, ContinuousOn (fun t => radialMap f (γ (a * t + b))) {t | a * t + b ∈ Icc 0 1} :=
      fun hf hγ a b => (continuous_radialMap hf).comp_continuousOn
        (hγ.comp (by fun_prop) fun t ht => ht)
    have hline : ∀ (u : Circle) (a b : ℝ), Continuous fun t => annulusPoint u (a * t + b) :=
      fun u a b => by unfold annulusPoint; fun_prop
    rcases Stack.exists_arc G F e with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rcases Stack.inner_cases G F f with ⟨x, -, htgt, -, hedge⟩ | ⟨-, -, hedge⟩
      · refine (ContinuousOn.if ?_ ?_ ?_).congr hedge
        · intro t ht
          obtain rfl : t = 1 / 2 := by
            have h := ht.2
            rw [show {t : ℝ | t ≤ 1 / 2} = Iic (1 / 2) from rfl, frontier_Iic] at h
            exact h
          rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, G.edge_one, htgt, Sum.elim_inr,
            annulusValue_point, Sum.elim_inr, radialMap_annulusPoint _ _ (by norm_num), sub_zero,
            (innerRadius_mem (r := 2)).2.2.2]
          norm_num
        · refine ((hR isRadiusChange_innerRadius (G.continuousOn_edge f) 2 0).mono ?_).congr
            fun t _ => by simp
          rintro t ⟨⟨h1, -⟩, h2⟩
          rw [show {t : ℝ | t ≤ 1 / 2} = Iic (1 / 2) from rfl, closure_Iic] at h2
          exact ⟨by linarith, by linarith [mem_Iic.1 h2]⟩
        · exact ((hline (W.point x) (-1 / 4) (5 / 8)).continuousOn).congr fun t _ => by ring_nf
      · exact ((hR isRadiusChange_innerRadius (G.continuousOn_edge f) 1 0).mono
          fun t ht => by simpa using ht).congr fun t ht => by simpa using hedge t ht
    · rcases Stack.outer_cases G F f with ⟨x, -, htgt, -, hedge⟩ | ⟨-, -, hedge⟩
      · refine (ContinuousOn.if ?_ ?_ ?_).congr hedge
        · intro t ht
          obtain rfl : t = 1 / 2 := by
            have h := ht.2
            rw [show {t : ℝ | t ≤ 1 / 2} = Iic (1 / 2) from rfl, frontier_Iic] at h
            exact h
          rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, F.edge_one, htgt, Sum.elim_inr,
            annulusValue_point, Sum.elim_inl, radialMap_annulusPoint _ _ (by norm_num),
            show (2 : ℝ) - 1 = 1 by norm_num, (outerRadius_mem (r := 1)).2.2.1]
          norm_num
        · refine ((hR isRadiusChange_outerRadius (F.continuousOn_edge f) 2 0).mono ?_).congr
            fun t _ => by simp
          rintro t ⟨⟨h1, -⟩, h2⟩
          rw [show {t : ℝ | t ≤ 1 / 2} = Iic (1 / 2) from rfl, closure_Iic] at h2
          exact ⟨by linarith, by linarith [mem_Iic.1 h2]⟩
        · exact ((hline (W.point x) (1 / 4) (1 / 8)).continuousOn).congr fun t _ => by ring_nf
      · exact ((hR isRadiusChange_outerRadius (F.continuousOn_edge f) 1 0).mono
          fun t ht => by simpa using ht).congr fun t ht => by simpa using hedge t ht
  edge_zero e := by
    rcases Stack.exists_arc G F e with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rw [Stack.source_inner, Stack.vertex_inner, ← G.edge_zero]
      simpa [Stack.innerPart] using (Stack.innerPart G F).edge_eq f 0 (by simp)
    · rw [Stack.source_outer, Stack.vertex_outer, ← F.edge_zero]
      simpa [Stack.outerPart] using (Stack.outerPart G F).edge_eq f 0 (by simp)
  edge_one e := by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rcases Stack.exists_arc G F e with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rcases Stack.inner_cases G F f with ⟨x, -, -, ht, hedge⟩ |
        ⟨-, ⟨v, hv, ht⟩ | ⟨x, hx, ht⟩, hedge⟩
      · rw [hedge 1 h1, if_neg (by norm_num), ht, Sum.elim_inl, Stack.vertex_junction]
        norm_num
      · rw [hedge 1 h1, G.edge_one, hv, ht, Sum.elim_inl, Sum.elim_inl, Stack.vertex_inner]
      · rw [hedge 1 h1, G.edge_one, hx, ht, Sum.elim_inr, Sum.elim_inr, annulusValue_point,
          annulusValue_point, Sum.elim_inl, Sum.elim_inl,
          radialMap_annulusPoint _ _ (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num,
          (innerRadius_mem (r := 1)).2.2.1]
        norm_num
    · rcases Stack.outer_cases G F f with ⟨x, -, -, ht, hedge⟩ |
        ⟨-, ⟨v, hv, ht⟩ | ⟨x, hx, ht⟩, hedge⟩
      · rw [hedge 1 h1, if_neg (by norm_num), ht, Sum.elim_inl, Stack.vertex_junction]
        norm_num
      · rw [hedge 1 h1, F.edge_one, hv, ht, Sum.elim_inl, Sum.elim_inl, Stack.vertex_outer]
      · rw [hedge 1 h1, F.edge_one, hx, ht, Sum.elim_inr, Sum.elim_inr, annulusValue_point,
          annulusValue_point, Sum.elim_inr, Sum.elim_inr,
          radialMap_annulusPoint _ _ (by norm_num), sub_zero, (outerRadius_mem (r := 2)).2.2.2]
        norm_num
  edge_injOn e t ht t' ht' h := (Stack.edge_inj G F ht ht' h).2
  edge_mem e t ht := by
    have hmem : (stackData G F).edge e t ∈ annulus := by
      rcases Stack.exists_arc G F e with ⟨f, rfl⟩ | ⟨f, rfl⟩
      · exact ⟨(Stack.norm_inner_point G F f ht).1,
          (Stack.norm_inner_point G F f ht).2.trans (by norm_num)⟩
      · exact ⟨lt_trans (by norm_num) (Stack.norm_outer_point G F f ht).1,
          (Stack.norm_outer_point G F f ht).2⟩
    refine ⟨⟨hmem, (SurfaceOrientation.isPositiveAt_plane (by fun_prop)
      (isPlaneOrientationPreservingAt_id _)).1⟩, ?_⟩
    rintro (⟨v, hv⟩ | ⟨b, hb⟩)
    · exact Stack.edge_ne_vertex G F e ht v hv.symm
    · rcases norm_annulusValue_point (V := V) (W := X) b with ⟨hn, -⟩ | ⟨hn, -⟩ <;>
        rw [hb] at hn <;> linarith [hmem.1, hmem.2]
  edge_disjoint e e' hne t ht t' ht' h := hne (Stack.edge_inj G F ht ht' h).1
  existsUnique_leg b := by
    obtain ⟨x | x, rfl⟩ := (annulusEnd V X).symm.surjective b
    · set l := G.leg ((annulusEnd V W).symm (.inl x)) with hl
      refine ⟨Stack.innerEdge G F l, ?_, fun e he => ?_⟩
      · rcases Stack.inner_cases G F l with ⟨y, -, hy, -, -⟩ | ⟨-, ⟨v, hv, -⟩ | ⟨y, hy, ht⟩, -⟩
        · exact absurd ((annulusEnd V W).symm.injective
            (Sum.inr_injective ((G.target_leg _).symm.trans hy))) (by simp)
        · exact absurd ((G.target_leg _).symm.trans hv) (by simp)
        · rw [ht]
          simpa using ((annulusEnd V W).symm.injective
            (Sum.inr_injective ((G.target_leg _).symm.trans hy))).symm
      · rcases Stack.exists_arc G F e with ⟨f, rfl⟩ | ⟨f, rfl⟩
        · rcases Stack.inner_cases G F f with ⟨y, -, -, ht, -⟩ |
            ⟨-, ⟨v, -, ht⟩ | ⟨y, hy, ht⟩, -⟩ <;>
            rw [ht] at he
          · simp at he
          · simp at he
          · obtain rfl : y = x := by simpa using he
            rw [(G.existsUnique_leg _).unique hy (G.target_leg _)]
        · rcases Stack.outer_cases G F f with ⟨y, -, -, ht, -⟩ |
            ⟨-, ⟨v, -, ht⟩ | ⟨y, hy, ht⟩, -⟩ <;>
            rw [ht] at he <;> simp at he
    · set l := F.leg ((annulusEnd W X).symm (.inr x)) with hl
      refine ⟨Stack.outerEdge G F l, ?_, fun e he => ?_⟩
      · rcases Stack.outer_cases G F l with ⟨y, -, hy, -, -⟩ | ⟨-, ⟨v, hv, -⟩ | ⟨y, hy, ht⟩, -⟩
        · exact absurd ((annulusEnd W X).symm.injective
            (Sum.inr_injective ((F.target_leg _).symm.trans hy))) (by simp)
        · exact absurd ((F.target_leg _).symm.trans hv) (by simp)
        · rw [ht]
          simpa using ((annulusEnd W X).symm.injective
            (Sum.inr_injective ((F.target_leg _).symm.trans hy))).symm
      · rcases Stack.exists_arc G F e with ⟨f, rfl⟩ | ⟨f, rfl⟩
        · rcases Stack.inner_cases G F f with ⟨y, -, -, ht, -⟩ |
            ⟨-, ⟨v, -, ht⟩ | ⟨y, hy, ht⟩, -⟩ <;>
            rw [ht] at he <;> simp at he
        · rcases Stack.outer_cases G F f with ⟨y, -, -, ht, -⟩ |
            ⟨-, ⟨v, -, ht⟩ | ⟨y, hy, ht⟩, -⟩ <;>
            rw [ht] at he
          · simp at he
          · simp at he
          · obtain rfl : y = x := by simpa using he
            rw [(F.existsUnique_leg _).unique hy (F.target_leg _)]
  leg_colour e b hb := by
    rcases Stack.exists_arc G F e with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · rcases Stack.inner_cases G F f with ⟨y, -, -, ht, -⟩ | ⟨-, ⟨v, -, ht⟩ | ⟨y, hy, ht⟩, -⟩ <;>
        rw [ht] at hb
      · simp at hb
      · simp at hb
      · rw [Stack.colour_inner, G.leg_colour f _ hy, ← Sum.inr_injective hb, annulusValue_colour,
          annulusValue_colour]
        rfl
    · rcases Stack.outer_cases G F f with ⟨y, -, -, ht, -⟩ | ⟨-, ⟨v, -, ht⟩ | ⟨y, hy, ht⟩, -⟩ <;>
        rw [ht] at hb
      · simp at hb
      · simp at hb
      · rw [Stack.colour_outer, F.leg_colour f _ hy, ← Sum.inr_injective hb, annulusValue_colour,
          annulusValue_colour]
        rfl
  nodup_halfEdges v := by
    rcases Stack.exists_place G F v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩
    · rw [Stack.halfEdges_inner]
      exact (G.nodup_halfEdges p).map fun a b h => by
        simpa [Stack.innerEdge, Prod.ext_iff] using h
    · rw [Stack.halfEdges_outer]
      exact (F.nodup_halfEdges p).map fun a b h => by
        simpa [Stack.outerEdge, Prod.ext_iff] using h
    · rw [Stack.halfEdges_junction]
      simp [Stack.innerEdge, Stack.outerEdge]
  mem_halfEdges v a := by
    obtain ⟨e, d⟩ := a
    have hj : ∀ y, (stackData G F).target (Stack.innerEdge G F (Stack.innerLeg G y)) =
          .inl (Stack.junction G F y) ∧
        (stackData G F).target (Stack.outerEdge G F (Stack.outerLeg F y)) =
          .inl (Stack.junction G F y) := fun y => by
      constructor
      · rcases Stack.inner_cases G F (Stack.innerLeg G y) with ⟨z, hz, -, ht, -⟩ | ⟨h, -, -⟩
        · obtain rfl : z = y := by
            simpa using ((annulusEnd V W).symm.injective (Sum.inr_injective
              ((G.target_leg _).symm.trans ((congrArg G.target hz).trans (G.target_leg _))))).symm
          exact ht
        · exact absurd rfl (h y)
      · rcases Stack.outer_cases G F (Stack.outerLeg F y) with ⟨z, hz, -, ht, -⟩ | ⟨h, -, -⟩
        · obtain rfl : z = y := by
            simpa using ((annulusEnd W X).symm.injective (Sum.inr_injective
              ((F.target_leg _).symm.trans ((congrArg F.target hz).trans (F.target_leg _))))).symm
          exact ht
        · exact absurd rfl (h y)
    rcases Stack.exists_place G F v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases Stack.exists_arc G F e with ⟨f, rfl⟩ | ⟨f, rfl⟩ <;> cases d <;>
      simp only [Stack.halfEdges_inner, Stack.halfEdges_outer, Stack.halfEdges_junction,
        cond_true, cond_false, Stack.source_inner, Stack.source_outer]
    · have := G.mem_halfEdges p (f, false)
      rcases Stack.inner_cases G F f with ⟨y, -, hy, ht, -⟩ | ⟨-, ⟨w, hw, ht⟩ | ⟨y, hy, ht⟩, -⟩ <;>
        simp_all [Stack.innerEdge, Stack.innerVertex, Stack.junction]
    · simpa [Stack.innerEdge, Stack.innerVertex] using G.mem_halfEdges p (f, true)
    · rcases Stack.outer_cases G F f with ⟨y, -, hy, ht, -⟩ | ⟨-, ⟨w, hw, ht⟩ | ⟨y, hy, ht⟩, -⟩ <;>
        simp [ht, Stack.innerEdge, Stack.outerEdge, Stack.innerVertex, Stack.outerVertex,
          Stack.junction]
    · simp [Stack.innerEdge, Stack.outerEdge, Stack.innerVertex, Stack.outerVertex]
    · rcases Stack.inner_cases G F f with ⟨y, -, hy, ht, -⟩ | ⟨-, ⟨w, hw, ht⟩ | ⟨y, hy, ht⟩, -⟩ <;>
        simp [ht, Stack.innerEdge, Stack.outerEdge, Stack.innerVertex, Stack.outerVertex,
          Stack.junction]
    · simp [Stack.innerEdge, Stack.outerEdge, Stack.innerVertex, Stack.outerVertex]
    · have := F.mem_halfEdges p (f, false)
      rcases Stack.outer_cases G F f with ⟨y, -, hy, ht, -⟩ | ⟨-, ⟨w, hw, ht⟩ | ⟨y, hy, ht⟩, -⟩ <;>
        simp_all [Stack.outerEdge, Stack.outerVertex, Stack.junction]
    · simpa [Stack.outerEdge, Stack.outerVertex] using F.mem_halfEdges p (f, true)
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain rfl : f = Stack.innerLeg G x := by
          simpa [Stack.innerEdge, Stack.outerEdge] using h
        exact (hj x).1
      · rcases Stack.inner_cases G F f with ⟨y, rfl, -, ht, -⟩ | ⟨-, ⟨w, -, ht⟩ | ⟨y, -, ht⟩, -⟩ <;>
          rw [ht] at h <;>
          simp [Stack.innerEdge, Stack.innerVertex, Stack.junction] at h ⊢
        simp [h]
    · simp [Stack.innerEdge, Stack.outerEdge, Stack.innerVertex, Stack.junction]
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain rfl : f = Stack.outerLeg F x := by
          simpa [Stack.innerEdge, Stack.outerEdge] using h
        exact (hj x).2
      · rcases Stack.outer_cases G F f with ⟨y, rfl, -, ht, -⟩ | ⟨-, ⟨w, -, ht⟩ | ⟨y, -, ht⟩, -⟩ <;>
          rw [ht] at h <;>
          simp [Stack.outerEdge, Stack.outerVertex, Stack.junction] at h ⊢
        simp [h]
    · simp [Stack.innerEdge, Stack.outerEdge, Stack.outerVertex, Stack.junction]
  star v := by
    rcases Stack.exists_place G F v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩
    · exact Stack.star_inner G F p
    · exact Stack.star_outer G F p
    · exact Stack.star_junction G F x

end Canon.StringNet
