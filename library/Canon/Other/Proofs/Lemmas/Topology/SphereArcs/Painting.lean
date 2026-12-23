import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.FlatDisc
import Canon.Other.Proofs.Lemmas.Topology.SphereArcs

/-!
# Spheres painted in two colours off some discs

Disjoint closed discs of the sphere are joined by disjoint arcs, and the rest of the sphere is
painted dark or light, the arcs being where the colours meet. Each arc has one side of each colour
and at each point of a rim there is at most one region of each colour.

## Main definitions

* `Canon.Sphere2.Painting`
* `Canon.Sphere2.Painting.IsRegion`, `Canon.Sphere2.Painting.IsSide`

## Main results

* `Canon.Sphere2.Painting.eq_of_mem_closure`: one region of each colour at each point.
-/

noncomputable section

open Set Metric Function
open scoped Topology

namespace Canon.Sphere2

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Disjoint discs of the sphere, disjoint arcs between them and a colouring of the rest in dark
and light, the two meeting in the arcs. -/
structure Painting (V E : Type) where
  /-- The discs. -/
  disc : V → C(closedBall (0 : E2) 1, Sphere2)
  injective_disc : ∀ v, Injective (disc v)
  disjoint_disc : Pairwise (Disjoint on fun v => range (disc v))
  /-- The arcs, parametrised by the unit interval. -/
  arc : E → ℝ → Sphere2
  /-- The disc at either end of an arc. -/
  endDisc : E → Bool → V
  continuousOn_arc : ∀ e, ContinuousOn (arc e) (Icc 0 1)
  injOn_arc : ∀ e, InjOn (arc e) (Icc 0 1)
  arc_end_mem : ∀ e b, arc e (cond b 1 0) ∈ disc (endDisc e b) '' {z | ‖(z : E2)‖ = 1}
  arc_notMem : ∀ e v, ∀ t ∈ Ioo (0 : ℝ) 1, arc e t ∉ range (disc v)
  arc_ne : ∀ e e', e ≠ e' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, arc e t ≠ arc e' s
  endDisc_ne : ∀ e, endDisc e false ≠ endDisc e true
  /-- The dark part. -/
  dark : Set Sphere2
  /-- The light part. -/
  light : Set Sphere2
  isClosed_dark : IsClosed dark
  isClosed_light : IsClosed light
  cover : ∀ x, x ∈ dark ∪ light ∨ ∃ v, x ∈ range (disc v)
  notMem_of_norm_lt : ∀ v (z : closedBall (0 : E2) 1), ‖(z : E2)‖ < 1 → disc v z ∉ dark ∪ light
  dark_inter_light : dark ∩ light = ⋃ e, arc e '' Icc 0 1
  mem_closure_dark : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, arc e t ∈ closure (dark \ light)
  mem_closure_light : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, arc e t ∈ closure (light \ dark)
  four_le : ∀ v, 4 ≤ {p : E × Bool | endDisc p.1 p.2 = v}.encard
  encard_light_pieces : ∀ s ⊆ light,
    (∀ x ∈ s, ∀ y ∈ s, y ∈ connectedComponentIn light x → x = y) → s.encard ≤ 2

namespace Painting

variable {V E : Type} (P : Painting V E)

/-- The rim of a disc. -/
def rim (v : V) : Set Sphere2 := P.disc v '' {z | ‖(z : E2)‖ = 1}

/-- The inside of a disc. -/
def inside (v : V) : Set Sphere2 := P.disc v '' {z | ‖(z : E2)‖ < 1}

/-- The discs and the arcs. -/
def net : Set Sphere2 := (⋃ v, range (P.disc v)) ∪ ⋃ e, P.arc e '' Icc 0 1

/-- A region left by the discs and arcs. -/
def IsRegion (R : Set Sphere2) : Prop := ∃ x ∈ P.netᶜ, connectedComponentIn P.netᶜ x = R

/-- A region with the middle of an arc in its closure. -/
def IsSide (e : E) (R : Set Sphere2) : Prop := P.IsRegion R ∧ P.arc e (1 / 2) ∈ closure R

theorem isEmbedding_disc (v : V) : Topology.IsEmbedding (P.disc v) :=
  have : CompactSpace (closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  ((P.disc v).continuous.isClosedEmbedding (P.injective_disc v)).isEmbedding

theorem isClosed_range_disc (v : V) : IsClosed (range (P.disc v)) :=
  have : CompactSpace (closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  (isCompact_range (P.disc v).continuous).isClosed

theorem range_disc_eq (v : V) : range (P.disc v) = P.inside v ∪ P.rim v := by
  rw [inside, rim, ← image_union, ← image_univ]
  congr 1
  exact (eq_univ_of_forall fun z => lt_or_eq_of_le (mem_closedBall_zero_iff.1 z.2)).symm

theorem disjoint_inside_rim (v w : V) : Disjoint (P.inside v) (P.rim w) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨y, hy, hyz⟩
  obtain rfl : v = w := P.disjoint_disc.eq fun h =>
    h.ne_of_mem (mem_range_self z) (mem_range_self y) hyz.symm
  exact hz.ne (P.injective_disc v hyz ▸ hy)

private theorem exists_complement (v : V) :
    ∃ g : closedBall (0 : E2) 1 → Sphere2, Topology.IsEmbedding g ∧
      g '' {p | ‖(p : E2)‖ = 1} = P.rim v ∧ (range (P.disc v))ᶜ = g '' {p | ‖(p : E2)‖ < 1} ∧
      P.inside v = (range g)ᶜ := by
  obtain ⟨g, hg, hrim, hint, huniv⟩ := exists_complementary_disc (P.isEmbedding_disc v)
  refine ⟨g, hg, hrim.symm, ?_, ?_⟩
  · ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ : x ∈ range g := (eq_univ_iff_forall.1 huniv x).resolve_left hx
      refine ⟨p, (mem_closedBall_zero_iff.1 p.2).lt_or_eq.resolve_right fun h => hx ?_, rfl⟩
      exact image_subset_range _ _ (hrim.ge ⟨p, h, rfl⟩)
    · rintro ⟨p, hp, rfl⟩ hx
      obtain ⟨q, hq, hqp⟩ := hrim.le (hint ⟨hx, mem_range_self p⟩)
      exact hp.ne (hg.injective hqp ▸ hq)
  · ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨z, hz, rfl⟩ hx
      obtain ⟨y, hy, hyz⟩ := hint ⟨mem_range_self z, hx⟩
      exact hz.ne (P.injective_disc v hyz ▸ hy)
    · obtain ⟨z, rfl⟩ := (eq_univ_iff_forall.1 huniv x).resolve_right hx
      refine ⟨z, (mem_closedBall_zero_iff.1 z.2).lt_or_eq.resolve_right fun h => hx ?_, rfl⟩
      exact image_subset_range _ _ (hrim.le ⟨z, h, rfl⟩)

theorem isOpen_inside (v : V) : IsOpen (P.inside v) := by
  obtain ⟨g, hg, -, -, hi⟩ := P.exists_complement v
  have : CompactSpace (closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact hi ▸ (isCompact_range hg.continuous).isClosed.isOpen_compl

private theorem isPreconnected_open :
    IsPreconnected {p : closedBall (0 : E2) 1 | ‖(p : E2)‖ < 1} := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  convert (convex_ball (0 : E2) 1).isPreconnected using 1
  ext v
  simp +contextual [le_of_lt]

private theorem mem_closure_open (p : closedBall (0 : E2) 1) :
    p ∈ closure {q : closedBall (0 : E2) 1 | ‖(q : E2)‖ < 1} := by
  refine ?_
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage, show
    Subtype.val '' {q : closedBall (0 : E2) 1 | ‖(q : E2)‖ < 1} =
    ball (0 : E2) 1 by ext v; simp +contextual [le_of_lt], closure_ball _ one_ne_zero]
  exact p.2

theorem isPreconnected_inside (v : V) : IsPreconnected (P.inside v) :=
  isPreconnected_open.image _ (P.disc v).continuous.continuousOn

theorem rim_subset_closure_inside (v : V) : P.rim v ⊆ closure (P.inside v) := by
  rintro _ ⟨z, -, rfl⟩
  exact image_closure_subset_closure_image (P.disc v).continuous
    (mem_image_of_mem _ (mem_closure_open z))

theorem rim_subset_closure_compl (v : V) : P.rim v ⊆ closure (range (P.disc v))ᶜ := by
  obtain ⟨g, hg, hr, hc, -⟩ := P.exists_complement v
  rw [← hr, hc]
  rintro _ ⟨z, -, rfl⟩
  exact image_closure_subset_closure_image hg.continuous (mem_image_of_mem _ (mem_closure_open z))

theorem isPreconnected_compl_range_disc (v : V) : IsPreconnected (range (P.disc v))ᶜ := by
  obtain ⟨g, hg, -, hc, -⟩ := P.exists_complement v
  exact hc ▸ isPreconnected_open.image _ hg.continuous.continuousOn

theorem mem_net_of_mem_light_inter_dark {x : Sphere2} (hd : x ∈ P.dark) (hl : x ∈ P.light) :
    x ∈ P.net :=
  Or.inr (P.dark_inter_light.le ⟨hd, hl⟩)

theorem diff_subset_compl_net : P.dark \ P.light ∪ P.light \ P.dark ⊆
    (⋃ e, P.arc e '' Icc 0 1)ᶜ := fun x hx hA => by
  obtain ⟨hd, hl⟩ := P.dark_inter_light.ge hA
  exact hx.elim (fun h => h.2 hl) fun h => h.2 hd

theorem mem_rim_of_mem_range {v : V} {x : Sphere2} (hx : x ∈ range (P.disc v))
    (hcol : x ∈ P.dark ∪ P.light) : x ∈ P.rim v := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨z, (mem_closedBall_zero_iff.1 z.2).lt_or_eq.resolve_left
    fun h => P.notMem_of_norm_lt v z h hcol, rfl⟩

variable [Finite V] [Finite E]

omit [Finite V] [Finite E] in
theorem isPreconnected_compl_iUnion_disc (T : Finset V) :
    IsPreconnected (⋃ v ∈ T, range (P.disc v))ᶜ := by
  classical
  induction T using Finset.induction with
  | empty => simpa using isPreconnected_univ
  | insert v T hv ih =>
    rw [Finset.set_biUnion_insert]
    refine isPreconnected_of_forall_pair fun a ha b hb => ⟨_, connectedComponentIn_subset _ b,
      mem_connectedComponentIn_compl_union (P.isClosed_range_disc v)
        (T.finite_toSet.isClosed_biUnion fun w _ => P.isClosed_range_disc w) ?_ ?_ ?_,
      mem_connectedComponentIn hb, isPreconnected_connectedComponentIn⟩
    · convert isPreconnected_empty
      rw [← disjoint_iff_inter_eq_empty]
      exact disjoint_iUnion₂_right.2 fun w hw => P.disjoint_disc fun h => hv (h ▸ hw)
    · exact (P.isPreconnected_compl_range_disc v).subset_connectedComponentIn
        (fun h => hb (Or.inl h)) subset_rfl fun h => ha (Or.inl h)
    · exact ih.subset_connectedComponentIn (fun h => hb (Or.inr h)) subset_rfl
        fun h => ha (Or.inr h)

omit [Finite E] in
theorem isPreconnected_compl_discs : IsPreconnected (⋃ v, range (P.disc v))ᶜ := by
  have := Fintype.ofFinite V
  simpa using P.isPreconnected_compl_iUnion_disc Finset.univ

theorem isClosed_net : IsClosed P.net :=
  (isClosed_iUnion_of_finite P.isClosed_range_disc).union (isClosed_iUnion_of_finite fun e =>
    (isCompact_Icc.image_of_continuousOn (P.continuousOn_arc e)).isClosed)
variable {P} in
theorem IsRegion.isOpen {R : Set Sphere2} (hR : P.IsRegion R) : IsOpen R := by
  obtain ⟨x, -, rfl⟩ := hR
  exact P.isClosed_net.isOpen_compl.connectedComponentIn

variable {P} in
omit [Finite V] [Finite E] in
theorem IsRegion.subset {R : Set Sphere2} (hR : P.IsRegion R) : R ⊆ P.netᶜ := by
  obtain ⟨x, -, rfl⟩ := hR
  exact connectedComponentIn_subset _ _

variable {P} in
omit [Finite V] [Finite E] in
theorem IsRegion.nonempty {R : Set Sphere2} (hR : P.IsRegion R) : R.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact ⟨x, mem_connectedComponentIn hx⟩

variable {P} in
omit [Finite V] [Finite E] in
theorem IsRegion.eq_of_mem {R R' : Set Sphere2} (hR : P.IsRegion R) (hR' : P.IsRegion R')
    {x : Sphere2} (hx : x ∈ R) (hx' : x ∈ R') : R = R' := by
  obtain ⟨a, -, rfl⟩ := hR
  obtain ⟨b, -, rfl⟩ := hR'
  rw [connectedComponentIn_eq hx, connectedComponentIn_eq hx']

omit [Finite V] [Finite E] in
theorem isRegion_component {x : Sphere2} (hx : x ∈ P.netᶜ) :
    P.IsRegion (connectedComponentIn P.netᶜ x) :=
  ⟨x, hx, rfl⟩

variable {P} in
omit [Finite V] [Finite E] in
/-- A region is all dark or all light. -/
theorem IsRegion.subset_or {R : Set Sphere2} (hR : P.IsRegion R) :
    R ⊆ P.dark \ P.light ∨ R ⊆ P.light \ P.dark := by
  obtain ⟨x, hx, rfl⟩ := hR
  have hcol : ∀ y ∈ connectedComponentIn P.netᶜ x,
      y ∈ P.dark \ P.light ∨ y ∈ P.light \ P.dark := fun y hy => by
    have hy' := connectedComponentIn_subset _ _ hy
    rcases P.cover y with (h | h) | ⟨v, hv⟩
    · exact Or.inl ⟨h, fun hl => hy' (P.mem_net_of_mem_light_inter_dark h hl)⟩
    · exact Or.inr ⟨h, fun hd => hy' (P.mem_net_of_mem_light_inter_dark hd h)⟩
    · exact absurd (Or.inl (mem_iUnion.2 ⟨v, hv⟩)) hy'
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      P.dark P.light P.isClosed_dark P.isClosed_light
      (fun y hy => (hcol y hy).imp (·.1) (·.1)) (eq_empty_of_forall_notMem fun y hy =>
        (hcol y hy.1).elim (fun h => h.2 hy.2.2) fun h => h.2 hy.2.1) with h | h
  · exact Or.inl fun y hy => (hcol y hy).resolve_right fun h' => h'.2 (h hy)
  · exact Or.inr fun y hy => (hcol y hy).resolve_left fun h' => h'.2 (h hy)

variable {P} in
omit [Finite V] [Finite E] in
theorem IsRegion.not_dark_and_light {R : Set Sphere2} (hR : P.IsRegion R)
    (hd : R ⊆ P.dark \ P.light) (hl : R ⊆ P.light \ P.dark) : False :=
  let ⟨_, hx⟩ := hR.nonempty; (hd hx).2 (hl hx).1

variable {P} in
omit [Finite V] [Finite E] in
/-- A connected set off the discs and arcs that meets a region lies in it. -/
theorem IsRegion.subset_of_isPreconnected {R S : Set Sphere2} (hR : P.IsRegion R)
    (hS : IsPreconnected S) (hSn : S ⊆ P.netᶜ) {x : Sphere2} (hxS : x ∈ S) (hxR : x ∈ R) :
    S ⊆ R := by
  obtain ⟨a, -, rfl⟩ := hR
  rw [connectedComponentIn_eq hxR]
  exact hS.subset_connectedComponentIn hxS hSn

/-- The middle third of an arc. -/
private theorem middle_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num

/-- What is left of the discs and arcs without an arc. -/
private def netOff (e : E) : Set Sphere2 :=
  (⋃ v, range (P.disc v)) ∪ ⋃ e' ∈ {e' | e' ≠ e}, P.arc e' '' Icc 0 1
omit [Finite V] [Finite E] in
private theorem netOff_union (e : E) : P.netOff e ∪ P.arc e '' Icc 0 1 = P.net := by
  rw [netOff, net, union_assoc]
  congr 1
  refine subset_antisymm (union_subset (iUnion₂_subset fun e' _ =>
    subset_iUnion (fun e => P.arc e '' Icc 0 1) e') (subset_iUnion (fun e => P.arc e '' Icc 0 1) e))
    (iUnion_subset fun e' => ?_)
  by_cases h : e' = e
  · exact h ▸ subset_union_right
  · exact (subset_biUnion_of_mem (u := fun e => P.arc e '' Icc 0 1)
      (show e' ∈ {e' | e' ≠ e} from h)).trans subset_union_left

private theorem isChord_netOff (e : E) : IsChord (P.netOff e) (P.arc e) where
  isClosed := (isClosed_iUnion_of_finite P.isClosed_range_disc).union
    ((Set.toFinite _).isClosed_biUnion fun e _ =>
      (isCompact_Icc.image_of_continuousOn (P.continuousOn_arc e)).isClosed)
  continuousOn := P.continuousOn_arc e
  injOn := P.injOn_arc e
  left_mem := Or.inl (mem_iUnion.2 ⟨_, image_subset_range _ _ (P.arc_end_mem e false)⟩)
  right_mem := Or.inl (mem_iUnion.2 ⟨_, image_subset_range _ _ (P.arc_end_mem e true)⟩)
  notMem t ht hm := by
    rcases hm with hm | hm
    · obtain ⟨v, hv⟩ := mem_iUnion.1 hm
      exact P.arc_notMem e v t ht hv
    · obtain ⟨e', he', s, hs, h⟩ := mem_iUnion₂.1 hm
      exact P.arc_ne e' e he' s hs t (Ioo_subset_Icc_self ht) h

/-- Regions are the components left by the chord of an arc. -/
private theorem exists_sides (e : E) : ∃ A B, P.IsRegion A ∧ P.IsRegion B ∧
    (∀ t ∈ Icc (0 : ℝ) 1, P.arc e t ∈ closure A ∧ P.arc e t ∈ closure B) ∧
    ∀ R, P.IsRegion R → ∀ t ∈ Ioo (0 : ℝ) 1, P.arc e t ∈ closure R → R = A ∨ R = B := by
  have h := P.isChord_netOff e
  obtain ⟨a, ha, b, hb, hab⟩ := exists_chord_sides h
  have hoff : ∀ {y}, y ∈ chordRegion (P.netOff e) (P.arc e) \ P.arc e '' Icc 0 1 → y ∈ P.netᶜ :=
    fun hy h' => by
      rw [← P.netOff_union e] at h'
      exact h'.elim (fun hX => connectedComponentIn_subset _ _ hy.1 hX) hy.2
  have hcl : ∀ {y}, y ∈ chordRegion (P.netOff e) (P.arc e) \ P.arc e '' Icc 0 1 →
      ∀ t ∈ Icc (0 : ℝ) 1, P.arc e t ∈ closure (connectedComponentIn P.netᶜ y) := fun {y} hy => by
    have hi : P.arc e '' Ioo 0 1 ⊆ closure (connectedComponentIn P.netᶜ y) := by
      rintro _ ⟨t, ht, rfl⟩
      have := h.apply_mem_closure hy ht
      rwa [P.netOff_union e] at this
    intro t ht
    exact closure_minimal hi isClosed_closure
      (((P.continuousOn_arc e t ht).mono Ioo_subset_Icc_self).mem_closure_image
        (by rwa [closure_Ioo zero_ne_one]))
  refine ⟨_, _, P.isRegion_component (hoff ha), P.isRegion_component (hoff hb),
    fun t ht => ⟨hcl ha t ht, hcl hb t ht⟩, fun R hR t ht htR => ?_⟩
  obtain ⟨y, hyC, hyR⟩ := mem_closure_iff.1 htR _ h.isClosed.isOpen_compl.connectedComponentIn
    (h.apply_mem_chordRegion ht)
  have hy : y ∈ chordRegion (P.netOff e) (P.arc e) \ P.arc e '' Icc 0 1 :=
    ⟨hyC, fun h' => hR.subset hyR (Or.inr (mem_iUnion.2 ⟨e, h'⟩))⟩
  rw [hab, P.netOff_union e] at hy
  exact hy.imp (hR.eq_of_mem (P.isRegion_component (hoff ha)) hyR)
    (hR.eq_of_mem (P.isRegion_component (hoff hb)) hyR)

/-- Every region at an inner point of an arc is a side of it. -/
theorem isSide_of_mem_closure {e : E} {R : Set Sphere2} (hR : P.IsRegion R) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (htR : P.arc e t ∈ closure R) : P.IsSide e R := by
  obtain ⟨A, B, -, -, hcl, huniq⟩ := P.exists_sides e
  refine ⟨hR, ?_⟩
  rcases huniq R hR t ht htR with rfl | rfl
  exacts [(hcl _ (Ioo_subset_Icc_self middle_mem)).1, (hcl _ (Ioo_subset_Icc_self middle_mem)).2]

variable {P} in
/-- A side of an arc has all of it in its closure. -/
theorem IsSide.arc_mem_closure {e : E} {R : Set Sphere2} (h : P.IsSide e R) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : P.arc e t ∈ closure R := by
  obtain ⟨A, B, -, -, hcl, huniq⟩ := P.exists_sides e
  rcases huniq R h.1 _ middle_mem h.2 with rfl | rfl
  exacts [(hcl t ht).1, (hcl t ht).2]

/-- An arc has one side of each colour. -/
theorem exists_coloured_sides (e : E) : ∃ A B, P.IsSide e A ∧ P.IsSide e B ∧
    A ⊆ P.dark \ P.light ∧ B ⊆ P.light \ P.dark ∧ ∀ R, P.IsSide e R → R = A ∨ R = B := by
  have h := P.isChord_netOff e
  have key : ∀ S : Set Sphere2, P.arc e (1 / 2) ∈ closure S →
      (S ⊆ P.dark \ P.light ∨ S ⊆ P.light \ P.dark) →
      ∃ R, P.IsSide e R ∧ (R ∩ S).Nonempty := by
    intro S hS hcol
    set O := chordRegion (P.netOff e) (P.arc e)
    obtain ⟨y, hyO, hyS⟩ := mem_closure_iff.1 hS O h.isClosed.isOpen_compl.connectedComponentIn
      (h.apply_mem_chordRegion middle_mem)
    have hy : y ∈ O \ P.arc e '' Icc 0 1 := ⟨hyO, fun h' => P.diff_subset_compl_net
      (hcol.elim (fun h => Or.inl (h hyS)) fun h => Or.inr (h hyS)) (mem_iUnion.2 ⟨e, h'⟩)⟩
    have hy' : y ∈ P.netᶜ := fun h' => by
      rw [← P.netOff_union e] at h'
      exact h'.elim (fun hX => connectedComponentIn_subset _ _ hyO hX) hy.2
    refine ⟨_, ⟨P.isRegion_component hy', ?_⟩, y, mem_connectedComponentIn hy', hyS⟩
    have := h.apply_mem_closure hy middle_mem
    rwa [P.netOff_union e] at this
  obtain ⟨A, hA, x, hxA, hxd⟩ := key _ (P.mem_closure_dark e _ middle_mem) (Or.inl subset_rfl)
  obtain ⟨B, hB, y, hyB, hyl⟩ := key _ (P.mem_closure_light e _ middle_mem) (Or.inr subset_rfl)
  have hAd : A ⊆ P.dark \ P.light := hA.1.subset_or.resolve_right fun h' => hxd.2 (h' hxA).1
  have hBl : B ⊆ P.light \ P.dark := hB.1.subset_or.resolve_left fun h' => hyl.2 (h' hyB).1
  refine ⟨A, B, hA, hB, hAd, hBl, fun R hR => ?_⟩
  obtain ⟨A', B', -, -, -, huniq⟩ := P.exists_sides e
  have h1 := huniq A hA.1 _ middle_mem hA.2
  have h2 := huniq B hB.1 _ middle_mem hB.2
  have hne : A ≠ B := fun e' => hA.1.not_dark_and_light hAd (e' ▸ hBl)
  rcases huniq R hR.1 _ middle_mem hR.2 with rfl | rfl <;>
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all

omit [Finite V] [Finite E] in
private theorem exists_eq_disc {v : V} {y : Sphere2} (hy : y ∈ P.rim v) :
    ∃ θ : ℝ, y = P.disc v (circleToDisc (Circle.exp θ)) := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨u, rfl⟩ : z ∈ range circleToDisc := range_circleToDisc.ge hz
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  exact ⟨θ, rfl⟩

omit [Finite V] [Finite E] in
/-- A point of an arc is an inner one or lies on a rim. -/
theorem mem_Ioo_or_mem_rim (e : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ Ioo (0 : ℝ) 1 ∨ ∃ v, P.arc e t ∈ P.rim v := by
  rcases ht.1.lt_or_eq with h0 | rfl
  · rcases ht.2.lt_or_eq with h1 | rfl
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨_, P.arc_end_mem e true⟩
  · exact Or.inr ⟨_, P.arc_end_mem e false⟩

omit [Finite V] [Finite E] in
/-- A point of a rim on an arc is one of its ends. -/
theorem exists_eq_end {v : V} {e : E} {y : Sphere2} (hy : y ∈ P.rim v)
    (hye : y ∈ P.arc e '' Icc 0 1) : ∃ b : Bool, y = P.arc e (cond b 1 0) := by
  obtain ⟨t, ht, rfl⟩ := hye
  rcases ht.1.lt_or_eq with h0 | rfl
  · rcases ht.2.lt_or_eq with h1 | rfl
    · exact absurd (image_subset_range _ _ hy) (P.arc_notMem e v t ⟨h0, h1⟩)
    · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- Near a point of a rim, the sphere off the rim, the other discs and the arcs away from the point
is the inside of the disc and one piece outside. -/
private theorem exists_outside {v : V} {y : Sphere2} (hy : y ∈ P.rim v) :
    ∃ Z U O : Set Sphere2, IsClosed Z ∧ Z ⊆ P.net ∧ P.rim v ⊆ Z ∧
      (∀ w, w ≠ v → range (P.disc w) ⊆ Z) ∧
      (∀ e, y ∉ P.arc e '' Icc 0 1 → P.arc e '' Icc 0 1 ⊆ Z) ∧
      (∀ e, y ∈ P.arc e '' Icc 0 1 → ∀ t ∈ Ioo (0 : ℝ) 1, P.arc e t ∉ Z) ∧
      (∃ u ∈ Zᶜ, connectedComponentIn Zᶜ u = U) ∧ Disjoint U (P.inside v) ∧ y ∈ closure U ∧
      IsOpen O ∧ y ∈ O ∧ ∀ z ∈ O, z ∉ Z → z ∉ P.inside v → z ∈ U := by
  obtain ⟨θ, rfl⟩ := P.exists_eq_disc hy
  set r : ℝ → Sphere2 := fun x => P.disc v (circleToDisc (Circle.exp x)) with hr
  have hrc : Continuous r :=
    (P.disc v).continuous.comp (continuous_circleToDisc.comp Circle.exp.continuous)
  have hrim : ∀ x, r x ∈ P.rim v := fun x =>
    mem_image_of_mem _ (range_circleToDisc.le (mem_range_self _))
  have hrimr : ∀ z ∈ P.rim v, ∃ x ∈ Icc (θ - Real.pi) (θ + Real.pi), z = r x := fun z hz => by
    obtain ⟨x, rfl⟩ := P.exists_eq_disc hz
    refine ⟨toIcoMod Real.two_pi_pos (θ - Real.pi) x, ?_, ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos (θ - Real.pi) x
      exact ⟨this.1, by linarith [this.2]⟩
    · show _ = r _
      rw [hr, ← self_sub_toIcoDiv_zsmul Real.two_pi_pos (θ - Real.pi) x]
      simp only
      congr 2
      rw [zsmul_eq_mul, Circle.exp_eq_exp]
      exact ⟨toIcoDiv Real.two_pi_pos (θ - Real.pi) x, by ring⟩
  -- an interval round the point free of other ends of arcs
  obtain ⟨δ, hδ, hδπ, hfree⟩ : ∃ δ, 0 < δ ∧ δ < Real.pi ∧ ∀ e b, P.arc e (cond b 1 0) ≠ r θ →
      ∀ x ∈ Icc (θ - δ) (θ + δ), r x ≠ P.arc e (cond b 1 0) := by
    have h : ∀ᶠ x in 𝓝 θ, ∀ p : E × Bool, P.arc p.1 (cond p.2 1 0) ≠ r θ →
        r x ≠ P.arc p.1 (cond p.2 1 0) :=
      Filter.eventually_all.2 fun p => by
        by_cases hp : P.arc p.1 (cond p.2 1 0) = r θ
        · exact Filter.Eventually.of_forall fun x h' => absurd hp h'
        · filter_upwards [hrc.continuousAt.preimage_mem_nhds
            (isOpen_ne.mem_nhds (Ne.symm hp))] with x hx _
          exact hx
    obtain ⟨ε, hε, hε'⟩ := (nhds_basis_Icc_pos θ).mem_iff.1 h
    exact ⟨min ε (Real.pi / 2), lt_min hε (by positivity),
      (min_le_right _ _).trans_lt (by linarith [Real.pi_pos]), fun e b he x hx =>
      hε' ⟨by linarith [hx.1, min_le_left ε (Real.pi / 2)],
        by linarith [hx.2, min_le_left ε (Real.pi / 2)]⟩ (e, b) he⟩
  set c : ℝ → Sphere2 := fun t => r (θ + δ * (2 * t - 1)) with hc
  have hcmid : c (1 / 2) = r θ := by simp [hc]
  have hinj : InjOn r (Ioo (θ - Real.pi) (θ + Real.pi)) := fun a ha b hb h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (injective_circleToDisc (P.injective_disc v h))
    have : |(k : ℝ)| < 1 := by
      have : |a - b| < 2 * Real.pi := abs_sub_lt_iff.2
        ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
      rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at this
      exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 this
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    simpa using hk
  -- everything without the inner points of that interval and the arcs at the point
  set X : Set Sphere2 := (⋃ w ∈ {w | w ≠ v}, range (P.disc w)) ∪
    (⋃ e ∈ {e | r θ ∉ P.arc e '' Icc 0 1}, P.arc e '' Icc 0 1) ∪
      r '' (Icc (θ - Real.pi) (θ - δ) ∪ Icc (θ + δ) (θ + Real.pi)) with hX
  have hpar : ∀ t ∈ Icc (0 : ℝ) 1, θ + δ * (2 * t - 1) ∈ Icc (θ - δ) (θ + δ) := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hsub : Icc (θ - δ) (θ + δ) ⊆ Ioo (θ - Real.pi) (θ + Real.pi) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hch : IsChord X c := by
    refine ⟨?_, (hrc.comp (by fun_prop)).continuousOn, fun a ha b hb h => ?_, ?_, ?_, ?_⟩
    · exact (((Set.toFinite _).isClosed_biUnion fun w _ => P.isClosed_range_disc w).union
        ((Set.toFinite _).isClosed_biUnion fun e _ =>
          (isCompact_Icc.image_of_continuousOn (P.continuousOn_arc e)).isClosed)).union
            ((isCompact_Icc.union isCompact_Icc).image hrc).isClosed
    · have := hinj (hsub (hpar a ha)) (hsub (hpar b hb)) h
      simp only [add_right_inj, mul_eq_mul_left_iff, hδ.ne', or_false] at this
      linarith
    · exact Or.inr ⟨θ - δ, Or.inl ⟨by linarith, le_rfl⟩, by simp [hc, sub_eq_add_neg]⟩
    · exact Or.inr ⟨θ + δ, Or.inr ⟨le_rfl, by linarith⟩, by norm_num [hc]⟩
    · intro t ht
      have hx := hpar t (Ioo_subset_Icc_self ht)
      rintro ((hm | hm) | hm)
      · obtain ⟨w, hw, hm⟩ := mem_iUnion₂.1 hm
        exact (P.disjoint_disc hw).ne_of_mem hm (image_subset_range _ _ (hrim _)) rfl
      · obtain ⟨e, he, hm⟩ := mem_iUnion₂.1 hm
        obtain ⟨b, hb⟩ := P.exists_eq_end (hrim _) hm
        exact hfree e b (fun h => he (h ▸ mem_image_of_mem _ (by cases b <;> simp))) _ hx hb
      · obtain ⟨x, hx', hxe⟩ := hm
        have hxI : x ∈ Icc (θ - Real.pi) (θ + Real.pi) := by
          rcases hx' with h | h
          exacts [⟨h.1, by linarith [h.2]⟩, ⟨by linarith [h.1], h.2⟩]
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (injective_circleToDisc (P.injective_disc v hxe))
        have h1 : |(k : ℝ)| < 1 := by
          have : |x - (θ + δ * (2 * t - 1))| < 2 * Real.pi := abs_sub_lt_iff.2
            ⟨by linarith [hxI.2, hx.1], by linarith [hxI.1, hx.2]⟩
          rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at this
          exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 this
        obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
        simp only [Int.cast_zero, zero_mul, add_zero] at hk
        rcases hx' with h | h
        · nlinarith [h.2, ht.1]
        · nlinarith [h.1, ht.2]
  set L := c '' Icc 0 1
  have hLrim : L ⊆ P.rim v := image_subset_iff.2 fun t _ => hrim _
  have hrimX : P.rim v ⊆ X ∪ L := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hrimr z hz
    by_cases h1 : x ≤ θ - δ
    · exact Or.inl (Or.inr ⟨x, Or.inl ⟨hx.1, h1⟩, rfl⟩)
    by_cases h2 : θ + δ ≤ x
    · exact Or.inl (Or.inr ⟨x, Or.inr ⟨h2, hx.2⟩, rfl⟩)
    refine Or.inr ⟨(x - θ + δ) / (2 * δ), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (by linarith)]; linarith
    · show r _ = r x
      congr 1; field_simp; ring
  have hXoff : Disjoint X (P.inside v) := disjoint_left.2 fun z hz hzi => by
    rcases hz with (hm | hm) | ⟨x, -, rfl⟩
    · obtain ⟨w, hw, hm⟩ := mem_iUnion₂.1 hm
      exact (P.disjoint_disc hw).ne_of_mem hm (image_subset_range _ _ hzi) rfl
    · obtain ⟨e, -, hm⟩ := mem_iUnion₂.1 hm
      obtain ⟨z', hz', rfl⟩ := hzi
      exact P.notMem_of_norm_lt v z' hz'
        (Or.inl (P.dark_inter_light.ge (mem_iUnion.2 ⟨e, hm⟩)).1)
    · exact (P.disjoint_inside_rim v v).ne_of_mem hzi (hrim x) rfl
  have hnet : X ∪ L ⊆ P.net := union_subset (union_subset (union_subset
    ((iUnion₂_subset fun w _ => subset_iUnion (fun w => range (P.disc w)) w).trans
      subset_union_left)
    ((iUnion₂_subset fun e _ => subset_iUnion (fun e => P.arc e '' Icc 0 1) e).trans
      subset_union_right))
    (image_subset_iff.2 fun x _ => Or.inl (mem_iUnion.2 ⟨v, image_subset_range _ _ (hrim x)⟩)))
    fun z hz => Or.inl (mem_iUnion.2 ⟨v, image_subset_range _ _ (hLrim hz)⟩)
  -- the two sides of the interval: the inside of the disc and the outside
  set R₀ := chordRegion X c
  have hR₀ : IsOpen R₀ := hch.isClosed.isOpen_compl.connectedComponentIn
  have hθR₀ : r θ ∈ R₀ := hcmid ▸ hch.apply_mem_chordRegion middle_mem
  have hinL : Disjoint (P.inside v) L :=
    (P.disjoint_inside_rim v v).mono_right hLrim
  have hiR₀ : P.inside v ⊆ R₀ \ L := by
    obtain ⟨z, hzR, hzi⟩ := mem_closure_iff.1 (P.rim_subset_closure_inside v hy) R₀ hR₀ hθR₀
    intro w hw
    refine ⟨?_, disjoint_left.1 hinL hw⟩
    show w ∈ connectedComponentIn Xᶜ (c (1 / 2))
    rw [connectedComponentIn_eq hzR]
    exact (P.isPreconnected_inside v).subset_connectedComponentIn hzi
      (fun u hu hX => hXoff.ne_of_mem hX hu rfl) hw
  have hcomp : ∀ {z}, z ∈ P.inside v → connectedComponentIn (X ∪ L)ᶜ z = P.inside v := by
    intro z hz
    have hsub : P.inside v ⊆ (X ∪ L)ᶜ := fun u hu h =>
      h.elim (fun hX => hXoff.ne_of_mem hX hu rfl) (disjoint_left.1 hinL hu)
    refine subset_antisymm ?_ ((P.isPreconnected_inside v).subset_connectedComponentIn hz hsub)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (P.isOpen_inside v)
      ⟨z, mem_connectedComponentIn (hsub hz), hz⟩ fun u ⟨hu, huC⟩ => ?_
    have : u ∈ range (P.disc v) :=
      closure_minimal (image_subset_range _ _) (P.isClosed_range_disc v) hu
    rw [P.range_disc_eq] at this
    exact this.resolve_right fun h => connectedComponentIn_subset _ _ huC (hrimX h)
  obtain ⟨a, ha, b, hb, hab⟩ := exists_chord_sides hch
  obtain ⟨u, hu, hout⟩ : ∃ u ∈ R₀ \ L, ∀ z ∈ R₀ \ L, z ∉ P.inside v →
      z ∈ connectedComponentIn (X ∪ L)ᶜ u := by
    obtain ⟨z₀, hz₀⟩ : (P.inside v).Nonempty := ⟨_, mem_image_of_mem _
      (show (⟨0, by simp⟩ : closedBall (0 : E2) 1) ∈
        {z : closedBall (0 : E2) 1 | ‖(z : E2)‖ < 1} by simp)⟩
    have h₀ := hiR₀ hz₀
    rw [hab] at h₀
    rcases h₀ with h₀ | h₀
    · refine ⟨b, hb, fun z hz hzi => ?_⟩
      rw [hab] at hz
      exact hz.resolve_left fun h => hzi ((connectedComponentIn_eq h₀ ▸ hcomp hz₀) ▸ h)
    · refine ⟨a, ha, fun z hz hzi => ?_⟩
      rw [hab] at hz
      exact hz.resolve_right fun h => hzi ((connectedComponentIn_eq h₀ ▸ hcomp hz₀) ▸ h)
  set U := connectedComponentIn (X ∪ L)ᶜ u
  have hcase : (∀ z ∈ R₀ \ L, z ∈ P.inside v) ∨ Disjoint U (P.inside v) := by
    by_cases h : Disjoint U (P.inside v)
    · exact Or.inr h
    · obtain ⟨z, hzU, hzi⟩ := not_disjoint_iff.1 h
      refine Or.inl fun w hw => by_contra fun hwi => hwi ?_
      rw [← hcomp hzi, ← connectedComponentIn_eq hzU]
      exact hout w hw hwi
  have hUdisj : Disjoint U (P.inside v) := by
    refine hcase.resolve_left fun hall => ?_
    obtain ⟨z, hzR, hz⟩ := mem_closure_iff.1 (P.rim_subset_closure_compl v hy) R₀ hR₀ hθR₀
    by_cases hzL : z ∈ L
    · exact hz (image_subset_range _ _ (hLrim hzL))
    · exact hz (image_subset_range _ _ (hall z ⟨hzR, hzL⟩))
  have hLoff : ∀ e t, t ∈ Ioo (0 : ℝ) 1 → P.arc e t ∉ L := fun e t ht h =>
    P.arc_notMem e v t ht (image_subset_range _ _ (hLrim h))
  refine ⟨X ∪ L, U, R₀, hch.isClosed_union, hnet, hrimX, fun w hw => ?_, fun e he => ?_,
    fun e he t ht hm => ?_, ⟨u, ?_, rfl⟩, hUdisj, ?_, hR₀, hθR₀, fun z hz hzZ => ?_⟩
  · exact (subset_biUnion_of_mem (u := fun w => range (P.disc w))
      (show w ∈ {w | w ≠ v} from hw)).trans
        (subset_union_left.trans (subset_union_left.trans subset_union_left))
  · exact (subset_biUnion_of_mem (u := fun e => P.arc e '' Icc 0 1)
      (show e ∈ {e | r θ ∉ P.arc e '' Icc 0 1} from he)).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left))
  · rcases hm with ((hm | hm) | ⟨x, -, hx⟩) | hm
    · obtain ⟨w, -, hm⟩ := mem_iUnion₂.1 hm
      exact P.arc_notMem e w t ht hm
    · obtain ⟨e', he', s, hs, hse⟩ := mem_iUnion₂.1 hm
      exact P.arc_ne e' e (fun h => he' (h ▸ he)) s hs t (Ioo_subset_Icc_self ht) hse
    · exact P.arc_notMem e v t ht (hx ▸ image_subset_range _ _ (hrim x))
    · exact hLoff e t ht hm
  · exact fun h => h.elim (fun h' => connectedComponentIn_subset _ _ hu.1 h') hu.2
  · have := hch.apply_mem_closure hu middle_mem
    rwa [hcmid] at this
  · exact hout z ⟨hz, fun h => hzZ (Or.inr h)⟩

omit [Finite V] [Finite E] in
/-- A region at a point of a rim meets the piece outside it. -/
private theorem exists_mem_of_rim {v : V} {y : Sphere2} {Z U O : Set Sphere2} (hZn : Z ⊆ P.net)
    (hO : IsOpen O) (hyO : y ∈ O) (hOU : ∀ z ∈ O, z ∉ Z → z ∉ P.inside v → z ∈ U)
    {R : Set Sphere2} (hR : P.IsRegion R) (hyR : y ∈ closure R) : ∃ z ∈ R, z ∈ U := by
  obtain ⟨z, hzO, hzR⟩ := mem_closure_iff.1 hyR O hO hyO
  exact ⟨z, hzR, hOU z hzO (fun h => hR.subset hzR (hZn h)) fun h =>
    hR.subset hzR (Or.inl (mem_iUnion.2 ⟨v, image_subset_range _ _ h⟩))⟩

/-- Where an arc meets a rim there are only its sides. -/
theorem isSide_of_rim_mem_closure {v : V} {y : Sphere2} (hy : y ∈ P.rim v) {e : E}
    (he : y ∈ P.arc e '' Icc 0 1) {R : Set Sphere2} (hR : P.IsRegion R) (hyR : y ∈ closure R) :
    P.IsSide e R := by
  obtain ⟨Z, U, O, hZ, hZn, hrimZ, hdiscZ, harcZ, hint, ⟨u, hu, rfl⟩, hUin, -, hO, hyO, hOU⟩ :=
    P.exists_outside hy
  obtain ⟨z, hzR, hzU⟩ := P.exists_mem_of_rim hZn hO hyO hOU hR hyR
  obtain ⟨b₀, hb₀⟩ := P.exists_eq_end hy he
  have hend : ∀ b, P.arc e (cond b 1 0) ∈ Z := fun b => by
    by_cases h : P.endDisc e b = v
    · exact hrimZ (h ▸ P.arc_end_mem e b)
    · exact hdiscZ _ h (image_subset_range _ _ (P.arc_end_mem e b))
  have hZe : IsChord Z (P.arc e) :=
    ⟨hZ, P.continuousOn_arc e, P.injOn_arc e, hend false, hend true, hint e he⟩
  -- the inner points of the arc lie outside
  have hreg : chordRegion Z (P.arc e) = connectedComponentIn Zᶜ u := by
    have hcl : y ∈ closure (P.arc e '' Ioo 0 1) := by
      rw [hb₀]
      exact ((P.continuousOn_arc e _ (by cases b₀ <;> simp)).mono
        Ioo_subset_Icc_self).mem_closure_image (by cases b₀ <;> simp [closure_Ioo zero_ne_one])
    obtain ⟨_, htO, t, ht, rfl⟩ := mem_closure_iff.1 hcl O hO hyO
    have htU := hOU _ htO (hint e he t ht)
      fun h => P.arc_notMem e v t ht (image_subset_range _ _ h)
    rw [chordRegion, connectedComponentIn_eq (hZe.apply_mem_chordRegion ht),
      connectedComponentIn_eq htU]
  have hz : z ∈ chordRegion Z (P.arc e) \ P.arc e '' Icc 0 1 :=
    ⟨hreg ▸ hzU, fun h => hR.subset hzR (Or.inr (mem_iUnion.2 ⟨e, h⟩))⟩
  refine ⟨hR, closure_mono ?_ (hZe.apply_mem_closure hz middle_mem)⟩
  have hzoff : z ∈ (Z ∪ P.arc e '' Icc 0 1)ᶜ := fun h => h.elim (fun h' => hR.subset hzR (hZn h'))
    fun h' => hR.subset hzR (Or.inr (mem_iUnion.2 ⟨e, h'⟩))
  refine hR.subset_of_isPreconnected isPreconnected_connectedComponentIn (fun w hw hn => ?_)
    (mem_connectedComponentIn hzoff) hzR
  have hwU : w ∈ connectedComponentIn Zᶜ u := by
    rw [← hreg, chordRegion, connectedComponentIn_eq hz.1]
    exact connectedComponentIn_mono z (compl_subset_compl.2 subset_union_left) hw
  have hwZ : w ∉ Z := connectedComponentIn_subset _ _ hwU
  rcases hn with hn | hn
  · obtain ⟨w', hn⟩ := mem_iUnion.1 hn
    by_cases hw' : w' = v
    · subst hw'
      rw [P.range_disc_eq] at hn
      exact hn.elim (fun h => hUin.ne_of_mem hwU h rfl) fun h => hwZ (hrimZ h)
    · exact hwZ (hdiscZ w' hw' hn)
  · obtain ⟨e', hn⟩ := mem_iUnion.1 hn
    by_cases he' : y ∈ P.arc e' '' Icc 0 1
    · by_cases hee : e' = e
      · exact connectedComponentIn_subset _ _ hw (Or.inr (hee ▸ hn))
      · obtain ⟨s, hs, hse⟩ := he'
        obtain ⟨t, ht, hte⟩ := he
        exact P.arc_ne e' e hee s hs t ht (hse.trans hte.symm)
    · exact hwZ (harcZ e' he' hn)

/-- At a point of a rim off the arcs there is exactly one region. -/
theorem existsUnique_region {v : V} {y : Sphere2} (hy : y ∈ P.rim v)
    (hno : ∀ e, y ∉ P.arc e '' Icc 0 1) : ∃! R, P.IsRegion R ∧ y ∈ closure R := by
  obtain ⟨Z, U, O, -, hZn, hrimZ, hdiscZ, harcZ, -, ⟨u, hu, rfl⟩, hUin, hyU, hO, hyO, hOU⟩ :=
    P.exists_outside hy
  have hUn : connectedComponentIn Zᶜ u ⊆ P.netᶜ := fun z hz hn => by
    have hzZ : z ∉ Z := connectedComponentIn_subset _ _ hz
    rcases hn with hn | hn
    · obtain ⟨w, hn⟩ := mem_iUnion.1 hn
      by_cases hw : w = v
      · subst hw
        rw [P.range_disc_eq] at hn
        exact hn.elim (fun h => hUin.ne_of_mem hz h rfl) fun h => hzZ (hrimZ h)
      · exact hzZ (hdiscZ w hw hn)
    · obtain ⟨e', hn⟩ := mem_iUnion.1 hn
      exact hzZ (harcZ e' (hno e') hn)
  have huR := hUn (mem_connectedComponentIn hu)
  have hUR : connectedComponentIn Zᶜ u ⊆ connectedComponentIn P.netᶜ u :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hu)
      hUn
  refine ⟨_, ⟨P.isRegion_component huR, closure_mono hUR hyU⟩, fun R ⟨hR, hyR⟩ => ?_⟩
  obtain ⟨z, hzR, hzU⟩ := P.exists_mem_of_rim hZn hO hyO hOU hR hyR
  exact hR.eq_of_mem (P.isRegion_component huR) hzR (hUR hzU)

/-- At each point of the discs and arcs there is at most one region of each colour. -/
theorem eq_of_mem_closure {R R' : Set Sphere2} (hR : P.IsRegion R) (hR' : P.IsRegion R')
    {y : Sphere2} (hy : y ∈ P.net) (hyR : y ∈ closure R) (hyR' : y ∈ closure R')
    (hcol : (R ⊆ P.dark \ P.light ∧ R' ⊆ P.dark \ P.light) ∨
      (R ⊆ P.light \ P.dark ∧ R' ⊆ P.light \ P.dark)) : R = R' := by
  have hside : ∀ e, P.IsSide e R → P.IsSide e R' → R = R' := fun e h h' => by
    obtain ⟨A, B, hA, hB, hAd, hBl, huniq⟩ := P.exists_coloured_sides e
    rcases huniq R h with rfl | rfl <;> rcases huniq R' h' with rfl | rfl
    · rfl
    · exact hcol.elim (fun c => (hB.1.not_dark_and_light c.2 hBl).elim)
        fun c => (hA.1.not_dark_and_light hAd c.1).elim
    · exact hcol.elim (fun c => (hB.1.not_dark_and_light c.1 hBl).elim)
        fun c => (hA.1.not_dark_and_light hAd c.2).elim
    · rfl
  by_cases hrim : ∃ v, y ∈ P.rim v
  · obtain ⟨v, hv⟩ := hrim
    by_cases he : ∃ e, y ∈ P.arc e '' Icc 0 1
    · obtain ⟨e, he⟩ := he
      exact hside e (P.isSide_of_rim_mem_closure hv he hR hyR)
        (P.isSide_of_rim_mem_closure hv he hR' hyR')
    · exact (P.existsUnique_region hv fun e h => he ⟨e, h⟩).unique ⟨hR, hyR⟩ ⟨hR', hyR'⟩
  · rcases hy with hy | hy
    · obtain ⟨v, hv⟩ := mem_iUnion.1 hy
      rw [P.range_disc_eq] at hv
      rcases hv with hv | hv
      · obtain ⟨z, hzi, hzR⟩ := mem_closure_iff.1 hyR _ (P.isOpen_inside v) hv
        exact absurd (Or.inl (mem_iUnion.2 ⟨v, image_subset_range _ _ hzi⟩)) (hR.subset hzR)
      · exact absurd ⟨v, hv⟩ hrim
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hy
      have ht' := (P.mem_Ioo_or_mem_rim e ht).resolve_right hrim
      exact hside e (P.isSide_of_mem_closure hR ht' hyR)
        (P.isSide_of_mem_closure hR' ht' hyR')

/-- Every light point is in the closure of a light region. -/
theorem exists_mem_closure_of_mem_light {y : Sphere2} (hy : y ∈ P.light) :
    ∃ R, P.IsRegion R ∧ R ⊆ P.light \ P.dark ∧ y ∈ closure R := by
  by_cases he : ∃ e, y ∈ P.arc e '' Icc 0 1
  · obtain ⟨e, t, ht, rfl⟩ := he
    obtain ⟨-, B, -, hB, -, hBl, -⟩ := P.exists_coloured_sides e
    exact ⟨B, hB.1, hBl, hB.arc_mem_closure ht⟩
  have hyd : y ∉ P.dark := fun h => he (mem_iUnion.1 (P.dark_inter_light.le ⟨h, hy⟩))
  obtain ⟨R, hR, hyR⟩ : ∃ R, P.IsRegion R ∧ y ∈ closure R := by
    by_cases hn : y ∈ P.net
    · rcases hn with hn | hn
      · obtain ⟨v, hv⟩ := mem_iUnion.1 hn
        obtain ⟨R, hR, hyR⟩ := (P.existsUnique_region (P.mem_rim_of_mem_range hv (Or.inr hy))
          fun e h => he ⟨e, h⟩).exists
        exact ⟨R, hR, hyR⟩
      · exact absurd (mem_iUnion.1 hn) he
    · exact ⟨_, P.isRegion_component hn, subset_closure (mem_connectedComponentIn hn)⟩
  refine ⟨R, hR, hR.subset_or.resolve_left fun hd => ?_, hyR⟩
  exact hyd (closure_minimal (fun z hz => (hd hz).1) P.isClosed_dark hyR)

end Painting

end Canon.Sphere2
