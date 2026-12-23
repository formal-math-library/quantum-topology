import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs
import Canon.Other.Proofs.Lemmas.Topology.SphereArcs.PaintingCount
import Mathlib.Topology.UnitInterval

/-!
# The dark squares of a painted sphere

Give each disc of a painted sphere the shape of a square with two dark sides and two light ones.
Then the corners are the ends of the arcs, the closure of each dark region is a square with two
arcs and two dark sides of discs on its frontier, and the dark sides are paired off by these
squares.

## Main definitions

* `Canon.Sphere2.Painting.IsFramed`: squares on the discs with the colours on their sides.

## Main results

* `Canon.Sphere2.exists_disc_of_frontier`: a connected open set bounded by a circle is a disc.
* `Canon.Sphere2.Painting.exists_squares`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon.Sphere2

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A connected open set of the sphere whose frontier is a circle is the inside of a disc with
that rim, parametrised as the circle is. -/
theorem exists_disc_of_frontier {U : Set Sphere2} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hne : U.Nonempty) {γ : sphere (0 : E2) 1 → Sphere2} (hγ : IsEmbedding γ)
    (hfr : frontier U = range γ) :
    ∃ g : planeDisc → Sphere2, IsEmbedding g ∧ range g = closure U ∧
      (∀ u, g (inclusion sphere_subset_closedBall u) = γ u) ∧
      ∀ p, g p ∈ U ↔ ‖p.1‖ < 1 := by
  let ι := Complex.orthonormalBasisOneI.repr
  let c : Circle → sphere (0 : E2) 1 := fun z => ⟨ι z, by
    rw [mem_sphere_zero_iff_norm, ι.norm_map]; exact Circle.norm_coe z⟩
  have hc : Surjective c := fun u => ⟨⟨ι.symm u, by
    exact mem_sphere_zero_iff_norm.2 ((ι.symm.norm_map _).trans
      (mem_sphere_zero_iff_norm.1 u.2))⟩, Subtype.ext (ι.apply_symm_apply u)⟩
  have hci : Injective c := fun a b h => Circle.ext (ι.injective (congrArg Subtype.val h))
  have hcc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  obtain ⟨f, g, hf, hg, hfr', hgr', hint, hunion⟩ := exists_discs_of_homeomorph_sphere
    (Homeomorph.Set.univ Sphere2) (hγ.continuous.comp hcc) (hγ.injective.comp hci)
    (subset_univ _)
  have hγc : range (γ ∘ c) = range γ := hc.range_comp γ
  rw [hγc] at hfr' hgr' hint
  have key : ∀ {f g : planeDisc → Sphere2}, IsEmbedding f → IsEmbedding g →
      f '' {p | ‖p.1‖ = 1} = range γ → g '' {p | ‖p.1‖ = 1} = range γ →
      range f ∩ range g ⊆ range γ → range f ∪ range g = univ →
      (U ∩ f '' {p | ‖p.1‖ < 1}).Nonempty → U = f '' {p | ‖p.1‖ < 1} := by
    intro f g hf hg hfr' hgr' hint hunion hmeet
    have hcl : IsClosed (range g) :=
      have : CompactSpace planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      (isCompact_range hg.continuous).isClosed
    have hfi : f '' {p | ‖p.1‖ < 1} = (range g)ᶜ := by
      ext x
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨p, hp, rfl⟩ hx
        obtain ⟨q, hq, hqp⟩ := hfr'.ge (hint ⟨mem_range_self p, hx⟩)
        exact hp.ne (hf.injective hqp ▸ hq)
      · obtain ⟨p, rfl⟩ := (eq_univ_iff_forall.1 hunion x).resolve_right hx
        refine ⟨p, (mem_closedBall_zero_iff.1 p.2).lt_or_eq.resolve_right fun h => hx ?_, rfl⟩
        exact image_subset_range _ _ (hgr'.ge (hfr'.le ⟨p, h, rfl⟩))
    have hUoff : ∀ x ∈ U, x ∉ range γ := fun x hx h =>
      (hU.frontier_eq ▸ hfr.ge h : x ∈ closure U \ U).2 hx
    obtain ⟨x, hxU, hxf⟩ := hmeet
    refine subset_antisymm ?_ ?_
    · refine hUc.subset_of_closure_inter_subset (hfi ▸ hcl.isOpen_compl) ⟨x, hxU, hxf⟩
        fun y ⟨hy, hyU⟩ => ?_
      have hyf : y ∈ range f := closure_minimal (image_subset_range _ _)
        (have : CompactSpace planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
         (isCompact_range hf.continuous).isClosed) hy
      obtain ⟨p, rfl⟩ := hyf
      exact ⟨p, (mem_closedBall_zero_iff.1 p.2).lt_or_eq.resolve_right
        fun h => hUoff _ hyU (hfr'.le ⟨p, h, rfl⟩), rfl⟩
    · have hpc : IsPreconnected (f '' {p | ‖p.1‖ < 1}) := by
        refine IsPreconnected.image ?_ f hf.continuous.continuousOn
        refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        convert (convex_ball (0 : E2) 1).isPreconnected using 1
        ext v
        simp +contextual [le_of_lt]
      refine hpc.subset_of_closure_inter_subset hU ⟨x, hxf, hxU⟩ fun y ⟨hy, hyf⟩ => ?_
      by_contra hyU
      have hyγ : y ∈ range γ := hfr.le (hU.frontier_eq ▸ ⟨hy, hyU⟩)
      exact (hfi.le hyf) (image_subset_range _ _ (hgr'.ge hyγ))
  -- the disc on the side of the set
  obtain ⟨f, g, hf, hg, hfr', hgr', hint, hunion, hUf⟩ : ∃ f g : planeDisc → Sphere2,
      IsEmbedding f ∧ IsEmbedding g ∧ f '' {p | ‖p.1‖ = 1} = range γ ∧
      g '' {p | ‖p.1‖ = 1} = range γ ∧ range f ∩ range g ⊆ range γ ∧
      range f ∪ range g = univ ∧ (U ∩ f '' {p | ‖p.1‖ < 1}).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have hxγ : x ∉ range γ := fun h => (hU.frontier_eq ▸ hfr.ge h : x ∈ closure U \ U).2 hx
    rcases eq_univ_iff_forall.1 hunion x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine ⟨f, g, hf, hg, hfr', hgr', hint, hunion, _, hx, p, ?_, rfl⟩
      exact (mem_closedBall_zero_iff.1 p.2).lt_or_eq.resolve_right
        fun h => hxγ (hfr'.le ⟨p, h, rfl⟩)
    · refine ⟨g, f, hg, hf, hgr', hfr', inter_comm _ _ ▸ hint, union_comm _ _ ▸ hunion, _, hx, p,
        ?_, rfl⟩
      exact (mem_closedBall_zero_iff.1 p.2).lt_or_eq.resolve_right
        fun h => hxγ (hgr'.le ⟨p, h, rfl⟩)
  have hUeq := key hf hg hfr' hgr' hint hunion hUf
  have hcl : closure U = range f := by
    rw [closure_eq_self_union_frontier, hfr, ← hfr', hUeq, ← image_union, ← image_univ]
    congr 1
    exact eq_univ_of_forall fun p => lt_or_eq_of_le (mem_closedBall_zero_iff.1 p.2)
  obtain ⟨g', hg', hgr, hgγ⟩ := exists_disc_with_rim hf hγ hfr'.symm
  refine ⟨g', hg', hgr.trans hcl.symm, hgγ, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · refine (mem_closedBall_zero_iff.1 p.2).lt_or_eq.resolve_right fun h => ?_
    have := hgγ ⟨p.1, mem_sphere_zero_iff_norm.2 h⟩
    exact (hU.frontier_eq ▸ hfr.ge ⟨_, this.symm⟩ : g' p ∈ closure U \ U).2 hp
  · have hcU : g' p ∈ closure U := hcl ▸ hgr ▸ mem_range_self p
    by_contra hn
    obtain ⟨u, hu⟩ : g' p ∈ range γ := hfr.le (by rw [hU.frontier_eq]; exact ⟨hcU, hn⟩)
    rw [← hgγ u] at hu
    rw [← hg'.injective hu] at hp
    exact hp.ne (mem_sphere_zero_iff_norm.1 u.2)

namespace Painting

variable {V E : Type} (P : Painting V E)

/-- Squares on the discs with their upright sides dark and their level sides light. -/
structure IsFramed (κ : V → (I × I ≃ₜ closedBall (0 : E2) 1)) : Prop where
  norm_eq_one_iff : ∀ v z, ‖(κ v z : E2)‖ = 1 ↔ (z.1 = 0 ∨ z.1 = 1) ∨ (z.2 = 0 ∨ z.2 = 1)
  mem_dark : ∀ v z, z.1 = 0 ∨ z.1 = 1 → P.disc v (κ v z) ∈ P.dark
  mem_light : ∀ v z, z.2 = 0 ∨ z.2 = 1 → P.disc v (κ v z) ∈ P.light

variable {P} {κ : V → (I × I ≃ₜ closedBall (0 : E2) 1)}

/-- An end of the unit interval. -/
private def pole (b : Bool) : I := cond b 1 0

private theorem pole_mem (b : Bool) : pole b = 0 ∨ pole b = 1 := by cases b <;> simp [pole]

private theorem exists_pole {x : I} (h : x = 0 ∨ x = 1) : ∃ b, pole b = x := by
  rcases h with rfl | rfl
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

private theorem pole_injective : Injective pole := fun a b h => by
  cases a <;> cases b <;> simp_all [pole]

/-- A disc of the sphere read on its square. -/
private abbrev pt (P : Painting V E) (κ : V → (I × I ≃ₜ closedBall (0 : E2) 1)) (v : V)
    (z : I × I) : Sphere2 :=
  P.disc v (κ v z)

private theorem pt_eq_pt {v w : V} {z z' : I × I} (h : pt P κ v z = pt P κ w z') :
    v = w ∧ z = z' := by
  obtain rfl : v = w := P.disjoint_disc.eq fun hd =>
    hd.ne_of_mem (mem_range_self _) (mem_range_self _) h
  exact ⟨rfl, (κ v).injective (P.injective_disc v h)⟩

private theorem IsFramed.mem_rim (hκ : P.IsFramed κ) {v : V} {z : I × I}
    (hz : (z.1 = 0 ∨ z.1 = 1) ∨ (z.2 = 0 ∨ z.2 = 1)) : pt P κ v z ∈ P.rim v :=
  mem_image_of_mem _ ((hκ.norm_eq_one_iff v z).2 hz)

private theorem exists_pt_of_mem_rim (hκ : P.IsFramed κ) {v : V} {y : Sphere2}
    (hy : y ∈ P.rim v) :
    ∃ z, ((z.1 = 0 ∨ z.1 = 1) ∨ (z.2 = 0 ∨ z.2 = 1)) ∧ pt P κ v z = y := by
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := (κ v).surjective p
  exact ⟨z, (hκ.norm_eq_one_iff v z).1 hp, rfl⟩

variable [Finite V] [Finite E]

omit [Finite V] [Finite E] in
private theorem exists_end (hκ : P.IsFramed κ) (v : V) (a s : Bool) :
    ∃ p : E × Bool, P.endDisc p.1 p.2 = v ∧
      P.arc p.1 (cond p.2 1 0) = pt P κ v (pole a, pole s) := by
  obtain ⟨e, he⟩ := mem_iUnion.1 (P.dark_inter_light.le
    ⟨hκ.mem_dark v (pole a, pole s) (pole_mem a), hκ.mem_light v _ (pole_mem s)⟩)
  obtain ⟨b, hb⟩ := P.exists_eq_end (hκ.mem_rim (Or.inl (pole_mem a))) he
  refine ⟨(e, b), P.disjoint_disc.eq fun hd => ?_, hb.symm⟩
  exact hd.ne_of_mem (image_subset_range _ _ (P.arc_end_mem e b)) (mem_range_self _) hb.symm

/-- The end of an arc at a corner of a square. -/
private def endAt (hκ : P.IsFramed κ) (v : V) (a s : Bool) : E × Bool :=
  (exists_end hκ v a s).choose

omit [Finite V] [Finite E] in
private theorem endAt_spec (hκ : P.IsFramed κ) (v : V) (a s : Bool) :
    P.endDisc (endAt hκ v a s).1 (endAt hκ v a s).2 = v ∧
      P.arc (endAt hκ v a s).1 (cond (endAt hκ v a s).2 1 0) = pt P κ v (pole a, pole s) :=
  (exists_end hκ v a s).choose_spec

omit [Finite V] [Finite E] in
private theorem endAt_injective (hκ : P.IsFramed κ) {v w : V} {a s a' s' : Bool}
    (h : endAt hκ v a s = endAt hκ w a' s') : v = w ∧ a = a' ∧ s = s' := by
  have h1 := (endAt_spec hκ v a s).2
  rw [h, (endAt_spec hκ w a' s').2] at h1
  obtain ⟨hv, hz⟩ := pt_eq_pt h1
  exact ⟨hv.symm, (pole_injective (congrArg Prod.fst hz)).symm,
    (pole_injective (congrArg Prod.snd hz)).symm⟩

/-- Every end of an arc is a corner. -/
private theorem exists_endAt (hκ : P.IsFramed κ) (e : E) (b : Bool) :
    ∃ a s, endAt hκ (P.endDisc e b) a s = (e, b) := by
  set v := P.endDisc e b
  have : Nonempty V := ⟨v⟩
  have h4 := P.exists_exact_count.1 v
  let f : Bool × Bool → {p : E × Bool | P.endDisc p.1 p.2 = v} := fun q =>
    ⟨endAt hκ v q.1 q.2, (endAt_spec hκ v q.1 q.2).1⟩
  have hf : Injective f := fun q q' h => by
    have h' : endAt hκ v q.1 q.2 = endAt hκ v q'.1 q'.2 := congrArg Subtype.val h
    obtain ⟨-, h1, h2⟩ := endAt_injective hκ h'
    exact Prod.ext h1 h2
  obtain ⟨q, hq⟩ := (hf.bijective_of_nat_card_le (by
    simp [Nat.card_coe_set_eq, h4])).2 ⟨(e, b), rfl⟩
  exact ⟨q.1, q.2, congrArg Subtype.val hq⟩

private theorem exists_corner (hκ : P.IsFramed κ) {v : V} {z : I × I} {e : E}
    (hz : (z.1 = 0 ∨ z.1 = 1) ∨ (z.2 = 0 ∨ z.2 = 1))
    (he : pt P κ v z ∈ P.arc e '' Icc 0 1) :
    (z.1 = 0 ∨ z.1 = 1) ∧ (z.2 = 0 ∨ z.2 = 1) := by
  obtain ⟨b, hb⟩ := P.exists_eq_end (hκ.mem_rim hz) he
  obtain ⟨a, s, has⟩ := exists_endAt hκ e b
  have h := (endAt_spec hκ (P.endDisc e b) a s).2
  rw [has, ← hb] at h
  obtain ⟨-, rfl⟩ := pt_eq_pt h
  exact ⟨pole_mem a, pole_mem s⟩

/-- On the squares of the discs the dark points are on the upright sides. -/
theorem IsFramed.mem_dark_iff (hκ : P.IsFramed κ) (v : V) (z : I × I) :
    P.disc v (κ v z) ∈ P.dark ↔ z.1 = 0 ∨ z.1 = 1 := by
  refine ⟨fun h => ?_, hκ.mem_dark v z⟩
  have hz := (hκ.norm_eq_one_iff v z).1 ((mem_closedBall_zero_iff.1 (κ v z).2).lt_or_eq.resolve_left
    fun hlt => P.notMem_of_norm_lt v _ hlt (Or.inl h))
  rcases hz with hz | hz
  · exact hz
  obtain ⟨e, he⟩ := mem_iUnion.1 (P.dark_inter_light.le ⟨h, hκ.mem_light v z hz⟩)
  exact (exists_corner hκ (Or.inr hz) he).1

/-- On the squares of the discs the light points are on the level sides. -/
theorem IsFramed.mem_light_iff (hκ : P.IsFramed κ) (v : V) (z : I × I) :
    P.disc v (κ v z) ∈ P.light ↔ z.2 = 0 ∨ z.2 = 1 := by
  refine ⟨fun h => ?_, hκ.mem_light v z⟩
  have hz := (hκ.norm_eq_one_iff v z).1 ((mem_closedBall_zero_iff.1 (κ v z).2).lt_or_eq.resolve_left
    fun hlt => P.notMem_of_norm_lt v _ hlt (Or.inr h))
  rcases hz with hz | hz
  · obtain ⟨e, he⟩ := mem_iUnion.1 (P.dark_inter_light.le ⟨hκ.mem_dark v z hz, h⟩)
    exact (exists_corner hκ (Or.inl hz) he).2
  · exact hz

/-- The dark regions. -/
private def darkRegions (P : Painting V E) : Set (Set Sphere2) :=
  {R | P.IsRegion R ∧ R ⊆ P.dark \ P.light}

omit [Finite V] [Finite E] in
private theorem closure_dark {R : Set Sphere2} (hR : R ∈ darkRegions P) : closure R ⊆ P.dark :=
  closure_minimal (fun _ hx => (hR.2 hx).1) P.isClosed_dark

private theorem exists_side (hne : Nonempty V) {R : Set Sphere2} (hR : R ∈ darkRegions P) :
    ∃ e, P.IsSide e R := by
  have := P.nonempty_arcs
  exact Set.one_le_encard_iff_nonempty.1
    (le_trans (by norm_num) (P.two_le_sides hR.1 hR.2))

private theorem side_unique {R R' : Set Sphere2} (hR : R ∈ darkRegions P)
    (hR' : R' ∈ darkRegions P) {e : E} (h : P.IsSide e R) (h' : P.IsSide e R') : R = R' :=
  P.eq_of_mem_closure hR.1 hR'.1 (Or.inr (mem_iUnion.2 ⟨e, _, ⟨by norm_num, by norm_num⟩, rfl⟩))
    h.2 h'.2 (Or.inl ⟨hR.2, hR'.2⟩)

private theorem finite_darkRegions [Nonempty V] : (darkRegions P).Finite := by
  choose A B hA hB hAd hBl huniq using fun e => P.exists_coloured_sides e
  refine (finite_range A).subset fun R hR => ?_
  obtain ⟨e, he⟩ := exists_side ‹_› hR
  exact ⟨e, side_unique ⟨(hA e).1, hAd e⟩ hR (hA e) he⟩

/-- All of an upright side lies at one dark region. -/
private theorem exists_region (hκ : P.IsFramed κ) (v : V) (a : Bool) :
    ∃ R ∈ darkRegions P, ∀ s, pt P κ v (pole a, s) ∈ closure R := by
  have : Nonempty V := ⟨v⟩
  set c : ℝ → Sphere2 := fun t => pt P κ v (pole a, projIcc 0 1 zero_le_one t) with hc
  have hcc : Continuous c := by
    exact (P.disc v).continuous.comp ((κ v).continuous.comp
      (continuous_const.prodMk continuous_projIcc))
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ R ∈ darkRegions P, c t ∈ closure R := fun t ht => by
    have hl : c t ∉ P.light := fun h => by
      rw [hκ.mem_light_iff, projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at h
      rcases h with h | h <;> [exact ht.1.ne' (congrArg Subtype.val h);
        exact ht.2.ne (congrArg Subtype.val h)]
    obtain ⟨R, ⟨hR, hy⟩, -⟩ := P.existsUnique_region (hκ.mem_rim (v := v)
      (z := (pole a, projIcc 0 1 zero_le_one t)) (Or.inl (pole_mem a))) fun e he =>
        hl (P.dark_inter_light.ge (mem_iUnion.2 ⟨e, he⟩)).2
    exact ⟨R, ⟨hR, hR.subset_or.resolve_right fun h =>
      hl (closure_minimal (fun _ hx => (h hx).1) P.isClosed_light hy)⟩, hy⟩
  obtain ⟨R, hR, hm⟩ := hmem (1 / 2) (by norm_num)
  have hsub : c '' Ioo 0 1 ⊆ closure R := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Ioo.image c hcc.continuousOn) (closure R)
      (⋃ T ∈ darkRegions P \ {R}, closure T) isClosed_closure
      (finite_darkRegions.sdiff.isClosed_biUnion fun T _ => isClosed_closure) ?_ ?_).resolve_right
        fun h => ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨T, hT, hTt⟩ := hmem t ht
      by_cases h : T = R
      exacts [Or.inl (h ▸ hTt),
        Or.inr (mem_biUnion (show T ∈ darkRegions P \ {R} from ⟨hT, h⟩) hTt)]
    · refine eq_empty_of_forall_notMem fun y ⟨⟨t, ht, hy⟩, hyR, hyT⟩ => ?_
      obtain ⟨T, ⟨hT, hTR⟩, hyT⟩ := mem_iUnion₂.1 hyT
      exact hTR (P.eq_of_mem_closure hT.1 hR.1 (Or.inl (mem_iUnion.2 ⟨v, hy ▸ mem_range_self _⟩))
        hyT hyR (Or.inl ⟨hT.2, hR.2⟩))
    · obtain ⟨T, ⟨hT, hTR⟩, hTm⟩ := mem_iUnion₂.1 (h ⟨1 / 2, by norm_num, rfl⟩)
      exact hTR (P.eq_of_mem_closure hT.1 hR.1 (Or.inl (mem_iUnion.2 ⟨v, mem_range_self _⟩))
        hTm hm (Or.inl ⟨hT.2, hR.2⟩))
  refine ⟨R, hR, fun s => ?_⟩
  have := closure_minimal hsub isClosed_closure (image_closure_subset_closure_image hcc
    (show c (s : ℝ) ∈ c '' closure (Ioo 0 1) by
      rw [closure_Ioo zero_ne_one]; exact ⟨s, s.2, rfl⟩))
  simpa [hc] using this

/-- The dark region at an upright side. -/
private def darkAt (hκ : P.IsFramed κ) (v : V) (a : Bool) : Set Sphere2 :=
  (exists_region hκ v a).choose

private theorem darkAt_mem (hκ : P.IsFramed κ) (v : V) (a : Bool) :
    darkAt hκ v a ∈ darkRegions P :=
  (exists_region hκ v a).choose_spec.1

private theorem mem_closure_darkAt (hκ : P.IsFramed κ) (v : V) (a : Bool) (s : I) :
    pt P κ v (pole a, s) ∈ closure (darkAt hκ v a) :=
  (exists_region hκ v a).choose_spec.2 s

private theorem isSide_darkAt (hκ : P.IsFramed κ) (v : V) (a s : Bool) :
    P.IsSide (endAt hκ v a s).1 (darkAt hκ v a) := by
  obtain ⟨-, h⟩ := endAt_spec hκ v a s
  exact P.isSide_of_rim_mem_closure (hκ.mem_rim (Or.inl (pole_mem a)))
    ⟨_, by cases (endAt hκ v a s).2 <;> simp, h⟩ (darkAt_mem hκ v a).1
    (mem_closure_darkAt hκ v a (pole s))

omit [Finite V] [Finite E] in
private theorem endAt_fst_ne (hκ : P.IsFramed κ) (v : V) (a : Bool) :
    (endAt hκ v a false).1 ≠ (endAt hκ v a true).1 := fun he => by
  have hne : (endAt hκ v a false).2 ≠ (endAt hκ v a true).2 := fun hb =>
    Bool.false_ne_true (endAt_injective hκ (Prod.ext he hb)).2.2
  have h0 := (endAt_spec hκ v a false).1
  have h1 := (endAt_spec hκ v a true).1
  rw [← he] at h1
  have := P.endDisc_ne (endAt hκ v a false).1
  revert h0 h1 hne
  cases (endAt hκ v a false).2 <;> cases (endAt hκ v a true).2 <;> intro hne h0 h1
  exacts [hne rfl, this (h0.trans h1.symm), this (h1.trans h0.symm), hne rfl]

private theorem isSide_darkAt_iff (hκ : P.IsFramed κ) (v : V) (a : Bool) (e : E) :
    P.IsSide e (darkAt hκ v a) ↔ ∃ s, (endAt hκ v a s).1 = e := by
  refine ⟨fun he => ?_, fun ⟨s, hs⟩ => hs ▸ isSide_darkAt hκ v a s⟩
  have : Nonempty V := ⟨v⟩
  have h2 := P.exists_exact_count.2.1 _ (darkAt_mem hκ v a).1 (darkAt_mem hκ v a).2
  have heq : ({(endAt hκ v a false).1, (endAt hκ v a true).1} : Set E) =
      {e | P.IsSide e (darkAt hκ v a)} := by
    refine Set.eq_of_subset_of_ncard_le ?_ (by
      rw [h2, Set.ncard_pair (endAt_fst_ne hκ v a)]) (Set.toFinite _)
    rintro _ (rfl | rfl) <;> exact isSide_darkAt hκ v a _
  rcases heq.ge he with h | h
  exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩]

private theorem exists_eq_darkAt (hκ : P.IsFramed κ) (hne : Nonempty V) {R : Set Sphere2}
    (hR : R ∈ darkRegions P) : ∃ v a, darkAt hκ v a = R := by
  obtain ⟨e, he⟩ := exists_side hne hR
  obtain ⟨a, s, has⟩ := exists_endAt hκ e false
  refine ⟨P.endDisc e false, a, side_unique (darkAt_mem hκ _ a) hR ?_ he⟩
  exact (isSide_darkAt_iff hκ _ a e).2 ⟨s, congrArg Prod.fst has⟩

/-- The side across a dark region: the two arcs at a side lead to one side of another disc. -/
private theorem exists_partner (hκ : P.IsFramed κ) (v : V) (a : Bool) :
    ∃ w a' ε, w ≠ v ∧ darkAt hκ w a' = darkAt hκ v a ∧
      (∀ s, endAt hκ w a' (s ^^ ε) = ((endAt hκ v a s).1, !(endAt hκ v a s).2)) ∧
      ∀ u c, darkAt hκ u c = darkAt hκ v a → (u = v ∧ c = a) ∨ (u = w ∧ c = a') := by
  set e := fun s => (endAt hκ v a s).1
  set b := fun s => (endAt hκ v a s).2
  obtain ⟨a', s₀, h₀⟩ := exists_endAt hκ (e false) (!b false)
  set w := P.endDisc (e false) (!b false)
  have hwv : w ≠ v := fun h => by
    have h1 : P.endDisc (e false) (!b false) = P.endDisc (e false) (b false) :=
      h.trans (endAt_spec hκ v a false).1.symm
    have := P.endDisc_ne (e false)
    revert h1
    cases b false <;> intro h1
    exacts [this h1.symm, this h1]
  have heq : darkAt hκ w a' = darkAt hκ v a := side_unique (darkAt_mem hκ w a') (darkAt_mem hκ v a)
    ((isSide_darkAt_iff hκ w a' _).2 ⟨s₀, congrArg Prod.fst h₀⟩) (isSide_darkAt hκ v a false)
  have h₁ : endAt hκ w a' (!s₀) = (e true, !b true) := by
    obtain ⟨s, hs⟩ := (isSide_darkAt_iff hκ v a _).1 (heq ▸ isSide_darkAt hκ w a' (!s₀))
    have hs1 : s = true := by
      cases s
      · have hne := endAt_fst_ne hκ w a'
        have h₀' : (endAt hκ w a' s₀).1 = e false := by rw [h₀]
        have : (endAt hκ w a' (!s₀)).1 = (endAt hκ w a' s₀).1 := hs.symm.trans h₀'.symm
        revert this
        cases s₀ <;> intro this
        exacts [absurd this.symm hne, absurd this hne]
      · rfl
    subst hs1
    refine Prod.ext hs.symm (Bool.eq_not.2 fun h => hwv ?_)
    rw [← (endAt_spec hκ w a' (!s₀)).1, ← (endAt_spec hκ v a true).1, h, ← hs]
  refine ⟨w, a', s₀, hwv, heq, fun s => ?_, fun u c huc => ?_⟩
  · cases s
    · rw [Bool.false_xor]; exact h₀
    · rw [Bool.true_xor]; exact h₁
  · obtain ⟨s, hs⟩ := (isSide_darkAt_iff hκ u c _).1 (huc ▸ isSide_darkAt hκ v a false)
    by_cases hb : (endAt hκ u c s).2 = b false
    · obtain ⟨h1, h2, -⟩ := endAt_injective hκ (Prod.ext hs hb :
        endAt hκ u c s = endAt hκ v a false)
      exact Or.inl ⟨h1, h2⟩
    · obtain ⟨h1, h2, -⟩ := endAt_injective hκ ((Prod.ext hs (Bool.eq_not.2 hb) :
        endAt hκ u c s = (e false, !b false)).trans h₀.symm)
      exact Or.inr ⟨h1, h2⟩

/-- The square on a dark region, its upright sides on the two discs. -/
private theorem exists_square (hκ : P.IsFramed κ) {v w : V} {a a' ε : Bool} (hwv : w ≠ v)
    (heq : darkAt hκ w a' = darkAt hκ v a)
    (hend : ∀ s, endAt hκ w a' (s ^^ ε) = ((endAt hκ v a s).1, !(endAt hκ v a s).2))
    (honly : ∀ u c, darkAt hκ u c = darkAt hκ v a → (u = v ∧ c = a) ∨ (u = w ∧ c = a')) :
    ∃ q : C(I × I, Sphere2), Injective q ∧ range q = closure (darkAt hκ v a) ∧
      (∀ s, q (0, s) = pt P κ v (pole a, s)) ∧
      (∀ s, q (1, s) = pt P κ w (pole a', cond ε (σ s) s)) ∧
      (∀ z, q z ∈ P.light ↔ z.2 = 0 ∨ z.2 = 1) ∧
      ∀ z u, q z ∈ range (P.disc u) → z.1 = 0 ∨ z.1 = 1 := by
  set R := darkAt hκ v a
  have hR := darkAt_mem hκ v a
  set e := fun s => (endAt hκ v a s).1
  -- the arcs, from the first disc to the second
  let arc' : Bool → I → Sphere2 := fun s x =>
    P.arc (e s) (cond (endAt hκ v a s).2 (σ x : ℝ) x)
  have hmem : ∀ s (x : I), cond (endAt hκ v a s).2 (σ x : ℝ) x ∈ Icc (0 : ℝ) 1 := fun s x => by
    cases (endAt hκ v a s).2
    exacts [x.2, (σ x).2]
  have harc0 : ∀ s, arc' s 0 = pt P κ v (pole a, pole s) := fun s => by
    rw [← (endAt_spec hκ v a s).2]
    show P.arc _ _ = P.arc _ _
    congr 1
    cases (endAt hκ v a s).2 <;> simp
  have harc1 : ∀ s, arc' s 1 = pt P κ w (pole a', pole (s ^^ ε)) := fun s => by
    rw [← (endAt_spec hκ w a' _).2, hend s]
    show P.arc _ _ = P.arc _ _
    congr 1
    cases (endAt hκ v a s).2 <;> simp
  have hpole : ∀ s, cond ε (σ (pole s)) (pole s) = pole (s ^^ ε) := fun s => by
    cases s <;> cases ε <;> simp [pole]
  let b : I × I → Sphere2 := fun z =>
    if z.1 = 0 then pt P κ v (pole a, z.2)
    else if z.1 = 1 then pt P κ w (pole a', cond ε (σ z.2) z.2)
    else if z.2 = 0 then arc' false z.1 else arc' true z.1
  have hb0 : ∀ s, b (0, s) = pt P κ v (pole a, s) := fun s => if_pos rfl
  have hb1 : ∀ s, b (1, s) = pt P κ w (pole a', cond ε (σ s) s) := fun s =>
    (if_neg one_ne_zero).trans (if_pos rfl)
  have hbl : ∀ x s, b (x, pole s) = arc' s x := fun x s => by
    by_cases h0 : x = 0
    · subst h0; rw [hb0, harc0]
    by_cases h1 : x = 1
    · subst h1; rw [hb1, harc1, hpole]
    cases s
    · exact ((if_neg h0).trans (if_neg h1)).trans (if_pos rfl)
    · exact ((if_neg h0).trans (if_neg h1)).trans (if_neg one_ne_zero)
  set Q : Set (I × I) := {z | (z.1 = 0 ∨ z.1 = 1) ∨ (z.2 = 0 ∨ z.2 = 1)}
  have hQc : ContinuousOn b Q := by
    have hf : ∀ c : I, IsClosed {z : I × I | z.1 = c} :=
      fun c => isClosed_eq continuous_fst continuous_const
    have hs : ∀ c : I, IsClosed {z : I × I | z.2 = c} :=
      fun c => isClosed_eq continuous_snd continuous_const
    have hflip : Continuous fun s : I => cond ε (σ s) s := by
      cases ε
      exacts [continuous_id, unitInterval.continuous_symm]
    have harc : ∀ s, Continuous (arc' s) := fun s => by
      refine (P.continuousOn_arc (e s)).comp_continuous ?_ (hmem s)
      cases (endAt hκ v a s).2 <;> simp only [cond_true, cond_false] <;> fun_prop
    have hv : ContinuousOn b {z | z.1 = 0} := ((P.disc v).continuous.comp ((κ v).continuous.comp
      (continuous_const.prodMk continuous_snd))).continuousOn.congr
        fun z (hz : z.1 = 0) => (congrArg b (Prod.ext hz rfl : z = (0, z.2))).trans (hb0 z.2)
    have hw : ContinuousOn b {z | z.1 = 1} := ((P.disc w).continuous.comp ((κ w).continuous.comp
      (continuous_const.prodMk (hflip.comp continuous_snd)))).continuousOn.congr
        fun z (hz : z.1 = 1) => (congrArg b (Prod.ext hz rfl : z = (1, z.2))).trans (hb1 z.2)
    have hl : ∀ s, ContinuousOn b {z | z.2 = pole s} := fun s =>
      ((harc s).comp continuous_fst).continuousOn.congr fun z (hz : z.2 = pole s) =>
        (congrArg b (Prod.ext rfl hz : z = (z.1, pole s))).trans (hbl z.1 s)
    exact (hv.union_of_isClosed hw (hf 0) (hf 1)).union_of_isClosed
      ((hl false).union_of_isClosed (hl true) (hs _) (hs _)) ((hf 0).union (hf 1))
      ((hs _).union (hs _))
  -- the inner points of the arcs
  have hinner : ∀ z ∈ Q, ¬(z.1 = 0 ∨ z.1 = 1) → ∃ s, z.2 = pole s ∧
      cond (endAt hκ v a s).2 (σ z.1 : ℝ) z.1 ∈ Ioo (0 : ℝ) 1 := fun z hz h => by
    obtain ⟨s, hs⟩ := exists_pole (hz.resolve_left h)
    have h0 : (0 : ℝ) < z.1 := unitInterval.pos_iff_ne_zero.2 fun h' => h (Or.inl h')
    have h1 : (z.1 : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 fun h' => h (Or.inr h')
    refine ⟨s, hs.symm, ?_⟩
    cases (endAt hκ v a s).2
    · exact ⟨h0, h1⟩
    · simp only [cond_true, unitInterval.coe_symm_eq, mem_Ioo]
      constructor <;> linarith
  have hoff : ∀ z ∈ Q, ∀ u, b z ∈ range (P.disc u) → z.1 = 0 ∨ z.1 = 1 := fun z hz u hu => by
    by_contra h
    obtain ⟨s, hs, ht⟩ := hinner z hz h
    rw [show z = (z.1, pole s) from Prod.ext rfl hs, hbl] at hu
    exact P.arc_notMem _ u _ ht hu
  have hQi : InjOn b Q := by
    rintro ⟨x, s⟩ hp ⟨x', s'⟩ hq h
    have hflip : Injective fun s : I => cond ε (σ s) s := by
      cases ε
      exacts [injective_id, unitInterval.symm_bijective.injective]
    by_cases hx : x = 0 ∨ x = 1
    · have hx' : x' = 0 ∨ x' = 1 := by
        rcases hx with rfl | rfl
        · exact hoff _ hq v ⟨κ v (pole a, s), (hb0 s).symm.trans h⟩
        · exact hoff _ hq w ⟨_, (hb1 s).symm.trans h⟩
      rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> simp only [hb0, hb1] at h <;>
        obtain ⟨h1, h2⟩ := pt_eq_pt h
      · exact Prod.ext rfl (congrArg Prod.snd h2 :)
      · exact absurd h1.symm hwv
      · exact absurd h1 hwv
      · exact Prod.ext rfl (hflip (congrArg Prod.snd h2 :))
    · obtain ⟨c, hc : s = pole c, ht⟩ := hinner _ hp hx
      subst hc
      have hx' : ¬(x' = 0 ∨ x' = 1) := fun hx' => by
        rcases hx' with rfl | rfl
        · exact hx (hoff _ hp v ⟨κ v (pole a, s'), (hb0 s').symm.trans h.symm⟩)
        · exact hx (hoff _ hp w ⟨_, (hb1 s').symm.trans h.symm⟩)
      obtain ⟨c', hc' : s' = pole c', ht'⟩ := hinner _ hq hx'
      subst hc'
      rw [hbl, hbl] at h
      by_cases hee : e c = e c'
      · obtain rfl : c = c' := by
          have hne := endAt_fst_ne hκ v a
          cases c <;> cases c' <;> first | rfl | exact absurd hee hne | exact absurd hee hne.symm
        have := P.injOn_arc (e c) (hmem c x) (hmem c x') h
        refine Prod.ext ?_ rfl
        cases hb : (endAt hκ v a c).2 <;> rw [hb] at this
        · exact Subtype.ext this
        · exact unitInterval.symm_bijective.injective (Subtype.ext this)
      · exact absurd h (P.arc_ne _ _ hee _ (hmem c x) _ (hmem c' x'))
  -- the rim is the frontier of the region
  have hQnet : ∀ z ∈ Q, b z ∈ P.net ∧ b z ∈ closure R ∧
      (b z ∈ P.light ↔ z.2 = 0 ∨ z.2 = 1) := by
    rintro ⟨x, s⟩ hz
    rcases hz with (hx | hx) | hs
    · obtain rfl : x = 0 := hx
      rw [hb0]
      exact ⟨Or.inl (mem_iUnion.2 ⟨v, mem_range_self _⟩), mem_closure_darkAt hκ v a s,
        hκ.mem_light_iff v _⟩
    · obtain rfl : x = 1 := hx
      rw [hb1]
      refine ⟨Or.inl (mem_iUnion.2 ⟨w, mem_range_self _⟩),
        heq ▸ mem_closure_darkAt hκ w a' _, (hκ.mem_light_iff w _).trans ?_⟩
      show (cond ε (σ s) s = 0 ∨ cond ε (σ s) s = 1) ↔ (s = 0 ∨ s = 1)
      cases ε
      · rfl
      · rw [cond_true, unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]
    · obtain ⟨c, rfl⟩ := exists_pole hs
      rw [hbl]
      have hm : arc' c x ∈ ⋃ e, P.arc e '' Icc 0 1 :=
        mem_iUnion.2 ⟨_, _, hmem c x, rfl⟩
      exact ⟨Or.inr hm, (isSide_darkAt hκ v a c).arc_mem_closure (hmem c x),
        iff_of_true (P.dark_inter_light.ge hm).2 (pole_mem c)⟩
  have hfr : frontier R = b '' Q := by
    rw [hR.1.isOpen.frontier_eq]
    refine subset_antisymm ?_ ?_
    · rintro y ⟨hyR, hyn⟩
      have hnet : y ∈ P.net := by
        by_contra hn
        obtain ⟨y', hy', hy'R⟩ := mem_closure_iff.1 hyR _
          P.isClosed_net.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hn)
        exact hyn ((P.isRegion_component hn).eq_of_mem hR.1 hy' hy'R ▸ mem_connectedComponentIn hn)
      rcases hnet with hd | harc
      · obtain ⟨u, hu⟩ := mem_iUnion.1 hd
        obtain ⟨⟨x, s⟩, -, rfl⟩ := exists_pt_of_mem_rim hκ
          (P.mem_rim_of_mem_range hu (Or.inl (closure_dark hR hyR)))
        obtain ⟨c, hc⟩ := exists_pole ((hκ.mem_dark_iff u _).1 (closure_dark hR hyR))
        subst hc
        rcases honly u c (P.eq_of_mem_closure (darkAt_mem hκ u c).1 hR.1
          (Or.inl (mem_iUnion.2 ⟨u, mem_range_self _⟩)) (mem_closure_darkAt hκ u c s) hyR
          (Or.inl ⟨(darkAt_mem hκ u c).2, hR.2⟩)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(0, s), Or.inl (Or.inl rfl), hb0 s⟩
        · refine ⟨(1, cond ε (σ s) s), Or.inl (Or.inr rfl), (hb1 _).trans ?_⟩
          cases ε <;> simp
      · obtain ⟨e', t, ht, rfl⟩ := mem_iUnion.1 harc
        obtain ⟨A, B, hA, -, hAd, -, -⟩ := P.exists_coloured_sides e'
        have hAR : A = R := P.eq_of_mem_closure hA.1 hR.1
          (Or.inr (mem_iUnion.2 ⟨e', t, ht, rfl⟩)) (hA.arc_mem_closure ht) hyR
          (Or.inl ⟨hAd, hR.2⟩)
        obtain ⟨c, hc⟩ := (isSide_darkAt_iff hκ v a e').1 ((show A = darkAt hκ v a from hAR) ▸ hA)
        subst hc
        refine ⟨(cond (endAt hκ v a c).2 (σ ⟨t, ht⟩) ⟨t, ht⟩, pole c), Or.inr (pole_mem c),
          (hbl _ c).trans ?_⟩
        show P.arc (e c) _ = P.arc (e c) t
        congr 1
        cases (endAt hκ v a c).2 <;> simp
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(hQnet z hz).2.1, fun h => hR.1.subset h (hQnet z hz).1⟩
  -- fill in the square
  have hQ : ∀ u : sphere (0 : E2) 1, (κ v).symm (inclusion sphere_subset_closedBall u) ∈ Q :=
    fun u => (hκ.norm_eq_one_iff v _).1 (by simp)
  have : CompactSpace (sphere (0 : E2) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hγ : IsEmbedding fun u => b ((κ v).symm (inclusion sphere_subset_closedBall u)) :=
    ((hQc.comp_continuous ((κ v).symm.continuous.comp (continuous_inclusion _))
      hQ).isClosedEmbedding fun u u' h =>
        inclusion_injective _ ((κ v).symm.injective (hQi (hQ u) (hQ u') h))).isEmbedding
  obtain ⟨g, hg, hgr, hgγ, hgU⟩ := exists_disc_of_frontier hR.1.isOpen
    (by obtain ⟨x, -, hx⟩ := hR.1; exact hx ▸ isPreconnected_connectedComponentIn)
    hR.1.nonempty hγ (hfr.trans (by
      ext y
      refine ⟨fun ⟨z, hz, hzy⟩ => ⟨⟨(κ v z).1, mem_sphere_zero_iff_norm.2
        ((hκ.norm_eq_one_iff v z).2 hz)⟩, ?_⟩, fun ⟨u, hu⟩ => ⟨_, hQ u, hu⟩⟩
      rw [← hzy]
      exact congrArg b ((κ v).symm_apply_apply z)))
  have hgb : ∀ z ∈ Q, g (κ v z) = b z := fun z hz => by
    have := hgγ ⟨(κ v z).1, mem_sphere_zero_iff_norm.2 ((hκ.norm_eq_one_iff v z).2 hz)⟩
    exact this.trans (congrArg b ((κ v).symm_apply_apply z))
  have hin : ∀ z ∉ Q, g (κ v z) ∈ R := fun z hz => (hgU _).2
    ((mem_closedBall_zero_iff.1 (κ v z).2).lt_or_eq.resolve_right
      fun h => hz ((hκ.norm_eq_one_iff v z).1 h))
  refine ⟨⟨g ∘ κ v, hg.continuous.comp (κ v).continuous⟩, hg.injective.comp (κ v).injective,
    ((κ v).surjective.range_comp g).trans hgr, fun s => (hgb _ (Or.inl (Or.inl rfl))).trans (hb0 s),
    fun s => (hgb _ (Or.inl (Or.inr rfl))).trans (hb1 s), fun z => ?_, fun z u hu => ?_⟩
  · show g (κ v z) ∈ P.light ↔ _
    by_cases hz : z ∈ Q
    · rw [hgb z hz]; exact (hQnet z hz).2.2
    · exact iff_of_false (hR.2 (hin z hz)).2 fun h => hz (Or.inr h)
  · by_cases hz : z ∈ Q
    · exact hoff z hz u (hgb z hz ▸ hu)
    · exact absurd (Or.inl (mem_iUnion.2 ⟨u, hu⟩)) (hR.1.subset (hin z hz))

/-- **Dark squares.** The dark part off the discs consists of disjoint squares whose upright
sides are exactly the upright sides of the discs and whose level sides are light. -/
theorem exists_squares [Nonempty V] (hκ : P.IsFramed κ) :
    ∃ (D : Type) (_ : Finite D) (q : D → C(I × I, Sphere2)) (π : V × Bool ≃ D × Bool),
      (∀ d, Injective (q d)) ∧ Pairwise (Disjoint on fun d => range (q d)) ∧
      (∀ d z, q d z ∈ P.dark) ∧ (∀ d z, q d z ∈ P.light ↔ z.2 = 0 ∨ z.2 = 1) ∧
      (∀ d z v, q d z ∈ range (P.disc v) → z.1 = 0 ∨ z.1 = 1) ∧
      (∀ y ∈ P.dark, (∀ v, y ∉ range (P.disc v)) → ∃ d z, q d z = y) ∧
      ∀ p : V × Bool, ∃ ε : Bool, ∀ s, q (π p).1 (cond (π p).2 1 0, s) =
        P.disc p.1 (κ p.1 (cond p.2 1 0, cond ε (σ s) s)) := by
  have : Finite (darkRegions P) := finite_darkRegions.to_subtype
  choose v a hva using fun d : darkRegions P => exists_eq_darkAt hκ ‹_› d.2
  choose w a' ε hne heq hend honly using fun d => exists_partner hκ (v d) (a d)
  choose q hqi hqr hq0 hq1 hql hqd using
    fun d => exists_square hκ (hne d) (heq d) (hend d) (honly d)
  have hdark : ∀ d z, q d z ∈ P.dark := fun d z =>
    closure_dark (darkAt_mem hκ (v d) (a d)) (hqr d ▸ mem_range_self z)
  let f : darkRegions P × Bool → V × Bool := fun p =>
    cond p.2 (w p.1, a' p.1) (v p.1, a p.1)
  have hfR : ∀ p, darkAt hκ (f p).1 (f p).2 = (p.1 : Set Sphere2) := fun ⟨d, c⟩ => by
    cases c
    exacts [hva d, (heq d).trans (hva d)]
  have hf : Bijective f := by
    refine ⟨fun ⟨d, c⟩ ⟨d', c'⟩ h => ?_, fun ⟨u, c⟩ => ?_⟩
    · obtain rfl : d = d' := Subtype.ext (by rw [← hfR (d, c), h, hfR (d', c')])
      cases c <;> cases c' <;> simp only [f, cond_true, cond_false, Prod.mk.injEq] at h <;>
        first | rfl | exact absurd h.1.symm (hne d) | exact absurd h.1 (hne d)
    · let d : darkRegions P := ⟨_, darkAt_mem hκ u c⟩
      rcases honly d u c (hva d).symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [⟨(d, false), by simp [f, h1, h2]⟩, ⟨(d, true), by simp [f, h1, h2]⟩]
  refine ⟨darkRegions P, ‹_›, q, (Equiv.ofBijective f hf).symm, hqi, fun d d' hdd => ?_, hdark,
    hql, hqd, fun y hy hoff => ?_, fun p => ?_⟩
  · refine disjoint_left.2 fun y hy hy' => hdd (Subtype.ext ?_)
    simp only [hqr, hva] at hy hy'
    by_cases hn : y ∈ P.net
    · exact P.eq_of_mem_closure d.2.1 d'.2.1 hn hy hy' (Or.inl ⟨d.2.2, d'.2.2⟩)
    · have hO := P.isClosed_net.isOpen_compl.connectedComponentIn (x := y)
      obtain ⟨z, hz, hzd⟩ := mem_closure_iff.1 hy _ hO (mem_connectedComponentIn hn)
      obtain ⟨z', hz', hzd'⟩ := mem_closure_iff.1 hy' _ hO (mem_connectedComponentIn hn)
      exact ((P.isRegion_component hn).eq_of_mem d.2.1 hz hzd).symm.trans
        ((P.isRegion_component hn).eq_of_mem d'.2.1 hz' hzd')
  · obtain ⟨R, hR, hyR⟩ : ∃ R ∈ darkRegions P, y ∈ closure R := by
      by_cases hn : y ∈ P.net
      · rcases hn with hn | hn
        · obtain ⟨u, hu⟩ := mem_iUnion.1 hn
          exact absurd hu (hoff u)
        · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hn
          obtain ⟨A, -, hA, -, hAd, -, -⟩ := P.exists_coloured_sides e
          exact ⟨A, ⟨hA.1, hAd⟩, hA.arc_mem_closure ht⟩
      · refine ⟨_, ⟨P.isRegion_component hn, (P.isRegion_component hn).subset_or.resolve_right
          fun h => (h (mem_connectedComponentIn hn)).2 hy⟩,
          subset_closure (mem_connectedComponentIn hn)⟩
    rw [show R = _ from (hva ⟨R, hR⟩).symm, ← hqr] at hyR
    exact ⟨_, hyR⟩
  · obtain ⟨⟨d, c⟩, rfl⟩ := hf.2 p
    rw [Equiv.ofBijective_symm_apply_apply]
    cases c
    · exact ⟨false, fun s => hq0 d s⟩
    · exact ⟨ε d, fun s => hq1 d s⟩

end Painting

end Canon.Sphere2
