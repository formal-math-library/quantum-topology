/-
The solid lifts and the bridges of a reading.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Exposed
import Canon.ThreeDIndex.Invariance.Proofs.Layering.Sites
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.Reading

/-!
# Bridges of a reading

When the lifts of a triangulation are read as the tetrahedra of a layout, the simplices of each
cell are its solid lifts, and the flat tetrahedra over each two-dimensional cell are laid down one
by one, from the solid sides of either of the two cells to those of the other.

## Main results

* `SpineCalculus.Realisation.IsReading.isSolidIn_iff`: the solid lifts in a cell.
* `SpineCalculus.Realisation.IsReading.exists_isBridge`: the flips of a cell as a bridge.
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.Filling
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

/-- The vertices of a flip lie in the two-dimensional cell. -/
theorem Filling.IsLayout.quadSet_flip_subset {ι : Type*} [DecidableEq ι] {C : Sites ι}
    {L : Layout ι} (hL : IsLayout C L) {F : Finset ι} (hF : IsTwoCell C F) {j : ℕ}
    (hj : j < L.len F) : quadSet (L.flip F j) ⊆ F := by
  have hsub := (hL.isTriangulation F hF j hj.le).subset
  have hflip := hL.isFlip F hF j hj
  have h012 := hsub _ (hflip.old_subset (Finset.mem_insert_self _ _))
  have h023 := hsub _ (hflip.old_subset (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rw [quadSet_eq]
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h012 h023 ⊢
  exact ⟨h012.1, h012.2.1, h012.2.2, h023.2.2⟩

namespace Realisation.IsReading

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}
  {L : Layout (CuspSite hS g)} {v : T.Lift S → Fin 4 → OnePoint ℂ}
  {node : T.Lift S → Node (CuspSite hS g)} (N : IsReading h hk L v node)

/-- The sides exposed on a two-dimensional cell at a stage. -/
def exposed (F : Finset (CuspSite hS g)) (j : ℕ) : Set (T.Lift S × Fin 4) :=
  {p | N.triangle p ∈ L.stage F j ∧ L.IsCarrier F j (N.triangle p) (node p.1)}

variable {F : Finset (CuspSite hS g)} (hL : IsLayout (cuspSites (hΓ := hS) hk h) L)

include N hL

/-- The points of a side lie in the points of a set when its triangle lies in the set. -/
theorem forall_mem_image_iff {x : T.Lift S} {c : Fin 4} (A : Finset (CuspSite hS g)) :
    (∀ i, i ≠ c → v x i ∈ cuspPoint hS g '' (A : Set (CuspSite hS g))) ↔
      N.triangle (x, c) ⊆ A := by
  rw [← Finset.coe_subset, ← image_subset_image_iff (cuspPoint_injective (hΓ := hS) h),
    N.image_triangle hL]
  exact (forall_mem_image (s := {i | i ≠ c}) (f := v x)).symm

/-- A flat tetrahedron has the four triangles of its flip as sides. -/
theorem triangle_mem_pair {x : T.Lift S} {j : ℕ} (hx : node x = Sum.inr (F, j)) (c : Fin 4) :
    N.triangle (x, c) ∈ oldPair (L.flip F j) ∨ N.triangle (x, c) ∈ newPair (L.flip F j) := by
  obtain ⟨hs, h3⟩ := N.triangle_spec hL (x, c)
  have ht := N.isTet_node x
  rw [hx] at hs ht
  have hq := (hL.isFlip F ht.1 j ht.2).injective
  obtain ⟨i, hi⟩ : ∃ i, L.flip F j i ∉ N.triangle (x, c) := by
    by_contra! hall
    have : (quadSet (L.flip F j)).card ≤ (N.triangle (x, c)).card :=
      Finset.card_le_card (Finset.image_subset_iff.2 fun i _ => hall i)
    rw [h3, quadSet, Finset.card_image_of_injective _ hq, Finset.card_fin] at this
    omega
  have he : N.triangle (x, c) = (Finset.univ.erase i).image (L.flip F j) := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 (hs hy)
      exact Finset.mem_image_of_mem _
        (Finset.mem_erase.2 ⟨fun e => hi (e ▸ hy), Finset.mem_univ _⟩)
    · rw [h3, Finset.card_image_of_injective _ hq, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin]
  rw [he]
  have h4 : ∀ i : Fin 4, Finset.univ.erase i = ({0, 1, 2} : Finset (Fin 4)) ∨
      Finset.univ.erase i = ({0, 2, 3} : Finset (Fin 4)) ∨
      Finset.univ.erase i = ({0, 1, 3} : Finset (Fin 4)) ∨
      Finset.univ.erase i = ({1, 2, 3} : Finset (Fin 4)) := by decide
  rcases h4 i with e' | e' | e' | e' <;> simp [e', oldPair, newPair, Finset.image_insert]

/-- The solid lifts in a cell are its simplices. -/
theorem isSolidIn_iff {A : Finset (CuspSite hS g)} (hA : IsCellSet (cuspSites (hΓ := hS) hk h) A)
    {x : T.Lift S} :
    IsSolidIn v (cuspPoint hS g '' (A : Set (CuspSite hS g))) x ↔
      ∃ s ∈ L.tri A, node x = Sum.inl (A, s) := by
  have ht := N.isTet_node x
  rw [IsSolidIn, N.range_v, image_subset_image_iff (cuspPoint_injective (hΓ := hS) h),
    Finset.coe_subset]
  rcases hu : node x with ⟨B, s⟩ | ⟨F', j⟩ <;> rw [hu] at ht
  · constructor
    · rintro ⟨hsub, -⟩
      obtain rfl := hL.eq_cell_of_verts_subset ht.1 hA ht.2 hsub
      exact ⟨s, ht.2, rfl⟩
    · rintro ⟨s', hs', he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj he)
      exact ⟨(hL.tri_isTriangulation _ hA).subset _ hs', N.isPositive x _ _ hu⟩
  · refine iff_of_false (fun hh => ?_) (by simp)
    have hr := N.range_v x
    rw [hu] at hr
    choose i hi hv using fun c => hr.subset (mem_range_self c)
    have hpos : 0 < coneDet fun c => (i c).vec :=
      (isPositiveTetrahedron_iff_coneDet_pos (fun _ => (vec_cuspSite_mem _).1)
        (fun _ => (vec_cuspSite_mem _).2.1) fun _ => (vec_cuspSite_mem _).2.2).1
        (funext hv ▸ hh.2 : IsPositiveTetrahedron fun c => cuspPoint hS g (i c))
    exact hpos.ne' (hL.coneDet_flat_eq_zero ht.1 fun c =>
      hL.quadSet_flip_subset ht.1 ht.2 (hi c))

/-- The first sides exposed are the solid sides of the cell below. -/
theorem exposed_zero (hF : IsTwoCell (cuspSites (hΓ := hS) hk h) F) :
    N.exposed F 0 = sidesAlong v (cuspPoint hS g '' (L.below F : Set (CuspSite hS g)))
      (cuspPoint hS g '' (L.above F : Set (CuspSite hS g))) := by
  obtain ⟨hb, -, -, hi⟩ := hL.cells F hF
  ext ⟨x, c⟩
  simp only [exposed, sidesAlong, Set.mem_ofPred_eq, hL.mem_stage_zero hF, N.isSolidIn_iff hL hb,
    N.forall_mem_image_iff hL]
  constructor
  · rintro ⟨s, hs, -, htF, -, hu⟩
    exact ⟨⟨s, hs, hu⟩, fun y hy => (Finset.mem_inter.1 (hi.symm ▸ htF hy)).2⟩
  · rintro ⟨⟨s, hs, hu⟩, hta⟩
    have hts : N.triangle (x, c) ⊆ s := by
      have := (N.triangle_spec hL (x, c)).1
      rw [hu] at this
      exact this
    exact ⟨s, hs, hts, fun y hy => hi ▸ Finset.mem_inter.2
      ⟨(hL.tri_isTriangulation _ hb).subset s hs (hts hy), hta hy⟩,
      (N.triangle_spec hL _).2, hu⟩

/-- **One flip lays one lift down.** -/
theorem isLayStep (hF : IsTwoCell (cuspSites (hΓ := hS) hk h) F) {j : ℕ} (hj : j < L.len F)
    {x : T.Lift S}
    (hx : node x = Sum.inr (F, j)) :
    IsLayStep nextSide (N.exposed F j) x (N.exposed F (j + 1)) := by
  have hfl := hL.isFlip F hF j hj
  have hseq := hL.isFlipSequence hF
  have hne : ({L.flip F j 0, L.flip F j 1, L.flip F j 2} : Finset (CuspSite hS g)) ≠
      {L.flip F j 0, L.flip F j 2, L.flip F j 3} := fun he => by
    have : L.flip F j 1 ∈ ({L.flip F j 0, L.flip F j 2, L.flip F j 3} : Finset _) :=
      he ▸ by simp
    simp [hfl.injective.eq_iff] at this
  have hverts : ∀ {t}, t ∈ oldPair (L.flip F j) → t ⊆ L.verts (node x) ∧ t.card = 3 :=
    fun {t} ht => by
      refine ⟨?_, hL.card_of_mem_stage hF hj.le (hfl.old_subset ht)⟩
      rw [hx]
      simp only [oldPair, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp [Layout.verts, quadSet_eq, Finset.insert_subset_iff]
  obtain ⟨a, ha⟩ := N.exists_triangle_eq hL (hverts (Finset.mem_insert_self _ _)).1
    (hverts (Finset.mem_insert_self _ _)).2
  obtain ⟨a', ha'⟩ := N.exists_triangle_eq hL
    (hverts (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    (hverts (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  have hside : ∀ c, N.triangle (x, c) ∈ oldPair (L.flip F j) ↔ c = a ∨ c = a' := fun c => by
    simp only [oldPair, Finset.mem_insert, Finset.mem_singleton, ← ha, ← ha']
    exact or_congr ⟨N.triangle_injective hL, fun e' => by rw [e']⟩
      ⟨N.triangle_injective hL, fun e' => by rw [e']⟩
  have hnotnew : ∀ {t}, t ∈ oldPair (L.flip F j) → t ∉ newPair (L.flip F j) := fun ht hn =>
    (hseq.mem_newPair hj hn).2 (hfl.old_subset ht)
  -- on an old triangle only the side glued to the flat lift is exposed
  have hold : ∀ c, N.triangle (x, c) ∈ oldPair (L.flip F j) →
      nextSide (x, c) ∈ N.exposed F j ∧
        ∀ p ∈ N.exposed F j, N.triangle p = N.triangle (x, c) → p = nextSide (x, c) := by
    intro c hc
    obtain ⟨u, hu, -⟩ := hL.carrier_spec hF hj.le (hfl.old_subset hc)
    obtain ⟨hm, -⟩ := hL.mate_carrier_old hF hj hc hu
    refine ⟨⟨(N.triangle_nextSide hL (x, c)).symm ▸ hfl.old_subset hc, ?_⟩, fun p hp he => ?_⟩
    · rw [N.node_nextSide hL (p := (x, c)) (hx.symm ▸ hm.symm),
        N.triangle_nextSide hL (x, c)]
      exact hu
    · have h1 := (hL.mate_carrier_old hF hj (he.symm ▸ hc) hp.2).1
      rw [← hx] at h1
      have h2 : (nextSide p).1 = x := N.node_injective (N.node_nextSide hL h1)
      have h3 : nextSide p = (x, c) := Prod.ext h2 (N.triangle_injective hL (by
        have := N.triangle_nextSide hL p
        rw [he, ← Prod.mk.eta (p := nextSide p), h2] at this
        exact this))
      rw [← h3, nextSide_involutive]
  refine ⟨a, a', fun e' => hne (by rw [← ha, ← ha', e']), (hold a ((hside a).2 (.inl rfl))).1,
    (hold a' ((hside a').2 (.inr rfl))).1, ?_, ?_⟩
  · rintro ⟨y, c⟩ (rfl : y = x) hca hca' hmem
    exact (hseq.mem_newPair hj ((N.triangle_mem_pair hL hx c).resolve_left
      fun hc => ((hside c).1 hc).elim hca hca')).2 hmem.1
  · ext ⟨y, c⟩
    simp only [exposed, Set.mem_ofPred_eq, mem_union, Set.mem_sdiff, mem_insert_iff,
      mem_singleton_iff]
    rw [hL.carrier_succ hF hj]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · refine .inl ⟨⟨h1, h3⟩, ?_⟩
        rintro (e' | e') <;> rw [e'] at h2
        · exact h2 ((N.triangle_nextSide hL (x, a)).symm ▸ (hside a).2 (.inl rfl))
        · exact h2 ((N.triangle_nextSide hL (x, a')).symm ▸ (hside a').2 (.inr rfl))
      · obtain rfl : y = x := N.node_injective (h2.trans hx.symm)
        exact .inr ⟨rfl, fun e' => hnotnew ((hside c).2 (.inl e')) h1,
          fun e' => hnotnew ((hside c).2 (.inr e')) h1⟩
    · rintro (⟨⟨h1, h3⟩, hno⟩ | ⟨hy, hca, hca'⟩)
      · refine .inl ⟨h1, fun hc => hno ?_, h3⟩
        simp only [oldPair, Finset.mem_insert, Finset.mem_singleton] at hc
        exact hc.imp
          (fun e' => (hold a ((hside a).2 (.inl rfl))).2 _ ⟨h1, h3⟩ (e'.trans ha.symm))
          fun e' => (hold a' ((hside a').2 (.inr rfl))).2 _ ⟨h1, h3⟩ (e'.trans ha'.symm)
      · obtain rfl : y = x := hy
        exact .inr ⟨(N.triangle_mem_pair hL hx c).resolve_left
          fun hc => ((hside c).1 hc).elim hca hca', hx⟩

/-- The last sides exposed are glued to the solid sides of the cell above. -/
theorem image_exposed_last (hF : IsTwoCell (cuspSites (hΓ := hS) hk h) F) :
    nextSide '' N.exposed F (L.len F) =
      sidesAlong v (cuspPoint hS g '' (L.above F : Set (CuspSite hS g)))
        (cuspPoint hS g '' (L.below F : Set (CuspSite hS g))) := by
  obtain ⟨-, ha, -, hi⟩ := hL.cells F hF
  obtain ⟨-, hFa, -, -, -⟩ := hL.twoCell_spec hF
  ext ⟨y, c⟩
  simp only [sidesAlong, Set.mem_ofPred_eq, N.isSolidIn_iff hL ha, N.forall_mem_image_iff hL]
  constructor
  · rintro ⟨p, ⟨ht, hu⟩, hp⟩
    obtain ⟨s, hs, -, hm, -⟩ := hL.mate_carrier_last hF ht hu
    have e1 := N.node_nextSide hL hm
    have e2 := N.triangle_nextSide hL p
    rw [hp] at e1 e2
    refine ⟨⟨s, hs, e1⟩, fun z hz => ?_⟩
    rw [e2] at hz
    exact (Finset.mem_inter.1 (hi.symm ▸ (hL.isTriangulation F hF _ le_rfl).subset _ ht hz)).1
  · rintro ⟨⟨s, hs, hu⟩, htb⟩
    have hts : N.triangle (y, c) ⊆ s := by
      have := (N.triangle_spec hL (y, c)).1
      rw [hu] at this
      exact this
    have htF : N.triangle (y, c) ⊆ F := fun z hz => hi ▸ Finset.mem_inter.2
      ⟨htb hz, (hL.tri_isTriangulation _ ha).subset s hs (hts hz)⟩
    have hst : N.triangle (y, c) ∈ L.stage F (L.len F) := by
      rw [hL.stage_len F hF, hL.mem_faceTrace hF ha]
      exact ⟨htF, (N.triangle_spec hL _).2, s, hs, hts⟩
    obtain ⟨u, huc, -⟩ := hL.carrier_spec hF le_rfl hst
    obtain ⟨s', hs', hts', hm, -⟩ := hL.mate_carrier_last hF hst huc
    obtain rfl := hL.eq_of_subset_twoCell hF ha hFa htF (N.triangle_spec hL _).2 hs hs' hts hts'
    refine ⟨nextSide (y, c), ⟨?_, ?_⟩, nextSide_involutive _⟩
    · rw [N.triangle_nextSide hL (y, c)]
      exact hst
    · rw [N.node_nextSide hL (p := (y, c)) (hu.symm ▸ hm.symm),
        N.triangle_nextSide hL (y, c)]
      exact huc

/-- The triangles of the exposed sides are those of the stage, one side over each. -/
theorem bijOn_triangle_exposed (hF : IsTwoCell (cuspSites (hΓ := hS) hk h) F) {j : ℕ}
    (hj : j ≤ L.len F) :
    BijOn N.triangle (N.exposed F j) (L.stage F j : Set (Finset (CuspSite hS g))) := by
  refine ⟨fun p hp => hp.1, ?_, fun t ht => ?_⟩
  · rintro ⟨x, c⟩ hp ⟨y, d⟩ hq e
    obtain rfl : x = y := N.node_injective
      ((hL.carrier_spec hF hj hp.1).unique hp.2 (e ▸ hq.2))
    rw [N.triangle_injective hL e]
  · obtain ⟨u, hu, -⟩ := hL.carrier_spec hF hj ht
    obtain ⟨hu', htu⟩ := hL.carrier_isTet hF hj hu
    obtain ⟨x, rfl⟩ := N.exists_node_eq hu'
    obtain ⟨c, rfl⟩ := N.exists_triangle_eq hL htu (hL.card_of_mem_stage hF hj ht)
    exact ⟨(x, c), ⟨ht, hu⟩, rfl⟩

/-- The exposed sides, and the sides glued to them, triangulate the polygon of the cell. -/
theorem isPolygonTriangulation_exposed (hF : IsTwoCell (cuspSites (hΓ := hS) hk h) F) {j : ℕ}
    (hj : j ≤ L.len F) :
    IsPolygonTriangulation v (cuspPoint hS g '' (F : Set (CuspSite hS g))) (N.exposed F j) ∧
      IsPolygonTriangulation v (cuspPoint hS g '' (F : Set (CuspSite hS g)))
        (nextSide '' N.exposed F j) := by
  have hb := N.bijOn_triangle_exposed hL hF hj
  have he := fun p => N.triangle_nextSide hL p
  refine ⟨isPolygonTriangulation_of_isConeTriangulation h (hL.twoCell_spec hF).2.2.1
    (hL.isTriangulation F hF j hj) (fun t ht => hL.card_of_mem_stage hF hj ht) hb
    fun p _ => (N.image_triangle hL p).symm,
    isPolygonTriangulation_of_isConeTriangulation h (hL.twoCell_spec hF).2.2.1
    (hL.isTriangulation F hF j hj) (fun t ht => hL.card_of_mem_stage hF hj ht)
    (tri := N.triangle) ?_ fun p _ => (N.image_triangle hL p).symm⟩
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [he]
    exact hb.mapsTo hp
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
    rw [he, he] at e
    rw [hb.injOn hp hq e]
  · obtain ⟨p, hp, rfl⟩ := hb.surjOn ht
    exact ⟨nextSide p, mem_image_of_mem _ hp, he p⟩

/-- **The flips of a two-dimensional cell bridge it**, in either direction. -/
theorem exists_isBridge (hF : IsTwoCell (cuspSites (hΓ := hS) hk h) F) :
    ∃ list : List (T.Lift S),
      list.map node = (List.range (L.len F)).map (fun j => Sum.inr (F, j)) ∧
      IsBridge v (cuspPoint hS g '' (L.below F : Set (CuspSite hS g)))
        (cuspPoint hS g '' (L.above F : Set (CuspSite hS g))) list ∧
      IsBridge v (cuspPoint hS g '' (L.above F : Set (CuspSite hS g)))
        (cuspPoint hS g '' (L.below F : Set (CuspSite hS g))) list.reverse := by
  obtain ⟨-, -, -, hi⟩ := hL.cells F hF
  choose x hx using fun j : Fin (L.len F) =>
    N.exists_node_eq (u := Sum.inr (F, j.1)) ⟨hF, j.2⟩
  set list := List.ofFn x with hlist
  have hlen : list.length = L.len F := List.length_ofFn
  have hget : ∀ i (hil : i < list.length), node list[i] = Sum.inr (F, i) := fun i hil => by
    simp [hlist, hx]
  refine ⟨list, List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_, ?_⟩
  · rw [List.getElem_map, hget _ (by simpa using h1)]
    simp
  have hP : cuspPoint hS g '' (L.below F : Set (CuspSite hS g)) ∩
      cuspPoint hS g '' (L.above F : Set (CuspSite hS g)) =
        cuspPoint hS g '' (F : Set (CuspSite hS g)) := by
    rw [← image_inter (cuspPoint_injective (hΓ := hS) h), ← Finset.coe_inter, hi]
  have hside : ∀ y (c : Fin 4), sideVertices v (nextSide (y, c)) = sideVertices v (y, c) :=
    fun y c => sideVertices_nextSide N.hasIdealVertices (y, c)
  have hstep : ∀ i (hil : i < list.length),
      IsLayStep nextSide (N.exposed F i) list[i] (N.exposed F (i + 1)) := fun i hil =>
    N.isLayStep hL hF (hlen ▸ hil) (hget i hil)
  constructor
  · rw [IsBridge, hP, ← N.exposed_zero hL hF, ← N.image_exposed_last hL hF]
    refine isLayered_of_steps (X := N.exposed F) (fun y _ c => hside y c)
      (fun i hil => (N.isPolygonTriangulation_exposed hL hF (hlen ▸ hil)).1) hstep
      (N.isPolygonTriangulation_exposed hL hF le_rfl).2 fun s hs => ?_
    rw [hlen] at hs
    exact ⟨nextSide s, mem_image_of_mem _ hs, isGlued_neighbourLift s.1 s.2, rfl,
      (hside s.1 s.2).symm⟩
  · rw [IsBridge, inter_comm, hP, ← N.exposed_zero hL hF, ← N.image_exposed_last hL hF]
    have hback := isLayered_of_steps (l := list.reverse) (v := v)
      (P := cuspPoint hS g '' (F : Set (CuspSite hS g)))
      (X := fun i => nextSide '' N.exposed F (list.length - i)) (Y := N.exposed F 0)
      (fun y _ c => hside y c)
      (fun i _ => (N.isPolygonTriangulation_exposed hL hF (by omega)).2)
      (fun i hir => by
        have hil : i < list.length := List.length_reverse (as := list) ▸ hir
        have := (hstep (list.length - 1 - i) (by omega)).image nextSide_involutive
        rw [show list.length - 1 - i + 1 = list.length - i by omega] at this
        rw [List.getElem_reverse, show list.length - (i + 1) = list.length - 1 - i by omega]
        exact this)
      (N.isPolygonTriangulation_exposed hL hF (Nat.zero_le _)).1
      fun s hs => by
        simp only [List.length_reverse, Nat.sub_self] at hs
        obtain ⟨p, hp, rfl⟩ := hs
        exact ⟨p, hp, isGlued_nextSide p, congrArg Prod.snd (nextSide_involutive p),
          hside p.1 p.2⟩
    simpa only [Nat.sub_zero, hlen] using hback

end Realisation.IsReading

end SpineCalculus

end
