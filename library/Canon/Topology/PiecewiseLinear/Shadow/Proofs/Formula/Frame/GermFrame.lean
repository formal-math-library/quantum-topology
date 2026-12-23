/-
Frames of the edge germs of triangulated simple polyhedra exist.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineGraphs
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.SpineComplex
import Mathlib.SetTheory.Cardinal.Order

/-!
# Existence of frames of edge germs

The singular edges at a vertex of a spine complex lead to the branch vertices of its link, and
triangles along one arc of the link lie in one corner.  With two branch vertices each arc has one
edge at either, so a listing at one germ gives the opposite listing at the other; with four there
is one arc for each pair, so any numbering of the germs is that of a tetrahedral graph.

## Main results

* `Geometry.SimplicialComplex.isSingularEdge_iff`: singular edges and branch vertices.
* `Geometry.SimplicialComplex.sameCorner_of_linked`: arcs and corners.
* `Geometry.SimplicialComplex.nonempty_germFrame`: frames exist.
-/

noncomputable section

open Set Canon Canon.Ends Canon.GluingSpines

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (hT : T.faces.Finite)

/-- The triangles through two points, as a finite set. -/
theorem trianglesAt_pair_eq (w x : E) :
    {t | t ∈ T.faces ∧ t.card = 3 ∧ w ∈ t ∧ x ∈ t} =
      (trianglesAt hT {w, x} : Set (Finset E)) := by
  ext t
  simp only [mem_ofPred_eq, Finset.mem_coe, mem_trianglesAt, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, and_assoc]

/-- The singular edges at a vertex lead to the branch vertices of its link. -/
theorem isSingularEdge_iff (hK : IsSpineComplex T) {w x : E} :
    T.IsSingularEdge w x ↔ x ∈ branchVertices (linkEdges hT w) := by
  have key : ∀ {n : ℕ}, (3 : ℕ∞) ≤ (n : ℕ∞) ↔ 3 ≤ n := fun {n} ↦ by exact_mod_cast Iff.rfl
  rw [IsSingularEdge, trianglesAt_pair_eq hT, Set.encard_coe_eq_coe_finsetCard, key]
  constructor
  · rintro ⟨hne, h3⟩
    rw [← card_filter_linkEdges hT hne.symm] at h3
    obtain ⟨e, he⟩ := Finset.card_pos.1
      (show 0 < ((linkEdges hT w).filter (x ∈ ·)).card by omega)
    obtain ⟨he, hxe⟩ := Finset.mem_filter.1 he
    exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨e, he, hxe⟩, by omega⟩
  · intro hx
    obtain ⟨hxV, hne⟩ := Finset.mem_filter.1 hx
    obtain ⟨hxw, he⟩ := pair_mem_faces_of_mem_link hT hxV
    refine ⟨hxw.symm, ?_⟩
    rw [card_filter_linkEdges hT hxw] at hne
    rcases hK.card_trianglesAt hT he (Finset.card_pair hxw.symm) with h | h <;> omega

/-- The singular edges at a vertex, as the branch vertices of its link. -/
theorem branches_eq (hK : IsSpineComplex T) (w : E) :
    T.branches w = (branchVertices (linkEdges hT w) : Set E) :=
  Set.ext fun _ ↦ isSingularEdge_iff hT hK

/-- Two edges of one arc of the link lie in one corner. -/
theorem sameCorner_of_linked (hK : IsSpineComplex T) {w : E} {e f : Finset E}
    (h : ArcLinked (linkEdges hT w) e f) : T.SameCorner w (insert w e) (insert w f) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨ha, hb, z, hza, hzb, hd⟩ := hab
    obtain ⟨hwa, hca, hfa⟩ := (mem_linkEdges hT).1 ha
    obtain ⟨hwb, hcb, hfb⟩ := (mem_linkEdges hT).1 hb
    by_cases hab' : a = b
    · exact hab' ▸ ih
    refine ih.tail ⟨hfa, hfb, by rw [Finset.card_insert_of_notMem hwa, hca],
      by rw [Finset.card_insert_of_notMem hwb, hcb], z, ?_, fun h ↦ hwa (h ▸ hza), fun h ↦ ?_⟩
    · have hz : ({z} : Finset E) = a ∩ b := by
        refine Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2
          (Finset.mem_inter.2 ⟨hza, hzb⟩)) (not_lt.1 fun hlt ↦ hab' ?_)
        rw [Finset.card_singleton] at hlt
        exact (Finset.eq_of_subset_of_card_le (s := a ∩ b) Finset.inter_subset_left
          (by omega)).symm.trans
            (Finset.eq_of_subset_of_card_le (s := a ∩ b) Finset.inter_subset_right (by omega))
      rw [← Finset.insert_inter_distrib, ← hz]
    · exact (Finset.mem_filter.1 ((isSingularEdge_iff hT hK).1 h)).2 hd

/-- Three different edges of the link at a branch vertex list the triangles at its germ. -/
theorem side_spec_of {w x : E} {n : ℕ} (hn : IsSpineLink (linkEdges hT w) n)
    (hx : x ∈ branchVertices (linkEdges hT w)) {s : Fin 3 → E}
    (hs : ∀ i, ({x, s i} : Finset E) ∈ linkEdges hT w)
    (hinj : Function.Injective fun i ↦ ({x, s i} : Finset E)) :
    Function.Injective s ∧ ∀ y, T.IsOrderedFace ![w, x, y] ↔ y ∈ Set.range s := by
  have himage : Finset.univ.image (fun i ↦ ({x, s i} : Finset E)) =
      (linkEdges hT w).filter (x ∈ ·) :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun i _ ↦ Finset.mem_filter.2 ⟨hs i, by simp⟩)
      (by rw [hn.branch_three x hx, Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_fin])
  have himg : ∀ y, Finset.univ.image ![w, x, y] = insert w ({x, y} : Finset E) := fun y ↦ by
    ext; simp [Fin.exists_fin_succ, eq_comm]
  refine ⟨fun i j h ↦ hinj (by simp [h]), fun y ↦ ⟨fun ⟨hy, hf⟩ ↦ ?_, ?_⟩⟩
  · have hwx : w ≠ x := fun h ↦ absurd (@hy 0 1 (by simpa using h)) (by decide)
    have hwy : w ≠ y := fun h ↦ absurd (@hy 0 2 (by simpa using h)) (by decide)
    have hxy : x ≠ y := fun h ↦ absurd (@hy 1 2 (by simpa using h)) (by decide)
    have hmem : ({x, y} : Finset E) ∈ linkEdges hT w :=
      (mem_linkEdges hT).2 ⟨by simp [hwx, hwy], Finset.card_pair hxy, himg y ▸ hf⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1
      (himage ▸ Finset.mem_filter.2 ⟨hmem, Finset.mem_insert_self x _⟩)
    refine ⟨i, ?_⟩
    have : y ∈ ({x, s i} : Finset E) := hi ▸ by simp
    simpa [hxy.symm, eq_comm] using this
  · rintro ⟨i, rfl⟩
    obtain ⟨hw, hc, hf⟩ := (mem_linkEdges hT).1 (hs i)
    have hxs : x ≠ s i := fun h ↦ by simp [← h] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    refine ⟨fun p q h ↦ ?_, himg _ ▸ hf⟩
    fin_cases p <;> fin_cases q <;> simp_all [eq_comm]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- An edge through a point is that point and another. -/
theorem exists_eq_pair {e : Finset E} (he : e.card = 2) {x : E} (hx : x ∈ e) :
    ∃ y, e = {x, y} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1
    (show (e.erase x).card = 1 by rw [Finset.card_erase_of_mem hx, he])
  exact ⟨y, by rw [← Finset.insert_erase hx, hy]⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Three edges at a branch vertex of a link, by their other ends. -/
theorem exists_listing {Γ : Finset (Finset E)} {n : ℕ} (hn : IsSpineLink Γ n) {x : E}
    (hx : x ∈ branchVertices Γ) :
    ∃ s : Fin 3 → E, (∀ i, ({x, s i} : Finset E) ∈ Γ) ∧
      Function.Injective fun i ↦ ({x, s i} : Finset E) := by
  let e : Fin 3 ≃ Γ.filter (x ∈ ·) := (Finset.equivFinOfCardEq (hn.branch_three x hx)).symm
  choose s hs using fun i ↦ exists_eq_pair (hn.card_eq _ (Finset.mem_filter.1 (e i).2).1)
    (Finset.mem_filter.1 (e i).2).2
  exact ⟨s, fun i ↦ hs i ▸ (Finset.mem_filter.1 (e i).2).1,
    fun i j h ↦ e.injective (Subtype.ext ((hs i).trans (h.trans (hs j).symm)))⟩

/-- The two listings at the germs of a vertex of valence two. -/
theorem exists_pairFrame (hK : IsSpineComplex T) {w : E}
    (hn : IsSpineLink (linkEdges hT w) 2) :
    ∃ (side : E → Fin 3 → E) (num : Fin 2 → E),
      (∀ x ∈ T.branches w, Function.Injective (side x) ∧
        ∀ y, T.IsOrderedFace ![w, x, y] ↔ y ∈ Set.range (side x)) ∧
      Set.range num = T.branches w ∧ ∀ j : Fin 3, T.SameCorner w
        {w, num 0, side (num 0) j} {w, num 1, side (num 1) j.rev} := by
  set Γ := linkEdges hT w
  obtain ⟨a, b, hab, hbr⟩ := Finset.card_eq_two.1 hn.card_branch
  have ha : a ∈ branchVertices Γ := by simp [hbr]
  have hb : b ∈ branchVertices Γ := by simp [hbr]
  obtain ⟨sa, hsa, hsainj⟩ := exists_listing hn ha
  choose f hf huniq using fun j : Fin 3 ↦ hn.existsUnique_edge_at rfl hb (hsa j.rev)
  have hfmem : ∀ j, f j ∈ Γ := fun j ↦ ArcLinked.mem (hf j).2 (hsa j.rev)
  choose sb hsb using fun j ↦ exists_eq_pair (hn.card_eq _ (hfmem j)) (hf j).1
  have hsbinj : Function.Injective fun j ↦ ({b, sb j} : Finset E) := fun i j h ↦ by
    have hl : ArcLinked Γ {a, sa i.rev} {a, sa j.rev} :=
      (hf i).2.trans (((hsb i).trans (h.trans (hsb j).symm)) ▸ ArcLinked.symm (hf j).2)
    exact Fin.rev_injective (hsainj (hn.eq_of_linked_at (by norm_num) ha (hsa _) (by simp)
      (by simp) hl))
  refine ⟨fun x ↦ if x = a then sa else sb, ![a, b], fun x hx ↦ ?_, ?_, fun j ↦ ?_⟩
  · rw [branches_eq hT hK, hbr] at hx
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simpa using side_spec_of hT hn ha hsa hsainj
    · simpa [hab.symm] using side_spec_of hT hn hb (fun j ↦ hsb j ▸ hfmem j) hsbinj
  · rw [branches_eq hT hK, hbr]
    simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
  · have h := sameCorner_of_linked hT hK (hf j.rev).2
    rw [Fin.rev_rev, hsb] at h
    simpa [hab.symm] using h

/-- The four listings at a true vertex. -/
theorem exists_quadFrame (hK : IsSpineComplex T) {w : E}
    (hn : IsSpineLink (linkEdges hT w) 4) :
    ∃ (side : E → Fin 3 → E) (num : Fin 4 → E),
      (∀ x ∈ T.branches w, Function.Injective (side x) ∧
        ∀ y, T.IsOrderedFace ![w, x, y] ↔ y ∈ Set.range (side x)) ∧
      Set.range num = T.branches w ∧ ∀ (p q : Fin 4) (i j : Fin 3),
        planarTarget p i = q → planarTarget q j = p →
          T.SameCorner w {w, num p, side (num p) i} {w, num q, side (num q) j} := by
  set Γ := linkEdges hT w
  let ν : Fin 4 ≃ branchVertices Γ := (Finset.equivFinOfCardEq hn.card_branch).symm
  let num : Fin 4 → E := fun p ↦ ν p
  have hnum : Function.Injective num := fun p q h ↦ ν.injective (Subtype.ext h)
  have hne : ∀ p i, planarTarget p i ≠ p := by decide
  have htinj : ∀ p, Function.Injective (planarTarget p) := by decide
  have hex : ∀ p i, ∃ y, ({num p, y} : Finset E) ∈ Γ ∧
      arcEnds Γ {num p, y} = {num p, num (planarTarget p i)} := fun p i ↦ by
    obtain ⟨g, hg, hends⟩ := hn.joined (num p) (ν p).2 (num (planarTarget p i)) (ν _).2
      fun h ↦ hne p i (hnum h).symm
    obtain ⟨-, f, hgf, hpf⟩ : num p ∈ arcEnds Γ g := by simp [hends]
    obtain ⟨y, rfl⟩ := exists_eq_pair (hn.card_eq f (ArcLinked.mem hgf hg)) hpf
    exact ⟨y, ArcLinked.mem hgf hg, (ArcLinked.arcEnds_eq hgf).trans hends⟩
  choose s hs hsends using hex
  have hsinj : ∀ p, Function.Injective fun i ↦ ({num p, s p i} : Finset E) := fun p i j h ↦ by
    have h' : ({num p, num (planarTarget p i)} : Set E) = {num p, num (planarTarget p j)} :=
      (hsends p i).symm.trans ((congrArg (arcEnds Γ) h).trans (hsends p j))
    have : num (planarTarget p i) ∈ ({num p, num (planarTarget p j)} : Set E) := h' ▸ by simp
    rcases this with h | h
    · exact absurd (hnum h) (hne p i)
    · exact htinj p (hnum h)
  refine ⟨fun x ↦ s (Function.invFun num x), num, fun x hx ↦ ?_, ?_, fun p q i j hp hq ↦ ?_⟩
  · rw [branches_eq hT hK] at hx
    obtain ⟨p, hp⟩ := ν.surjective ⟨x, hx⟩
    obtain rfl : num p = x := congrArg Subtype.val hp
    simp only [Function.leftInverse_invFun hnum p]
    exact side_spec_of hT hn (ν p).2 (hs p) (hsinj p)
  · rw [branches_eq hT hK]
    ext x
    exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ (ν p).2,
      fun hx ↦ ⟨ν.symm ⟨x, hx⟩, congrArg Subtype.val (ν.apply_symm_apply _)⟩⟩
  · simp only [Function.leftInverse_invFun hnum p, Function.leftInverse_invFun hnum q]
    exact sameCorner_of_linked hT hK (hn.linked_of_arcEnds_eq rfl (hs p i) (hs q j)
      (by rw [hsends, hsends, hp, hq, Set.pair_comm]))

include hT in
/-- **Frames of edge germs.**  A finite triangulation of a simple polyhedron without boundary has
a frame of its edge germs. -/
theorem nonempty_germFrame (h : IsClosedPLSimplePolyhedron T.space) : Nonempty T.GermFrame := by
  classical
  have hK := isSpineComplex_of_isClosedPLSimplePolyhedron hT h
  have hcard : ∀ w, (T.branches w).ncard = (branchVertices (linkEdges hT w)).card := fun w ↦ by
    rw [branches_eq hT hK, Set.ncard_coe_finset]
  have hlink : ∀ w, (T.branches w).Nonempty →
      IsSpineLink (linkEdges hT w) 2 ∧ (T.branches w).ncard = 2 ∨
        IsSpineLink (linkEdges hT w) 4 ∧ (T.branches w).ncard = 4 := fun w ⟨x, hx⟩ ↦ by
    rw [branches_eq hT hK] at hx
    obtain ⟨hxw, he⟩ := pair_mem_faces_of_mem_link hT (Finset.mem_filter.1 hx).1
    obtain ⟨n, hn⟩ := hK.link w (T.down_closed he (by simp) (Finset.singleton_nonempty w))
    rcases hn.count with rfl | rfl | rfl
    · exact absurd (Finset.card_eq_zero.1 hn.card_branch) (Finset.ne_empty_of_mem hx)
    · exact .inl ⟨hn, (hcard w).trans hn.card_branch⟩
    · exact .inr ⟨hn, (hcard w).trans hn.card_branch⟩
  have hw : ∀ w, ∃ (side : E → Fin 3 → E) (np : Fin 2 → E) (nq : Fin 4 → E),
      (∀ x, T.IsSingularEdge w x → Function.Injective (side x) ∧
        ∀ y, T.IsOrderedFace ![w, x, y] ↔ y ∈ Set.range (side x)) ∧
      ((T.branches w).ncard = 2 → Set.range np = T.branches w ∧ ∀ j : Fin 3, T.SameCorner w
        {w, np 0, side (np 0) j} {w, np 1, side (np 1) j.rev}) ∧
      ((T.branches w).ncard = 4 → Set.range nq = T.branches w ∧ ∀ (p q : Fin 4) (i j : Fin 3),
        planarTarget p i = q → planarTarget q j = p →
          T.SameCorner w {w, nq p, side (nq p) i} {w, nq q, side (nq q) j}) := fun w ↦ by
    rcases (T.branches w).eq_empty_or_nonempty with he | hne
    · refine ⟨fun _ _ ↦ w, fun _ ↦ w, fun _ ↦ w, fun x hx ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · exact absurd (show x ∈ T.branches w from hx) (he ▸ Set.notMem_empty x)
      all_goals simp [he] at h
    · rcases hlink w hne with ⟨hn, h2⟩ | ⟨hn, h4⟩
      · obtain ⟨side, num, hside, hrange, hcor⟩ := exists_pairFrame hT hK hn
        exact ⟨side, num, fun _ ↦ w, hside, fun _ ↦ ⟨hrange, hcor⟩, fun h ↦ by omega⟩
      · obtain ⟨side, num, hside, hrange, hcor⟩ := exists_quadFrame hT hK hn
        exact ⟨side, fun _ ↦ w, num, hside, fun h ↦ by omega, fun _ ↦ ⟨hrange, hcor⟩⟩
  choose side np nq hside hpair hquad using hw
  refine ⟨⟨side, WellOrderingRel, np, nq, hside, fun w x hwx ↦ ?_, hpair, hquad⟩⟩
  refine ⟨fun h h' ↦ asymm_of WellOrderingRel h h', fun h ↦ ?_⟩
  rcases trichotomous_of WellOrderingRel w x with h' | h' | h'
  exacts [h', absurd h' hwx.1, absurd h' h]

end Geometry.SimplicialComplex
