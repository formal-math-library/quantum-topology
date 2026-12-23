/-
Tests for normal coordinates on the tetrahedra of a simplicial complex.
-/
import Canon.Published2.NormalSurface.Coordinates
import Canon.Export.Knot.NormalPattern
import Canon.NormalSurface.Normal.Sanity
import Canon.NormalSurfaces.Counting
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace Published2.NormalSurfaceTest

open Finset Published2.NormalSurface

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-! ### Disc types -/

/-- Disc types depend only on the order of the vertices. -/
theorem discTypes_map (f : V ↪o W) (s : Finset V) :
    discTypes (s.map f.toEmbedding) =
      (discTypes s).map (mapEmbedding f.toEmbedding).toEmbedding := by
  ext P
  simp only [discTypes, mem_filter, mem_powerset, subset_map_iff, mem_map,
    RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  constructor
  · rintro ⟨⟨Q, hQ, rfl⟩, h⟩
    exact ⟨Q, ⟨hQ, by simpa using h⟩, rfl⟩
  · rintro ⟨Q, ⟨hQ, h⟩, rfl⟩
    exact ⟨⟨Q, hQ, rfl⟩, by simpa using h⟩

/-- A set of four vertices is the image of `{0, 1, 2, 3}` under a monotone embedding. -/
theorem exists_orderEmbedding {s : Finset V} (h : s.card = 4) :
    ∃ f : Fin 4 ↪o V, s = univ.map f.toEmbedding :=
  ⟨s.orderEmbOfFin h, by simp⟩

/-- A tetrahedron has seven disc types. -/
theorem card_discTypes {s : Finset V} (h : s.card = 4) : (discTypes s).card = 7 := by
  obtain ⟨f, rfl⟩ := exists_orderEmbedding h
  rw [discTypes_map, card_map]
  decide

/-- Four of the disc types are triangles, three are quadrilaterals. -/
theorem card_triangles {s : Finset V} (h : s.card = 4) :
    card {P ∈ discTypes s | P.card = 1} = 4 ∧ card {P ∈ discTypes s | P.card = 2} = 3 := by
  obtain ⟨f, rfl⟩ := exists_orderEmbedding h
  rw [discTypes_map, filter_map, filter_map, card_map, card_map]
  simp only [Function.comp_def, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map]
  decide

/-- Each division of the four vertices into two nonempty sets is that of exactly one disc type:
exactly one of the two sets names a type. -/
theorem mem_discTypes_iff_sdiff {s P : Finset V} (h : s.card = 4) (hP : P ⊆ s) (h0 : P.Nonempty)
    (h1 : P ≠ s) : P ∈ discTypes s ↔ s \ P ∉ discTypes s := by
  obtain ⟨f, rfl⟩ := exists_orderEmbedding h
  obtain ⟨Q, -, rfl⟩ := subset_map_iff.1 hP
  have key : ∀ Q : Finset (Fin 4), Q ≠ ∅ → Q ≠ univ →
      (Q ∈ discTypes univ ↔ univ \ Q ∉ discTypes univ) := by decide
  have hm : ∀ Q : Finset (Fin 4), Q.map f.toEmbedding ∈ discTypes (univ.map f.toEmbedding) ↔
      Q ∈ discTypes univ := fun Q => by
    rw [discTypes_map]
    exact mem_map' (mapEmbedding f.toEmbedding).toEmbedding
  rw [← Finset.map_sdiff, hm, hm]
  exact key Q (by rintro rfl; simp at h0) (by rintro rfl; exact h1 rfl)

/-- The quadrilateral that separates `1` and `3` from `0` and `2` is named `{0, 2}`. -/
theorem discTypes_example : ({0, 2} : Finset (Fin 4)) ∈ discTypes univ ∧
    ({1, 3} : Finset (Fin 4)) ∉ discTypes univ ∧ ({3} : Finset (Fin 4)) ∈ discTypes univ := by
  decide

/-! ### The numbering of the disc types in the library -/

/-- The sides of the numbered disc types depend only on the order of the vertices. -/
theorem discCut_map {m n : ℕ} (f : Fin m ↪o Fin n) (s : Finset (Fin m)) (k : Fin 7) :
    _root_.NormalSurface.discCut (s.map f.toEmbedding) k =
      (_root_.NormalSurface.discCut s k).map f.toEmbedding := by
  simp only [_root_.NormalSurface.discCut, filter_map, Function.comp_def,
    RelEmbedding.coe_toEmbedding, card_map, f.lt_iff_lt]

/-- The disc types are those numbered for `NormalSurface.coordinates`. -/
theorem image_discCut {n : ℕ} {s : Finset (Fin n)} (h : s.card = 4) :
    univ.image (_root_.NormalSurface.discCut s) = discTypes s := by
  obtain ⟨f, rfl⟩ := exists_orderEmbedding h
  have h4 : univ.image (_root_.NormalSurface.discCut (univ : Finset (Fin 4))) = discTypes univ := by
    decide
  rw [discTypes_map, ← h4]
  ext P
  simp [discCut_map]

/-- Different numbers belong to different disc types. -/
theorem discCut_injective {n : ℕ} {s : Finset (Fin n)} (h : s.card = 4) :
    Function.Injective (_root_.NormalSurface.discCut s) := by
  obtain ⟨f, rfl⟩ := exists_orderEmbedding h
  have h4 : Function.Injective (_root_.NormalSurface.discCut (univ : Finset (Fin 4))) := by
    decide
  intro k l hkl
  rw [discCut_map, discCut_map] at hkl
  exact h4 (map_injective _ hkl)

/-- The numbers from `4` on belong to the quadrilaterals. -/
theorem card_discCut {n : ℕ} {s : Finset (Fin n)} (h : s.card = 4) (k : Fin 7) :
    (_root_.NormalSurface.discCut s k).card = 2 ↔ 4 ≤ k.val := by
  obtain ⟨f, rfl⟩ := exists_orderEmbedding h
  rw [discCut_map, card_map]
  revert k
  decide

/-! ### Arcs at a corner and points on an edge -/

/-- The number of arcs at a corner depends only on the order of the vertices. -/
theorem cornerArcs_map {R : Type*} [AddCommMonoid R] (f : V ↪o W) (x : Finset W → R)
    (s F : Finset V) (u : V) :
    cornerArcs x (s.map f.toEmbedding) (F.map f.toEmbedding) (f u) =
      cornerArcs (fun P => x (P.map f.toEmbedding)) s F u := by
  have hu : ({f u} : Finset W) = ({u} : Finset V).map f.toEmbedding := by simp
  rw [cornerArcs, discTypes_map, sum_filter, sum_map, cornerArcs, sum_filter]
  refine sum_congr rfl fun P _ => ?_
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, hu, ← Finset.map_inter,
    ← Finset.map_sdiff, map_inj]

/-- The number of arcs at a corner is the one in the matching equations
`NormalSurfaces.SatisfiesMatching` of a gluing of tetrahedra. -/
theorem arcsAt_eq {n : ℕ} {x : Fin n × Fin 7 → ℕ} {v : Finset (Fin 4) → ℕ} {t : Fin n}
    (hx : ∀ k, x (t, k) = v (NormalSurfaces.discSide k)) {a b : Fin 4} (h : b ≠ a) :
    NormalSurfaces.arcsAt x t a b = cornerArcs v univ (univ.erase a) b := by
  have key : ∀ a b : Fin 4, ∀ h : b ≠ a, ({P ∈ discTypes univ | P ∩ univ.erase a = {b} ∨
      univ.erase a \ P = {b}} : Finset (Finset (Fin 4))) =
      cons {b} (image NormalSurfaces.discSide {k : Fin 7 | 4 ≤ k.val ∧
        (a ∈ NormalSurfaces.discSide k ↔ b ∈ NormalSurfaces.discSide k)})
        (by decide +revert +kernel) := by
    decide +kernel
  have hinj : Function.Injective NormalSurfaces.discSide := by decide
  have hb : ∀ b : Fin 4, NormalSurfaces.discSide (b.castLE (by norm_num)) = {b} := by decide
  simp only [cornerArcs, key a b h, sum_cons, sum_image hinj.injOn, NormalSurfaces.arcsAt, hx, hb]

/-- The number of arcs at a corner is the one in the matching conditions of
`NormalSurface.hakenCone`. -/
theorem arcCount_eq {n : ℕ} {R : Type*} [AddCommMonoid R] (K : AbstractSimplicialComplex (Fin n))
    (v : Finset (Fin n) → Finset (Fin n) → R) (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4})
    (F : Finset (Fin n)) (u : Fin n) :
    _root_.NormalSurface.arcCount K (fun i => v i.1 (_root_.NormalSurface.discCut i.1 i.2)) s F u =
      cornerArcs (v s) s F u := by
  rw [cornerArcs, ← image_discCut s.2.2, sum_filter,
    sum_image fun _ _ _ _ h => discCut_injective s.2.2 h]
  rfl

/-- With `∑ a ∈ P, 10 ^ a` discs of each type `P` the types that leave an arc at the corner `1` of
the face `{0, 1, 2}` can be read off: they are `{1}` and `{0, 2}`. -/
theorem cornerArcs_digits :
    cornerArcs (fun P : Finset (Fin 4) => ∑ a ∈ P, 10 ^ a.val) univ {0, 1, 2} 1 = 10 + 101 := by
  decide +kernel

/-- With the same numbers of discs: the types that meet the edge `{0, 1}` are `{0}`, `{1}`, `{0, 2}`
and `{0, 3}`. -/
theorem edgePoints_digits :
    edgePoints (fun P : Finset (Fin 4) => ∑ a ∈ P, 10 ^ a.val) univ {0, 1} =
      1 + 10 + 101 + 1001 := by
  decide +kernel

/-- The arcs at the corner `1` of the face `{0, 1, 2}` come from the triangles at `1` and from the
quadrilaterals that separate `1` and `3` from `0` and `2`. -/
theorem cornerArcs_example (x : Finset (Fin 4) → ℤ) :
    cornerArcs x univ {0, 1, 2} 1 = x {1} + x {0, 2} := by
  have h : {P ∈ discTypes (univ : Finset (Fin 4)) | P ∩ {0, 1, 2} = {1} ∨ {0, 1, 2} \ P = {1}} =
      {{1}, {0, 2}} := by decide
  rw [cornerArcs, h, sum_pair (by decide)]

/-- The edge `{0, 1}` is met by the triangles at its ends and by the quadrilaterals of the two types
that separate `0` from `1`. -/
theorem edgePoints_example (x : Finset (Fin 4) → ℤ) :
    edgePoints x univ {0, 1} = x {0} + x {1} + x {0, 2} + x {0, 3} := by
  have h : {P ∈ discTypes (univ : Finset (Fin 4)) | (P ∩ {0, 1}).card = 1} =
      {{0}, {1}, {0, 2}, {0, 3}} := by decide
  rw [edgePoints, h, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
    add_assoc, add_assoc]

/-- A disc leaves an arc at the corner `a` of `{a, b, c}` when `a` is on one side of it and `b` and
`c` are on the other. -/
theorem cut_iff {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (P : Finset V) :
    (P ∩ {a, b, c} = {a} ∨ {a, b, c} \ P = {a}) ↔
      (a ∈ P ∧ b ∉ P ∧ c ∉ P) ∨ (a ∉ P ∧ b ∈ P ∧ c ∈ P) := by
  simp only [Finset.ext_iff, mem_inter, mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro (h | h) <;>
    · have h1 := h a
      have h2 := h b
      have h3 := h c
      simp_all [eq_comm]
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine Or.inl fun x => ⟨?_, by rintro rfl; simp [h1]⟩
      rintro ⟨hx, rfl | rfl | rfl⟩ <;> simp_all
    · refine Or.inr fun x => ⟨?_, by rintro rfl; simp [h1]⟩
      rintro ⟨rfl | rfl | rfl, hx⟩ <;> simp_all

/-- One of the two ends of an edge is on the marked side of a disc when the disc separates them. -/
theorem card_inter_pair {a b : V} (hab : a ≠ b) (P : Finset V) :
    (P ∩ {a, b}).card = 1 ↔ (a ∈ P ∧ b ∉ P) ∨ (a ∉ P ∧ b ∈ P) := by
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;>
    simp [ha, hb, hab, inter_insert_of_mem, inter_insert_of_notMem]

/-- Each point on an edge of a face is an end of one arc in the face, and this arc is at one of the
ends of the edge. -/
theorem edgePoints_eq_add {R : Type*} [AddCommMonoid R] (x : Finset V → R) (s : Finset V)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    edgePoints x s {a, b} = cornerArcs x s {a, b, c} a + cornerArcs x s {a, b, c} b := by
  simp only [edgePoints, cornerArcs, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun P _ => ?_
  have hb : (P ∩ {a, b, c} = {b} ∨ {a, b, c} \ P = {b}) ↔
      (b ∈ P ∧ a ∉ P ∧ c ∉ P) ∨ (b ∉ P ∧ a ∈ P ∧ c ∈ P) := by
    rw [insert_comm]
    exact cut_iff hab.symm hbc P
  simp only [card_inter_pair hab, cut_iff hab hac, hb]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> by_cases hc : c ∈ P <;> simp [ha, hb, hc]

/-! ### The three conditions -/

/-- A vector satisfies the three conditions when it lies in the Haken cone of the complex and has at
most one quadrilateral type in each tetrahedron. -/
theorem satisfiesConditions_iff {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (v : Finset (Fin n) → Finset (Fin n) → ℤ) :
    SatisfiesConditions K.toPreAbstractSimplicialComplex v ↔
      (fun i => (v i.1 (_root_.NormalSurface.discCut i.1 i.2) : ℝ)) ∈
          _root_.NormalSurface.hakenCone K ∧
        ∀ s ∈ K, s.card = 4 → ∀ k l : Fin 7, 4 ≤ k.val → 4 ≤ l.val →
          v s (_root_.NormalSurface.discCut s k) ≠ 0 →
            v s (_root_.NormalSurface.discCut s l) ≠ 0 → k = l := by
  have harc : ∀ (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n)) (u : Fin n),
      _root_.NormalSurface.arcCount K
        (fun i => (v i.1 (_root_.NormalSurface.discCut i.1 i.2) : ℝ)) s F u =
          (cornerArcs (v s) s F u : ℤ) := fun s F u => by
    rw [arcCount_eq K (fun s P => (v s P : ℝ)) s F u]
    simp [cornerArcs]
  constructor
  · intro h
    refine ⟨⟨fun i => ?_, fun s t F hF hs ht u hu => ?_⟩, fun s hs h4 k l hk hl hk0 hl0 => ?_⟩
    · have h0 := h.nonneg i.1 i.1.2.1 i.1.2.2 _
        (image_discCut i.1.2.2 ▸ mem_image_of_mem _ (mem_univ i.2))
      dsimp only
      exact_mod_cast h0
    · rw [harc, harc]
      exact_mod_cast h.matching s s.2.1 s.2.2 t t.2.1 t.2.2 F hF hs ht u hu
    · exact discCut_injective h4 (h.quadrilateral s hs h4 _
        (image_discCut h4 ▸ mem_image_of_mem _ (mem_univ k)) _
        (image_discCut h4 ▸ mem_image_of_mem _ (mem_univ l))
        ((card_discCut h4 k).2 hk) ((card_discCut h4 l).2 hl) hk0 hl0)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun s hs h4 P hP => ?_, fun s hs h4 t ht h4' F hF hFs hFt u hu => ?_,
      fun s hs h4 P hP Q hQ hP2 hQ2 hP0 hQ0 => ?_⟩
    · rw [← image_discCut h4] at hP
      obtain ⟨k, -, rfl⟩ := mem_image.1 hP
      have h0 := h1 (⟨s, hs, h4⟩, k)
      dsimp only at h0
      exact_mod_cast h0
    · have h := h2 ⟨s, hs, h4⟩ ⟨t, ht, h4'⟩ F hF hFs hFt u hu
      rw [harc, harc] at h
      exact_mod_cast h
    · rw [← image_discCut h4] at hP hQ
      obtain ⟨k, -, rfl⟩ := mem_image.1 hP
      obtain ⟨l, -, rfl⟩ := mem_image.1 hQ
      rw [h3 s hs h4 k l ((card_discCut h4 k).1 hP2) ((card_discCut h4 l).1 hQ2) hP0 hQ0]

section Surface

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {S : Set X}
  (v : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℤ)

/-- The normal coordinates of every normal surface satisfy the three conditions. -/
theorem satisfiesConditions_coordinates (hS : _root_.NormalSurface.IsNormal T S)
    (hv : ∀ i, v i.1 (_root_.NormalSurface.discCut i.1 i.2) =
      _root_.NormalSurface.coordinates T S i) :
    SatisfiesConditions T.complex.toPreAbstractSimplicialComplex v := by
  rw [satisfiesConditions_iff]
  refine ⟨?_, fun s hs h4 k l hk hl hk0 hl0 => ?_⟩
  · simp_rw [hv]
    exact _root_.NormalSurface.NormalSanity.coordinates_mem_hakenCone hS
  · by_contra hkl
    have h := _root_.NormalSurface.NormalSanity.coordinates_eq_zero_or_of_ne T S ⟨s, hs, h4⟩ hk hl
      hkl
    rw [← hv, ← hv] at h
    tauto

/-- The normal coordinates of a normal surface give the number of its points on each edge of a
tetrahedron. -/
theorem ncard_inter_edge (hS : _root_.NormalSurface.IsNormal T S)
    (hv : ∀ i, v i.1 (_root_.NormalSurface.discCut i.1 i.2) =
      _root_.NormalSurface.coordinates T S i)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) {a b : Fin T.numVertices}
    (ha : a ∈ s.1) (hb : b ∈ s.1) (hab : a ≠ b) :
    ((S ∩ T.simplex {a, b}).ncard : ℤ) = edgePoints (v s) s {a, b} := by
  classical
  obtain ⟨hfin, htype⟩ := hS.2.2 s
  have hsub : T.simplex {a, b} ⊆ T.simplex s.1 :=
    TriangulationB.NormalSurfaceSanity.simplex_mono T (by simp [insert_subset_iff, ha, hb])
  have himage : connectedComponentIn (S ∩ T.simplex s.1) '' (S ∩ T.simplex {a, b}) =
      {δ | δ ∈ TriangulationB.pieces (S ∩ T.simplex s.1) ∧ (δ ∩ T.simplex {a, b}).Nonempty} := by
    ext δ
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx.1, hsub hx.2⟩, rfl⟩, x, mem_connectedComponentIn ⟨hx.1, hsub hx.2⟩, hx.2⟩
    · rintro ⟨⟨y, hy, rfl⟩, x, hx, hx'⟩
      exact ⟨x, ⟨(connectedComponentIn_subset _ _ hx).1, hx'⟩, (connectedComponentIn_eq hx).symm⟩
  have hinj : Set.InjOn (connectedComponentIn (S ∩ T.simplex s.1)) (S ∩ T.simplex {a, b}) := by
    intro x hx y hy hxy
    obtain ⟨k, hk⟩ := htype _ ⟨x, ⟨hx.1, hsub hx.2⟩, rfl⟩
    exact TriangulationB.NormalSurfaceSanity.inter_simplex_pair_subsingleton hk ha hb hab
      ⟨mem_connectedComponentIn ⟨hx.1, hsub hx.2⟩, hx.2⟩
      ⟨hxy ▸ mem_connectedComponentIn ⟨hy.1, hsub hy.2⟩, hy.2⟩
  have hcard : ∀ k, _root_.NormalSurface.coordinates T S (s, k) =
      card {δ ∈ hfin.toFinset | T.IsElementaryDisc s k δ} := fun k => by
    rw [_root_.NormalSurface.coordinates, TriangulationB.normalCoord, ← Set.ncard_coe_finset]
    congr 2
    ext δ
    simp
  rw [← hinj.ncard_image, himage, edgePoints, ← image_discCut s.2.2, sum_filter,
    sum_image fun _ _ _ _ h => discCut_injective s.2.2 h]
  have hset : {δ | δ ∈ TriangulationB.pieces (S ∩ T.simplex s.1) ∧
      (δ ∩ T.simplex {a, b}).Nonempty} =
        ({δ ∈ hfin.toFinset | (δ ∩ T.simplex {a, b}).Nonempty} : Finset (Set X)) := by
    ext δ
    simp
  simp only [hv (s, _), hcard]
  rw [hset, Set.ncard_coe_finset, card_filter]
  push_cast [card_filter]
  have hswap : ∀ k : Fin 7, (if (_root_.NormalSurface.discCut s.1 k ∩ {a, b}).card = 1 then
      ∑ δ ∈ hfin.toFinset, (if T.IsElementaryDisc s k δ then (1 : ℤ) else 0) else 0) =
        ∑ δ ∈ hfin.toFinset, if (_root_.NormalSurface.discCut s.1 k ∩ {a, b}).card = 1 ∧
          T.IsElementaryDisc s k δ then 1 else 0 := fun k => by
    split_ifs with h <;> simp [h]
  rw [sum_congr rfl fun k _ => hswap k, sum_comm]
  refine sum_congr rfl fun δ hδ => ?_
  obtain ⟨k, hk⟩ := htype δ (hfin.mem_toFinset.1 hδ)
  have hiff : (δ ∩ T.simplex {a, b}).Nonempty ↔
      (_root_.NormalSurface.discCut s.1 k ∩ {a, b}).card = 1 ∧ T.IsElementaryDisc s k δ := by
    rw [TriangulationB.NormalSurfaceSanity.inter_simplex_pair_nonempty_iff hk ha hb hab,
      card_inter_pair hab]
    tauto
  rw [sum_eq_single k (fun l _ hl => if_neg fun h =>
    hl (TriangulationB.NormalSurfaceSanity.eq_of_isElementaryDisc h.2 hk))
    fun h => absurd (mem_univ k) h]
  simp only [hiff]

end Surface

/-- The disc numbers of the surface that separates the vertices in `A` from the other vertices: one
disc in each tetrahedron that has vertices of both kinds. For one vertex it is the vertex link. -/
def separating (A s P : Finset V) : ℤ :=
  if P = s ∩ A ∨ P = s \ A then 1 else 0

/-- A separating surface has one arc at a corner of a face when it separates this corner from the
other two, and otherwise none. -/
theorem cornerArcs_separating (A : Finset V) {s F : Finset V} (h4 : s.card = 4) (hF : F ⊆ s)
    (h3 : F.card = 3) {u : V} (hu : u ∈ F) :
    cornerArcs (separating A s) s F u = if F ∩ A = {u} ∨ F \ A = {u} then 1 else 0 := by
  obtain ⟨f, rfl⟩ := exists_orderEmbedding h4
  obtain ⟨G, -, rfl⟩ := subset_map_iff.1 hF
  obtain ⟨i, hi, rfl⟩ := mem_map.1 hu
  obtain ⟨B, -, hB⟩ := subset_map_iff.1 (inter_subset_left : univ.map f.toEmbedding ∩ A ⊆ _)
  have key : ∀ B G : Finset (Fin 4), G.card = 3 → ∀ i ∈ G,
      cornerArcs (fun P => if P = B ∨ P = univ \ B then (1 : ℤ) else 0) univ G i =
        if G ∩ B = {i} ∨ G \ B = {i} then 1 else 0 := by
    decide +kernel
  have hGA : G.map f.toEmbedding ∩ A = (G ∩ B).map f.toEmbedding := by
    rw [Finset.map_inter, ← hB, ← inter_assoc, inter_eq_left.2 hF]
  have hGA' : G.map f.toEmbedding \ A = (G \ B).map f.toEmbedding := by
    rw [← sdiff_inter_self_left, hGA, ← Finset.map_sdiff, sdiff_inter_self_left]
  have hs : univ.map f.toEmbedding \ A = (univ \ B).map f.toEmbedding := by
    rw [Finset.map_sdiff, ← hB, sdiff_inter_self_left]
  have hu' : ({f i} : Finset V) = ({i} : Finset (Fin 4)).map f.toEmbedding := by simp
  simp only [RelEmbedding.coe_toEmbedding, cornerArcs_map, separating, hB, hs, map_inj, hGA, hGA',
    hu']
  exact key B G (by simpa using h3) i hi

/-- The coordinates of every separating surface satisfy the conditions, among them those of every
vertex link. -/
theorem satisfiesConditions_separating (K : PreAbstractSimplicialComplex V) (A : Finset V) :
    SatisfiesConditions K (separating A) := by
  refine ⟨fun s _ _ P _ => ?_, fun s _ hs t _ ht F hF hFs hFt u hu => ?_,
    fun s _ hs P hP Q hQ hPc hQc hP0 hQ0 => ?_⟩
  · unfold separating
    split_ifs <;> simp
  · rw [cornerArcs_separating A hs hFs hF hu, cornerArcs_separating A ht hFt hF hu]
  · have h : ∀ R, separating A s R ≠ 0 → R = s ∩ A ∨ R = s \ A := fun R hR => by
      unfold separating at hR
      split_ifs at hR with h
      · exact h
      · exact absurd rfl hR
    have h2 : ∀ R ∈ discTypes s, R.card = 2 → s \ R ∉ discTypes s := fun R hR hR2 =>
      (mem_discTypes_iff_sdiff hs (mem_powerset.1 (mem_filter.1 hR).1)
        (card_pos.1 (by omega)) (by rintro rfl; omega)).1 hR
    rcases h P hP0 with hPA | hPA <;> rcases h Q hQ0 with hQA | hQA
    · rw [hPA, hQA]
    · exact absurd (by rwa [hPA, sdiff_inter_self_left, ← hQA]) (h2 P hP hPc)
    · exact absurd (by rwa [hQA, sdiff_inter_self_left, ← hPA]) (h2 Q hQ hQc)
    · rw [hPA, hQA]

/-- Two quadrilaterals of different types in one tetrahedron are not allowed. -/
theorem not_satisfiesConditions_twoQuadrilaterals :
    ¬ SatisfiesConditions (⊤ : PreAbstractSimplicialComplex (Fin 4))
      fun _ P => if P = {0, 1} ∨ P = {0, 2} then 1 else 0 := fun h => by
  have := h.quadrilateral univ (by exact univ_nonempty) (by decide) {0, 1} (by decide) {0, 2}
    (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

/-- One triangle in one tetrahedron alone does not match when a second tetrahedron shares a face at
that corner. -/
theorem not_satisfiesConditions_triangle :
    ¬ SatisfiesConditions (⊤ : PreAbstractSimplicialComplex (Fin 5))
      fun s P => if s = {0, 1, 2, 3} ∧ P = {0} then 1 else 0 := fun h => by
  have := h.matching {0, 1, 2, 3} (by exact insert_nonempty ..) (by decide) {0, 1, 2, 4}
    (by exact insert_nonempty ..) (by decide) {0, 1, 2} (by decide) (by decide) (by decide) 0
    (by decide)
  revert this
  decide +kernel

/-- A negative number of discs of one type is not allowed. -/
theorem not_satisfiesConditions_neg :
    ¬ SatisfiesConditions (⊤ : PreAbstractSimplicialComplex (Fin 4))
      fun _ P => if P = {0} then -1 else 0 := fun h => by
  have := h.nonneg univ (by exact univ_nonempty) (by decide) {0} (by decide)
  revert this
  decide

/-! ### Points on the edges -/

/-- In a pseudomanifold all tetrahedra at an edge give it the same number of points, for a vector
that satisfies the three conditions. -/
theorem edgePoints_eq {K : PreAbstractSimplicialComplex V} (hK : Export.IsPseudomanifold K)
    {v : Finset V → Finset V → ℤ} (hv : SatisfiesConditions K v) {e s t : Finset V}
    (he : e.card = 2) (hs : s ∈ K) (hs4 : s.card = 4) (hes : e ⊆ s) (ht : t ∈ K) (ht4 : t.card = 4)
    (het : e ⊆ t) : edgePoints (v s) s e = edgePoints (v t) t e := by
  have heK : e ∈ K.faces :=
    (K.isRelLowerSet_faces hs).2 hes (card_pos.1 (by omega))
  have key : ∀ a b, Relation.EqvGen (Export.IsAdjacentAt K e) a b →
      edgePoints (v a) a e = edgePoints (v b) b e := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨ha, ha4, hb, hb4, F, hF, heF, hFa, hFb⟩ := h
      obtain ⟨c, hc, rfl⟩ : ∃ c ∉ e, insert c e = F := by
        obtain ⟨c, hc⟩ : ∃ c, F \ e = {c} := card_eq_one.1 (by rw [card_sdiff_of_subset heF]; omega)
        refine ⟨c, fun h => ?_, ?_⟩
        · have : c ∈ F \ e := by simp [hc]
          exact (mem_sdiff.1 this).2 h
        · rw [← singleton_union, ← hc, sdiff_union_of_subset heF]
      obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 he
      simp only [mem_insert, mem_singleton, not_or] at hc
      have hins : insert c ({p, q} : Finset V) = {p, q, c} := by
        ext x; simp only [mem_insert, mem_singleton]; tauto
      rw [hins] at hF hFa hFb
      rw [edgePoints_eq_add _ _ hpq (Ne.symm hc.1) (Ne.symm hc.2),
        edgePoints_eq_add _ _ hpq (Ne.symm hc.1) (Ne.symm hc.2),
        hv.matching a ha ha4 b hb hb4 _ hF hFa hFb p (by simp),
        hv.matching a ha ha4 b hb hb4 _ hF hFa hFb q (by simp)]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact key s t (hK.connected_at_edge e heK he s hs hs4 hes t ht ht4 het)

/-- A surface that separates the vertices in `A` from the others meets an edge in one point or in
none, as the edge has one end in `A` or not. -/
theorem edgePoints_separating (A : Finset V) {s : Finset V} (hs : s.card = 4) {a b : V}
    (hab : a ≠ b) (hsub : {a, b} ⊆ s) :
    edgePoints (separating A s) s {a, b} = if a ∈ A ↔ b ∈ A then 0 else 1 := by
  obtain ⟨c, hc⟩ : ∃ c, c ∈ s \ {a, b} :=
    card_pos.1 (by rw [card_sdiff_of_subset hsub, card_pair hab]; omega)
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hc
  rw [insert_subset_iff, singleton_subset_iff] at hsub
  have hF : ({a, b, c} : Finset V) ⊆ s := by simp [insert_subset_iff, hsub, hc.1]
  have h3 : ({a, b, c} : Finset V).card = 3 := by
    rw [card_eq_three]
    exact ⟨a, b, c, hab, Ne.symm hc.2.1, Ne.symm hc.2.2, rfl⟩
  rw [edgePoints_eq_add _ _ hab (Ne.symm hc.2.1) (Ne.symm hc.2.2),
    cornerArcs_separating A hs hF h3 (by simp), cornerArcs_separating A hs hF h3 (by simp)]
  have hb' : ({a, b, c} ∩ A = {b} ∨ {a, b, c} \ A = {b}) ↔
      (b ∈ A ∧ a ∉ A ∧ c ∉ A) ∨ (b ∉ A ∧ a ∈ A ∧ c ∈ A) := by
    rw [insert_comm, inter_comm]
    exact cut_iff hab.symm (Ne.symm hc.2.2) A
  have ha' := cut_iff hab (Ne.symm hc.2.1) A
  rw [inter_comm] at ha'
  simp only [ha', hb']
  by_cases h1 : a ∈ A <;> by_cases h2 : b ∈ A <;> by_cases h3 : c ∈ A <;> simp [h1, h2, h3]

/-! ### Edge weights -/

/-- At an edge that is not on the boundary there are as many triangles as tetrahedra. -/
theorem ncard_triangles_eq {K : PreAbstractSimplicialComplex V} (hfin : K.faces.Finite)
    {e : Finset V} (he : e.card = 2) (h2 : ∀ F ∈ K.faces, F.card = 3 → e ⊆ F →
      {t | t ∈ K.faces ∧ t.card = 4 ∧ F ⊆ t}.ncard = 2) :
    {F ∈ K.faces | F.card = 3 ∧ e ⊆ F}.ncard = {t ∈ K.faces | t.card = 4 ∧ e ⊆ t}.ncard := by
  classical
  have hR : {F ∈ K.faces | F.card = 3 ∧ e ⊆ F}.Finite := hfin.subset fun _ h => h.1
  have hT : {t ∈ K.faces | t.card = 4 ∧ e ⊆ t}.Finite := hfin.subset fun _ h => h.1
  rw [Set.ncard_eq_toFinset_card _ hR, Set.ncard_eq_toFinset_card _ hT]
  refine Nat.eq_of_mul_eq_mul_right two_pos (card_mul_eq_card_mul (fun F t => F ⊆ t)
    (fun F hF => ?_) fun t ht => ?_)
  · obtain ⟨hF, h3, heF⟩ := hR.mem_toFinset.1 hF
    rw [← h2 F hF h3 heF, ← Set.ncard_coe_finset]
    congr 1
    ext t
    simp only [bipartiteAbove, coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, heF.trans h.2.2⟩, h.2.2⟩⟩
  · obtain ⟨ht, h4, het⟩ := hT.mem_toFinset.1 ht
    have h : (t \ e).card = 2 := by rw [card_sdiff_of_subset het]; omega
    rw [← h, ← card_image_of_injOn (f := fun x => insert x e) fun x hx y hy hxy => ?_]
    · congr 1
      ext F
      simp only [bipartiteBelow, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_image,
        mem_sdiff]
      constructor
      · rintro ⟨⟨-, h3, heF⟩, hFt⟩
        obtain ⟨x, hx⟩ : ∃ x, F \ e = {x} := card_eq_one.1 (by rw [card_sdiff_of_subset heF]; omega)
        have hxF : x ∈ F \ e := hx ▸ mem_singleton_self x
        exact ⟨x, ⟨hFt (mem_sdiff.1 hxF).1, (mem_sdiff.1 hxF).2⟩, by
          rw [← singleton_union, ← hx, sdiff_union_of_subset heF]⟩
      · rintro ⟨x, ⟨hxt, hxe⟩, rfl⟩
        have hsub : insert x e ⊆ t := insert_subset hxt het
        exact ⟨⟨(K.isRelLowerSet_faces ht).2 hsub (insert_nonempty _ _), by
          rw [card_insert_of_notMem hxe, he], subset_insert _ _⟩, hsub⟩
    · have hx' := (mem_sdiff.1 (mem_coe.1 hx)).2
      have h : insert x e = insert y e := hxy
      exact (mem_insert.1 (h ▸ mem_insert_self x e)).resolve_right hx'

/-- If all tetrahedra at an edge that is not on the boundary give it the same number of points, then
this is its weight. -/
theorem edgeWeight_eq_of_forall {K : PreAbstractSimplicialComplex V} (hfin : K.faces.Finite)
    {v : Finset V → Finset V → ℤ} {e s : Finset V} (he : e.card = 2)
    (h2 : ∀ F ∈ K.faces, F.card = 3 → e ⊆ F → {t | t ∈ K.faces ∧ t.card = 4 ∧ F ⊆ t}.ncard = 2)
    (hs : s ∈ K) (h4 : s.card = 4) (hes : e ⊆ s) {m : ℤ}
    (hm : ∀ t ∈ K, t.card = 4 → e ⊆ t → edgePoints (v t) t e = m) : edgeWeight K v e = m := by
  have hT : {t ∈ K.faces | t.card = 4 ∧ e ⊆ t}.Finite := hfin.subset fun _ h => h.1
  have h0 : {t ∈ K.faces | t.card = 4 ∧ e ⊆ t}.ncard ≠ 0 :=
    ((Set.ncard_pos hT).2 ⟨s, hs, h4, hes⟩).ne'
  have hsum : ∑ t ∈ hT.toFinset, edgePoints (v t) t e = hT.toFinset.card • m :=
    sum_eq_card_nsmul fun t ht => by
      obtain ⟨ht, ht4, het⟩ := hT.mem_toFinset.1 ht
      exact hm t ht ht4 het
  rw [edgeWeight, ncard_triangles_eq hfin he h2, finsum_mem_eq_finite_toFinset_sum _ hT, hsum,
    ← Set.ncard_eq_toFinset_card _ hT, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h0)]

/-- In a pseudomanifold each tetrahedron at an edge that is not on the boundary gives its weight. -/
theorem edgeWeight_eq {K : PreAbstractSimplicialComplex V} (hK : Export.IsPseudomanifold K)
    {v : Finset V → Finset V → ℤ} (hv : SatisfiesConditions K v) {e s : Finset V}
    (he : e.card = 2) (h2 : ∀ F ∈ K.faces, F.card = 3 → e ⊆ F →
      {t | t ∈ K.faces ∧ t.card = 4 ∧ F ⊆ t}.ncard = 2)
    (hs : s ∈ K) (h4 : s.card = 4) (hes : e ⊆ s) : edgeWeight K v e = edgePoints (v s) s e :=
  edgeWeight_eq_of_forall hK.finite_faces he h2 hs h4 hes fun _ ht ht4 het =>
    edgePoints_eq hK hv he ht ht4 het hs h4 hes

/-- **The weight of a normal surface.**  The weight of an edge that is not on the boundary is the
number of points in which it meets the normal surface with the given coordinates. -/
theorem edgeWeight_coordinates {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {S : Set X}
    (v : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℤ)
    (hS : _root_.NormalSurface.IsNormal T S)
    (hv : ∀ i, v i.1 (_root_.NormalSurface.discCut i.1 i.2) =
      _root_.NormalSurface.coordinates T S i)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex) (h4 : s.card = 4)
    {a b : Fin T.numVertices} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (h2 : ∀ F ∈ T.complex.faces, F.card = 3 → {a, b} ⊆ F →
      {t | t ∈ T.complex.faces ∧ t.card = 4 ∧ F ⊆ t}.ncard = 2) :
    edgeWeight T.complex.toPreAbstractSimplicialComplex v {a, b} =
      (S ∩ T.simplex {a, b}).ncard := by
  refine (edgeWeight_eq_of_forall (Set.toFinite _) (card_pair hab) h2 hs h4
    (by simp [insert_subset_iff, ha, hb]) (m := (S ∩ T.simplex {a, b}).ncard)
    fun t ht ht4 hsub => ?_).trans (Int.cast_natCast _)
  rw [insert_subset_iff, singleton_subset_iff] at hsub
  exact (ncard_inter_edge T v hS hv ⟨t, ht, ht4⟩ hsub.1 hsub.2 hab).symm

/-- The link of the vertex `0` in the boundary of a simplex of dimension four meets the edges at `0`
in one point. -/
theorem edgeWeight_example (e : Finset (Fin 5)) (he : e.card = 2) :
    edgeWeight (⊤ : PreAbstractSimplicialComplex (Fin 5)) (fun _ P => if P = {0} then 1 else 0) e =
      if 0 ∈ e then 1 else 0 := by
  have h2 : ∀ F : Finset (Fin 5), F.card = 3 →
      ({t ∈ (univ : Finset (Fin 5)).powerset | t.card = 4 ∧ F ⊆ t} : Finset _).card = 2 := by
    decide +kernel
  obtain ⟨s, h4, hes⟩ := (by decide +kernel : ∀ e : Finset (Fin 5), e.card = 2 →
    ∃ s : Finset (Fin 5), s.card = 4 ∧ e ⊆ s) e he
  refine (edgeWeight_eq_of_forall (Set.toFinite _) he (fun F _ h3 _ => ?_)
    (card_pos.1 (by omega) : s.Nonempty) h4 hes (m := if 0 ∈ e then 1 else 0)
    fun t _ ht4 het => ?_).trans (by split_ifs <;> simp)
  · rw [← h2 F h3, ← Set.ncard_coe_finset]
    congr 1
    ext t
    simp only [coe_filter, mem_powerset, subset_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨card_pos.1 (by omega), h⟩⟩
  · exact (by decide +kernel : ∀ e t : Finset (Fin 5), e.card = 2 → t.card = 4 → e ⊆ t →
      edgePoints (fun P : Finset (Fin 5) => if P = {0} then (1 : ℤ) else 0) t e =
        if 0 ∈ e then 1 else 0) e t he ht4 het

/-- On the boundary there are more triangles than tetrahedra at an edge, and the quotient is not the
number of points: a single tetrahedron has two triangles at each edge. -/
theorem edgeWeight_boundary :
    edgeWeight (⊤ : PreAbstractSimplicialComplex (Fin 4)) (fun _ P => if P = {0} then 1 else 0)
      {0, 1} = 1 / 2 := by
  have h1 : {t ∈ (⊤ : PreAbstractSimplicialComplex (Fin 4)).faces | t.card = 4 ∧ {0, 1} ⊆ t} =
      {univ} := by
    ext t
    exact ⟨fun h => (by decide : ∀ t : Finset (Fin 4), t.card = 4 → t = univ) t h.2.1, fun h =>
      h ▸ ⟨univ_nonempty, rfl, subset_univ _⟩⟩
  have h2 : {F ∈ (⊤ : PreAbstractSimplicialComplex (Fin 4)).faces | F.card = 3 ∧ {0, 1} ⊆ F} =
      (({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) := by
    ext F
    have := (by decide : ∀ F : Finset (Fin 4), F.card = 3 ∧ {0, 1} ⊆ F ↔
      F ∈ ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4)))) F
    exact ⟨fun h => this.1 h.2, fun h => ⟨card_pos.1 (by have := (this.2 h).1; omega), this.2 h⟩⟩
  rw [edgeWeight, h1, h2, finsum_mem_singleton, Set.ncard_coe_finset,
    (by decide +kernel : edgePoints (fun P : Finset (Fin 4) => if P = {0} then (1 : ℤ) else 0) univ
      {0, 1} = 1), (by decide : card ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))) = 2)]
  norm_num

end Published2.NormalSurfaceTest
