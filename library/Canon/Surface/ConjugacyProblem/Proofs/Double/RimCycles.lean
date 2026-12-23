/-
The rim of a listed surface consists of cycles.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryDegree
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.CyclicOrder
import Canon.Surface.ConjugacyProblem.Proofs.Double.Factor
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.ListComplex
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.SurfaceComplex

/-!
# The cycles of the rim

For a list of simplices whose space is a surface the rim edges of the program are the boundary
edges of the triangles, two of them at each of their vertices, so they form disjoint cycles.

* `isSurface_topFaces`, `isRimPair_iff`: the triangles and the rim edges.
* `exists_checksCycles`: the cycles that a certificate lists.

This file contains lemmas and auxiliary definitions only.
-/

open AbstractSimplicialComplex Manifold3 Canon Canon.TriangleSurface Finset

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)}

theorem mem_faceOfList {m : List ℕ} {i : Fin (c.1 + 1)} :
    i ∈ faceOfList c m ↔ (i : ℕ) ∈ m := by
  simp [faceOfList, mem_faceLabels, Nat.lt_succ_iff.1 i.2]

theorem length_faceLabels (m : List ℕ) : (faceLabels c m).length = (faceOfList c m).card := by
  have hnd : (faceLabels c m).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [List.mem_toFinset, Finset.mem_map, mem_faceOfList, Fin.valEmbedding_apply]
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨hle, hxm⟩ := mem_faceLabels.1 hx
    exact ⟨⟨x, Nat.lt_succ_of_le hle⟩, hxm, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact mem_faceLabels.2 ⟨Nat.lt_succ_iff.1 i.2, hi⟩

theorem faceLabels_eq_iff {m m' : List ℕ} :
    faceLabels c m = faceLabels c m' ↔ faceOfList c m = faceOfList c m' := by
  refine ⟨fun h => by unfold faceOfList; rw [h], fun h => List.filter_congr fun x hx => ?_⟩
  have := Finset.ext_iff.1 h ⟨x, List.mem_range.1 hx⟩
  exact Bool.eq_iff_iff.2 (by simpa [mem_faceOfList, hasLabel] using this)

theorem map_faceOfList_mem {m : List ℕ} (hm : m ∈ c.2) (hne : (faceOfList c m).Nonempty) :
    (faceOfList c m).map unitVertex ∈ (listComplex c).faces :=
  (mem_faces_listComplex c).2 ⟨hne, m, hm, fun _ hi => mem_faceOfList.1 hi⟩

theorem isTriangleAt_iff {a b : ℕ} {m : List ℕ} : isTriangleAt c a b m = true ↔
    (faceLabels c m).length = 3 ∧ (a ≤ c.1 ∧ a ∈ m) ∧ b ≤ c.1 ∧ b ∈ m := by
  simp [isTriangleAt, hasLabel, mem_faceLabels, and_assoc]

variable (hM : TopManifold.IsTopologicalManifold 2 (tetrahedraSpace c))

include hM in
/-- The space of the complex is a surface. -/
theorem isTopologicalManifold_space_listComplex :
    TopManifold.IsTopologicalManifold 2 (listComplex c).space := by
  rw [space_listComplex]
  exact hM

include hM in
/-- The triangles of a listed surface form a surface. -/
theorem isSurface_topFaces :
    IsSurface (topFaces (finite_faces_listComplex c) 2) where
  card_eq _ ht := ((mem_topFaces _).1 ht).2
  degree_le _ he := degree_le_two _ (isTopologicalManifold_space_listComplex hM) subset_rfl he
  star_connected _ s hs hvs t ht hvt :=
    Relation.ReflTransGen.mono (fun _ _ h =>
      ⟨(Finset.mem_filter.1 h.1).1, (Finset.mem_filter.1 h.2.1).1, h.2.2.imp fun _ he =>
        ⟨mem_edges.2 ⟨(mem_edges.1 he.1).1, (mem_edges.1 he.1).2.imp fun _ ht =>
          ⟨(Finset.mem_filter.1 ht.1).1, ht.2⟩⟩, he.2⟩⟩) s t
      (reflTransGen_adj_star (finite_faces_listComplex c)
        (isTopologicalManifold_space_listComplex hM) hs hvs ht hvt)

include hM in
/-- The triangles are the listed simplices with three labels. -/
theorem mem_topFaces_listComplex {u : Finset (Fin (c.1 + 1) → ℝ)} :
    u ∈ topFaces (finite_faces_listComplex c) 2 ↔
      ∃ m ∈ c.2, (faceLabels c m).length = 3 ∧ (faceOfList c m).map unitVertex = u := by
  rw [mem_topFaces]
  constructor
  · rintro ⟨hu, h3⟩
    obtain ⟨t, rfl⟩ := exists_map_eq_of_mem_faces c hu
    obtain ⟨hne, m, hm, htm⟩ := (mem_faces_listComplex c).1 hu
    have hsub : t ⊆ faceOfList c m := fun i hi => mem_faceOfList.2 (htm i hi)
    have hle := card_le_three (isTopologicalManifold_space_listComplex hM)
      (map_faceOfList_mem hm (hne.mono hsub))
    rw [Finset.card_map] at hle h3
    obtain rfl := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨m, hm, by rw [length_faceLabels, h3], rfl⟩
  · rintro ⟨m, hm, h3, rfl⟩
    rw [length_faceLabels] at h3
    exact ⟨map_faceOfList_mem hm (Finset.card_pos.1 (by omega)), by rw [Finset.card_map, h3]⟩

include hM in
/-- The rim edges are the boundary edges of the triangles. -/
theorem isRimPair_iff {a b : ℕ} : isRimPair c a b = true ↔
    ∃ i j : Fin (c.1 + 1), (i : ℕ) = a ∧ (j : ℕ) = b ∧
      ({unitVertex i, unitVertex j} : Finset (Fin (c.1 + 1) → ℝ)) ∈
        boundary (topFaces (finite_faces_listComplex c) 2) := by
  classical
  simp only [isRimPair, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, ← Bool.not_eq_true,
    isTriangleAt_iff]
  have hT := @mem_topFaces_listComplex c hM
  have hsub : ∀ (i j : Fin (c.1 + 1)) (m : List ℕ),
      ({unitVertex i, unitVertex j} : Finset (Fin (c.1 + 1) → ℝ)) ⊆
        (faceOfList c m).map unitVertex ↔ (i : ℕ) ∈ m ∧ (j : ℕ) ∈ m := fun i j m => by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_map',
      mem_faceOfList]
  constructor
  · rintro ⟨⟨hab, m, hm, h3, ⟨ha, ham⟩, hb, hbm⟩, huniq⟩
    let i : Fin (c.1 + 1) := ⟨a, Nat.lt_succ_of_le ha⟩
    let j : Fin (c.1 + 1) := ⟨b, Nat.lt_succ_of_le hb⟩
    refine ⟨i, j, rfl, rfl, Finset.mem_filter.2 ⟨mem_edges.2 ⟨Finset.card_pair fun h => hab ?_, _,
      hT.2 ⟨m, hm, h3, rfl⟩, (hsub i j m).2 ⟨ham, hbm⟩⟩, ?_⟩⟩
    · simpa [i, j, Fin.ext_iff] using unitVertex.injective h
    · refine Finset.card_eq_one.2 ⟨(faceOfList c m).map unitVertex, ?_⟩
      refine Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨hT.2 ⟨m, hm, h3, rfl⟩, (hsub i j m).2 ⟨ham, hbm⟩⟩, fun t ht => ?_⟩
      obtain ⟨ht, hsubt⟩ := Finset.mem_filter.1 ht
      obtain ⟨m', hm', h3', rfl⟩ := hT.1 ht
      obtain ⟨ham', hbm'⟩ := (hsub i j m').1 hsubt
      rcases huniq m' hm' m hm with h | h
      · exact absurd ⟨⟨h3', ⟨ha, ham'⟩, hb, hbm'⟩, h3, ⟨ha, ham⟩, hb, hbm⟩ h
      · rw [faceLabels_eq_iff.1 h]
  · rintro ⟨i, j, rfl, rfl, he⟩
    obtain ⟨hedge, hdeg⟩ := Finset.mem_filter.1 he
    obtain ⟨h2, t, ht, hsubt⟩ := mem_edges.1 hedge
    obtain ⟨m, hm, h3, rfl⟩ := hT.1 ht
    obtain ⟨him, hjm⟩ := (hsub i j m).1 hsubt
    refine ⟨⟨fun h => ?_, m, hm, h3, ⟨Nat.lt_succ_iff.1 i.2, him⟩, Nat.lt_succ_iff.1 j.2, hjm⟩,
      fun m hm m' hm' => ?_⟩
    · rw [Fin.ext h, Finset.pair_eq_singleton, Finset.card_singleton] at h2
      omega
    · refine or_iff_not_imp_left.2 fun hno => faceLabels_eq_iff.2
        (Finset.map_injective unitVertex ?_)
      obtain ⟨⟨a1, ⟨-, a2⟩, -, a3⟩, b1, ⟨-, b2⟩, -, b3⟩ := not_not.1 hno
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hdeg
      have key : ∀ m ∈ c.2, (faceLabels c m).length = 3 → (i : ℕ) ∈ m → (j : ℕ) ∈ m →
          (faceOfList c m).map unitVertex = u := fun m hm h3 him hjm =>
        Finset.mem_singleton.1 (hu ▸ Finset.mem_filter.2
          ⟨hT.2 ⟨m, hm, h3, rfl⟩, (hsub i j m).2 ⟨him, hjm⟩⟩)
      rw [key m hm a1 a2 a3, key m' hm' b1 b2 b3]

include hM in
/-- One component of the rim as a list of labels. -/
theorem exists_cycle {B : Finset (Finset (Fin (c.1 + 1) → ℝ))}
    (hB : B ⊆ boundary (topFaces (finite_faces_listComplex c) 2)) (hne : B.Nonempty)
    (hclosed : ∀ e ∈ boundary (topFaces (finite_faces_listComplex c) 2),
      ∀ v ∈ e, v ∈ vertices B → e ∈ B)
    (hconn : ∀ v ∈ vertices B, ∀ w ∈ vertices B, Relation.ReflTransGen (EdgeLinked B) v w) :
    ∃ l : List ℕ, 3 ≤ l.length ∧ l.Nodup ∧
      (∀ i < l.length, isRimPair c (l.getD i 0) (cycleNext l i) = true) ∧
      (∀ x ∈ l, ∃ i : Fin (c.1 + 1), (i : ℕ) = x ∧ unitVertex i ∈ vertices B) ∧
      ∀ a b : Fin (c.1 + 1), ({unitVertex a, unitVertex b} : Finset _) ∈ B → ∃ i < l.length,
        (l.getD i 0 = a ∧ cycleNext l i = b) ∨ (l.getD i 0 = b ∧ cycleNext l i = a) := by
  classical
  have hS := isSurface_topFaces hM
  have h2 : ∀ e ∈ B, e.card = 2 := fun e he => (mem_edges.1 (boundary_subset_edges (hB he))).1
  have hdeg : ∀ v ∈ vertices B, (B.filter (v ∈ ·)).card = 2 := fun v hv => by
    obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
    rw [← hS.card_boundary_eq_two (mem_vertices.2 ⟨e, hB he, hve⟩)]
    refine congrArg Finset.card (Finset.ext fun e' => ?_)
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hB h.1, h.2⟩, fun h => ⟨hclosed e' h.1 v h.2 hv, h.2⟩⟩
  obtain ⟨n, hn, _, p, hp, hedge, hvert⟩ := exists_cyclic_order hne h2 hdeg hconn
  have hlab : ∀ k, ∃ i : Fin (c.1 + 1), unitVertex i = p k := fun k => by
    obtain ⟨e, he, hpe⟩ := mem_vertices.1 ((hvert _).2 ⟨k, rfl⟩)
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges (hB he))
    obtain ⟨s, rfl⟩ := exists_map_eq_of_mem_faces c ((mem_topFaces _).1 ht).1
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 (het hpe)
    exact ⟨i, hi⟩
  choose q hq using hlab
  let l := List.ofFn fun k => (q k : ℕ)
  have hget : ∀ k : Fin n, l.getD k 0 = q k := fun k => by
    simp [l, List.getD_eq_getElem?_getD]
  have hnext : ∀ k : Fin n, cycleNext l k = q (k + 1) := fun k => by
    rw [← hget, cycleNext, List.length_ofFn, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    congr 1
    rcases eq_or_ne ((k : ℕ) + 1) n with h | h
    · simp [h]
    · simp [h, Nat.mod_eq_of_lt (show (k : ℕ) + 1 < n by omega)]
  refine ⟨l, by simp [l]; omega, List.nodup_ofFn.2 fun k k' h => hp ?_, fun i hi => ?_,
    fun x hx => ?_, fun a b he => ?_⟩
  · rw [← hq k, ← hq k', Fin.ext h]
  · simp only [l, List.length_ofFn] at hi
    rw [hget ⟨i, hi⟩, hnext ⟨i, hi⟩]
    refine (isRimPair_iff hM).2 ⟨_, _, rfl, rfl, hB ((hedge _).2 ⟨⟨i, hi⟩, ?_⟩)⟩
    rw [hq, hq]
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact ⟨q k, rfl, (hq k).symm ▸ (hvert _).2 ⟨k, rfl⟩⟩
  · obtain ⟨k, hk⟩ := (hedge _).1 he
    refine ⟨k, by simp [l], ?_⟩
    rw [hget, hnext]
    rw [← hq, ← hq] at hk
    have ha : unitVertex a ∈ ({unitVertex (q k), unitVertex (q (k + 1))} : Finset _) :=
      hk ▸ Finset.mem_insert_self _ _
    have hb : unitVertex b ∈ ({unitVertex (q k), unitVertex (q (k + 1))} : Finset _) :=
      hk ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hne : a ≠ b := fun h => by
      have := h2 _ he
      rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

include hM in
/-- **The cycles of the rim exist.** -/
theorem exists_checksCycles : ∃ Z : List (List ℕ), ∀ z : DoubleCert, z.2.2.1 = Z →
    checksCycles c z = true := by
  classical
  set B := boundary (topFaces (finite_faces_listComplex c) 2)
  let part : (Fin (c.1 + 1) → ℝ) → Finset (Finset (Fin (c.1 + 1) → ℝ)) := fun v =>
    B.filter fun e => ∃ w ∈ e, Relation.ReflTransGen (EdgeLinked B) v w
  let parts := (vertices B).image part
  have hpart : ∀ P ∈ parts, ∃ v ∈ vertices B, part v = P := fun P hP => Finset.mem_image.1 hP
  have hreach : ∀ {v w}, w ∈ vertices (part v) → Relation.ReflTransGen (EdgeLinked B) v w :=
    fun {v w} hw => by
      obtain ⟨e, he, hwe⟩ := mem_vertices.1 hw
      obtain ⟨he, w', hw', hr⟩ := Finset.mem_filter.1 he
      exact hr.tail ⟨e, he, hw', hwe⟩
  have hsymm : ∀ {v w}, Relation.ReflTransGen (EdgeLinked B) v w →
      Relation.ReflTransGen (EdgeLinked B) w v := fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head (h.imp fun e he => ⟨he.1, he.2.2, he.2.1⟩) ih
  have heq : ∀ {v w}, Relation.ReflTransGen (EdgeLinked B) v w → part v = part w := fun h =>
    Finset.filter_congr fun e _ => exists_congr fun u => and_congr_right fun _ =>
      ⟨fun h' => (hsymm h).trans h', fun h' => h.trans h'⟩
  have hlist : ∀ P ∈ parts, ∃ l : List ℕ, 3 ≤ l.length ∧ l.Nodup ∧
      (∀ i < l.length, isRimPair c (l.getD i 0) (cycleNext l i) = true) ∧
      (∀ x ∈ l, ∃ i : Fin (c.1 + 1), (i : ℕ) = x ∧ unitVertex i ∈ vertices P) ∧
      ∀ a b : Fin (c.1 + 1), ({unitVertex a, unitVertex b} : Finset _) ∈ P → ∃ i < l.length,
        (l.getD i 0 = a ∧ cycleNext l i = b) ∨ (l.getD i 0 = b ∧ cycleNext l i = a) := by
    intro P hP
    obtain ⟨v, hv, rfl⟩ := hpart P hP
    have hsub : part v ⊆ B := Finset.filter_subset _ _
    refine exists_cycle hM hsub ?_ (fun e he u hue hu =>
      Finset.mem_filter.2 ⟨he, u, hue, hreach hu⟩) fun u hu w hw => ?_
    · obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
      exact ⟨e, Finset.mem_filter.2 ⟨he, v, hve, .refl⟩⟩
    · have hr := (hsymm (hreach hu)).trans (hreach hw)
      have huv : Relation.ReflTransGen (EdgeLinked B) v u := hreach hu
      clear hw
      induction hr with
      | refl => exact .refl
      | @tail x y hx hxy ih =>
        obtain ⟨e, he, hxe, hye⟩ := hxy
        exact ih.tail ⟨e, Finset.mem_filter.2 ⟨he, x, hxe, huv.trans hx⟩, hxe, hye⟩
  choose! L hL using hlist
  refine ⟨parts.toList.map L, fun z hz => ?_⟩
  have hflat : (parts.toList.map L).flatten.Nodup := by
    refine List.nodup_flatten.2 ⟨fun l hl => ?_, List.pairwise_map.2 ?_⟩
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hl
      exact (hL P (Finset.mem_toList.1 hP)).2.1
    · refine (Finset.nodup_toList parts).pairwise_of_forall_ne fun P hP Q hQ hne x hx hx' => hne ?_
      rw [Finset.mem_toList] at hP hQ
      obtain ⟨i, hi, hiP⟩ := (hL P hP).2.2.2.1 x hx
      obtain ⟨j, hj, hjQ⟩ := (hL Q hQ).2.2.2.1 x hx'
      obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
      obtain ⟨v, -, rfl⟩ := hpart P hP
      obtain ⟨w, -, rfl⟩ := hpart Q hQ
      exact (heq (hreach hiP)).trans (heq (hreach hjQ)).symm
  simp only [checksCycles, hz, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true]
  refine ⟨⟨fun l hl => ?_, fun i hi j hj => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hl
    exact ⟨(hL P (Finset.mem_toList.1 hP)).1, (hL P (Finset.mem_toList.1 hP)).2.2.1⟩
  · by_contra hno
    simp only [not_or, not_not] at hno
    obtain ⟨hij, he⟩ := hno
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] at he
    exact hij (hflat.getElem_inj_iff.1 he)
  · simp only [rimPairs, List.mem_filter] at hp
    obtain ⟨i, j, hi, hj, he⟩ := (isRimPair_iff hM).1 hp.2
    have hv : unitVertex i ∈ vertices B := mem_vertices.2 ⟨_, he, Finset.mem_insert_self _ _⟩
    have hP : part (unitVertex i) ∈ parts := Finset.mem_image_of_mem part hv
    have heP : ({unitVertex i, unitVertex j} : Finset _) ∈ part (unitVertex i) :=
      Finset.mem_filter.2 ⟨he, _, Finset.mem_insert_self _ _, .refl⟩
    obtain ⟨k, hk, hor⟩ := (hL _ hP).2.2.2.2 i j heP
    refine ⟨_, List.mem_map_of_mem (Finset.mem_toList.2 hP), k, hk, ?_⟩
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl (Prod.ext (h1.trans hi) (h2.trans hj))
    · exact .inr (Prod.ext (h2.trans hi) (h1.trans hj))

end NormalSurfaces.Conjugacy
