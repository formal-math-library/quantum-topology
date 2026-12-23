import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Circles
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.FlagSign
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Trees
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Vertex

/-!
# The regions between the circles are connected

The middle level is the union of the regions of the tetrahedra and the circles of the triangles,
and of the regions of the vertices and the circles of the edges. Each region is connected, that
of a vertex as the tetrahedra at a vertex are joined through triangles, and a circle is in the
closure of the regions at its ends. So off some circles the level stays connected as long as the
other triangles, or edges, join all tetrahedra, or vertices.

## Main results

* `isPreconnected_lowerRegion`, `isPreconnected_upperRegion`;
* `lowerCircle_subset_closure_lowerRegion`, `upperCircle_subset_closure_upperRegion`;
* `isPreconnected_compl_lowerCircles`, `isPreconnected_compl_upperCircles`.
-/

noncomputable section

open Set Function Topology

namespace Canon.Kuperberg.TriangulationDiagram

open OrderedSimplicialComplex

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

theorem weights_three_pos_iff (q : box) : 0 < weights (3 / 4) q.1 3 ↔ 0 < q.1.2 := by
  rw [weights_three]
  constructor <;> intro h <;> linarith

theorem weights_one_lt_zero_iff (q : box) :
    weights (3 / 4) q.1 1 < weights (3 / 4) q.1 0 ↔ 0 < q.1.1 := by
  have ha := halfWidth_pos three_quarters_mem (mem_prod.1 q.2).2
  rw [weights_zero, weights_one]
  constructor <;> intro h <;> nlinarith

theorem weights_two_pos (q : box) : 0 < weights (3 / 4) q.1 2 := by
  rw [weights_two]
  linarith [(mem_prod.1 q.2).2.2]

theorem vertexAt_three_notMem_face (F : Flag T) :
    vertexAt F 3 ∉ (F.1.face (F.2 3)).vertices := by
  rw [Simplex.vertices_face]
  exact Finset.notMem_erase _ _

/-- A point of the middle level lies in the region of a tetrahedron exactly if none of its weights
is zero and they sit on that tetrahedron. -/
theorem surfacePoint_mem_lowerRegion_iff (F : Flag T) (q : box) (τ : T.Simplex 3) :
    surfacePoint F q ∈ lowerRegion τ ↔ 0 < q.1.2 ∧ F.1 = τ := by
  rw [← weights_three_pos_iff]
  constructor
  · intro h
    have hsub : τ.vertices ⊆ F.1.vertices := fun w hw => by
      rcases place_apply_cases F (weights (3 / 4) q.1) w with ⟨k, rfl, -⟩ | ⟨-, e⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · exact absurd e (h w hw).ne'
    have hτ : τ = F.1 := Simplex.eq_of_vertices_eq (Finset.eq_of_subset_of_card_le hsub
      (by rw [Simplex.card_vertices, Simplex.card_vertices]))
    refine ⟨?_, hτ.symm⟩
    have h3 := h (vertexAt F 3) (hτ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rwa [show (surfacePoint F q).1 = place F (weights (3 / 4) q.1) from rfl,
      place_vertexAt] at h3
  · rintro ⟨h, rfl⟩ w hw
    obtain ⟨k, rfl⟩ := exists_vertexAt_eq hw
    show 0 < place F (weights (3 / 4) q.1) (vertexAt F k)
    rw [place_vertexAt]
    exact h.trans_le (antitone_weights three_quarters_mem q.2 (Fin.le_last k))

/-- A point of the middle level lies in the region of a vertex exactly if its greatest weight is
greater than the others and sits at that vertex. -/
theorem surfacePoint_mem_upperRegion_iff (F : Flag T) (q : box) (v : V) :
    surfacePoint F q ∈ upperRegion v ↔ 0 < q.1.1 ∧ vertexAt F 0 = v := by
  have hmax : ∀ w, place F (weights (3 / 4) q.1) w ≤ weights (3 / 4) q.1 0 := fun w => by
    rcases place_apply_cases F (weights (3 / 4) q.1) w with ⟨k, rfl, e⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [antitone_weights three_quarters_mem q.2 (Fin.zero_le k),
      weights_nonneg three_quarters_mem q.2 0]
  rw [← weights_one_lt_zero_iff]
  constructor
  · intro h
    have h0 : vertexAt F 0 = v := by
      by_contra hne
      have := h _ hne
      rw [show (surfacePoint F q).1 = place F (weights (3 / 4) q.1) from rfl,
        place_vertexAt] at this
      exact absurd (hmax v) (not_le.2 this)
    refine ⟨?_, h0⟩
    have := h (vertexAt F 1) fun e => absurd (vertexAt_injective F (e.trans h0.symm)) (by decide)
    rwa [show (surfacePoint F q).1 = place F (weights (3 / 4) q.1) from rfl, ← h0,
      place_vertexAt, place_vertexAt] at this
  · rintro ⟨h, rfl⟩ w hw
    show place F (weights (3 / 4) q.1) w < place F (weights (3 / 4) q.1) (vertexAt F 0)
    rw [place_vertexAt]
    rcases place_apply_cases F (weights (3 / 4) q.1) w with ⟨k, rfl, e⟩ | ⟨-, e⟩ <;> rw [e]
    · refine lt_of_le_of_lt (antitone_weights three_quarters_mem q.2 ?_) h
      exact Fin.one_le_of_ne_zero fun hk => hw (by rw [hk])
    · exact lt_of_le_of_lt (weights_nonneg three_quarters_mem q.2 1) h

/-- A point of the middle level with last weight zero is on the circle of the triangle of the
three first vertices, and of no other. -/
theorem surfacePoint_mem_lowerCircle_iff (F : Flag T) (q : box) (s : T.Simplex 2) :
    surfacePoint F q ∈ lowerCircle s ↔ q.1.2 = 0 ∧ F.1.face (F.2 3) = s := by
  have hval : ∀ k, (surfacePoint F q).1 (vertexAt F k) = weights (3 / 4) q.1 k := fun k =>
    place_vertexAt F _ k
  constructor
  · intro h
    have hmem : ∀ k, k ≠ 3 → vertexAt F k ∈ s.vertices := fun k hk => by
      by_contra hk'
      have := h _ hk'
      rw [hval] at this
      exact ((weights_two_pos q).trans_le (antitone_weights three_quarters_mem q.2
        (show k ≤ 2 by omega))).ne' this
    have hs : F.1.face (F.2 3) = s := by
      refine Simplex.eq_of_vertices_eq (Finset.eq_of_subset_of_card_le (fun w hw => ?_)
        (by rw [Simplex.card_vertices, Simplex.card_vertices]))
      rw [Simplex.vertices_face, Finset.mem_erase] at hw
      obtain ⟨k, rfl⟩ := exists_vertexAt_eq hw.2
      exact hmem k fun e => hw.1 (by rw [e]; rfl)
    refine ⟨?_, hs⟩
    have h3 := h _ (hs ▸ vertexAt_three_notMem_face F)
    rw [hval, weights_three] at h3
    linarith
  · rintro ⟨h, rfl⟩ w hw
    rcases place_apply_cases F (weights (3 / 4) q.1) w with ⟨k, rfl, e⟩ | ⟨-, e⟩
    · rw [hval]
      rcases eq_or_ne k 3 with rfl | hk
      · rw [weights_three, h]; norm_num
      · refine absurd ?_ hw
        rw [Simplex.vertices_face]
        exact Finset.mem_erase.2 ⟨fun h' => hk (vertexAt_injective F h'),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · exact e

/-- A point of the middle level with two equal greatest weights is on the circle of the edge of
the two first vertices, and of no other. -/
theorem surfacePoint_mem_upperCircle_iff (F : Flag T) (q : box) (e : T.Simplex 1) :
    surfacePoint F q ∈ upperCircle e ↔
      q.1.1 = 0 ∧ e.vertices = {vertexAt F 0, vertexAt F 1} := by
  have ha := halfWidth_pos three_quarters_mem (mem_prod.1 q.2).2
  have hev : e.vertices = {e.1 0, e.1 1} := by
    ext w
    simp [Simplex.vertices, Fin.exists_fin_two, eq_comm]
  have hval : ∀ k, (surfacePoint F q).1 (vertexAt F k) = weights (3 / 4) q.1 k := fun k =>
    place_vertexAt F _ k
  constructor
  · rintro ⟨h0, h1⟩
    have hk : ∀ w, (surfacePoint F q).1 w = 3 / 8 → ∃ k, vertexAt F k = w ∧ (k = 0 ∨ k = 1) :=
      fun w hw => by
        rcases place_apply_cases F (weights (3 / 4) q.1) w with ⟨k, rfl, -⟩ | ⟨-, e'⟩
        · refine ⟨k, rfl, ?_⟩
          rw [hval] at hw
          fin_cases k
          · exact .inl rfl
          · exact .inr rfl
          · simp only [Fin.reduceFinMk, weights_two] at hw
            linarith [(mem_prod.1 q.2).2.1]
          · simp only [Fin.reduceFinMk, weights_three] at hw
            linarith [(mem_prod.1 q.2).2.2]
        · rw [show (surfacePoint F q).1 w = _ from e'] at hw
          norm_num at hw
    obtain ⟨i, hi, hi'⟩ := hk _ h0
    obtain ⟨j, hj, hj'⟩ := hk _ h1
    have hne : i ≠ j := fun h => absurd (e.injective (hi.symm.trans (h ▸ hj))) (by decide)
    have hw : weights (3 / 4) q.1 0 = 3 / 8 := by
      rcases hi' with rfl | rfl
      · rwa [← hi, hval] at h0
      · rcases hj' with rfl | rfl
        · rwa [← hj, hval] at h1
        · exact absurd rfl hne
    refine ⟨?_, ?_⟩
    · rw [weights_zero] at hw
      nlinarith
    · rw [hev, ← hi, ← hj]
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
        first | exact absurd rfl hne | rfl | exact Finset.pair_comm _ _
  · rintro ⟨h, hv⟩
    have hb : ∀ w ∈ e.vertices, (surfacePoint F q).1 w = 3 / 8 := fun w hw => by
      rw [hv, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> rw [hval] <;>
        simp only [weights_zero, weights_one, h] <;> ring
    exact ⟨hb _ (hev ▸ Finset.mem_insert_self _ _),
      hb _ (hev ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

/-- The middle level is covered by the regions of the tetrahedra and the circles of the
triangles. -/
theorem exists_mem_lowerRegion_or_lowerCircle (x : Surface T) :
    (∃ τ, x ∈ lowerRegion τ) ∨ ∃ s, x ∈ lowerCircle s := by
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  rcases (mem_prod.1 q.2).2.1.eq_or_lt with h | h
  · exact .inr ⟨_, (surfacePoint_mem_lowerCircle_iff F q _).2 ⟨h.symm, rfl⟩⟩
  · exact .inl ⟨_, (surfacePoint_mem_lowerRegion_iff F q _).2 ⟨h, rfl⟩⟩

/-- The regions of the tetrahedra miss the circles of the triangles. -/
theorem disjoint_lowerRegion_lowerCircle (τ : T.Simplex 3) (s : T.Simplex 2) :
    Disjoint (lowerRegion τ) (lowerCircle s) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  exact ((surfacePoint_mem_lowerRegion_iff F q τ).1 hx).1.ne'
    ((surfacePoint_mem_lowerCircle_iff F q s).1 hx').1

/-- The middle level is covered by the regions of the vertices and the circles of the edges. -/
theorem exists_mem_upperRegion_or_upperCircle (x : Surface T) :
    (∃ v, x ∈ upperRegion v) ∨ ∃ e, x ∈ upperCircle e := by
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  rcases (mem_prod.1 q.2).1.1.eq_or_lt with h | h
  · obtain ⟨e, he⟩ := exists_simplex (K := T.toOrderedSimplicialComplex)
      (s := {vertexAt F 0, vertexAt F 1}) ((T.isRelLowerSet_faces F.1.2.2).2
        (Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
        (Finset.insert_nonempty _ _))
      (Finset.card_pair ((vertexAt_injective F).ne (by decide)))
    exact .inr ⟨e, (surfacePoint_mem_upperCircle_iff F q e).2 ⟨h.symm, he⟩⟩
  · exact .inl ⟨_, (surfacePoint_mem_upperRegion_iff F q _).2 ⟨h, rfl⟩⟩

/-- The regions of the vertices miss the circles of the edges. -/
theorem disjoint_upperRegion_upperCircle (v : V) (e : T.Simplex 1) :
    Disjoint (upperRegion (T := T) v) (upperCircle e) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  exact ((surfacePoint_mem_upperRegion_iff F q v).1 hx).1.ne'
    ((surfacePoint_mem_upperCircle_iff F q e).1 hx').1

/-- Exchanging two places of equal weight does not move a point. -/
theorem surfacePoint_permute_swap (F : Flag T) {q : box} {i j : Fin 4}
    (h : weights (3 / 4) q.1 i = weights (3 / 4) q.1 j) :
    surfacePoint (permute F (Equiv.swap i j)) q = surfacePoint F q := by
  refine Subtype.ext ?_
  show place _ _ = place F _
  rw [place_permute, Equiv.symm_swap]
  congr 1
  funext k
  simp only [Function.comp_apply]
  rcases eq_or_ne k i with rfl | hi
  · rw [Equiv.swap_apply_left, h]
  rcases eq_or_ne k j with rfl | hj
  · rw [Equiv.swap_apply_right, h]
  · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The flag across a triangle places the points of that triangle alike. -/
theorem surfacePoint_across (F : Flag T) {q : box} (h : q.1.2 = 0) :
    surfacePoint (across F) q = surfacePoint F q :=
  Subtype.ext (place_across_of_eq_zero F (by rw [weights_three, h]; norm_num))

theorem isPreconnected_setOf_pos_snd : IsPreconnected {q : box | 0 < q.1.2} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image,
    show Subtype.val '' {q : box | 0 < q.1.2} = Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 by
      ext q
      simp only [mem_image, mem_prod]
      exact ⟨fun ⟨p, hp, hpq⟩ => hpq ▸ ⟨(mem_prod.1 p.2).1, hp, (mem_prod.1 p.2).2.2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨q, h1, h2.1.le, h2.2⟩, h2.1, rfl⟩⟩]
  exact isPreconnected_Icc.prod isPreconnected_Ioc

theorem isPreconnected_setOf_pos_fst : IsPreconnected {q : box | 0 < q.1.1} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image,
    show Subtype.val '' {q : box | 0 < q.1.1} = Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 by
      ext q
      simp only [mem_image, mem_prod]
      exact ⟨fun ⟨p, hp, hpq⟩ => hpq ▸ ⟨⟨hp, (mem_prod.1 p.2).1.2⟩, (mem_prod.1 p.2).2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨q, ⟨h1.1.le, h1.2⟩, h2⟩, h1.1, rfl⟩⟩]
  exact isPreconnected_Ioc.prod isPreconnected_Icc

/-- Each permutation of four places fixing the first is a product of exchanges of the second and
third and of the third and fourth. -/
theorem mem_of_apply_zero (p : Equiv.Perm (Fin 4)) (h : p 0 = 0) :
    p ∈ [1, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 1 2 * Equiv.swap 2 3,
      Equiv.swap 2 3 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2] := by
  revert p
  decide

/-- The regions of the tetrahedra are connected. -/
theorem isPreconnected_lowerRegion (τ : T.Simplex 3) : IsPreconnected (lowerRegion τ) := by
  let piece : Equiv.Perm (Fin 4) → Set (Surface T) := fun p =>
    surfacePoint (τ, p) '' {q : box | 0 < q.1.2}
  have heq : lowerRegion τ = ⋃ p, piece p := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨τ', p⟩, q, rfl⟩ := surjective_surfacePoint x
      obtain ⟨hq, hτ⟩ := (surfacePoint_mem_lowerRegion_iff _ q τ).1 hx
      simp only at hτ
      subst hτ
      exact mem_iUnion.2 ⟨p, q, hq, rfl⟩
    · rintro hx
      obtain ⟨p, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact (surfacePoint_mem_lowerRegion_iff (τ, p) q τ).2 ⟨hq, rfl⟩
  rw [heq]
  refine IsPreconnected.iUnion_of_reflTransGen
    (fun p => isPreconnected_setOf_pos_snd.image _ (continuous_surfacePoint _).continuousOn) ?_
  set R := fun i j => (piece i ∩ piece j).Nonempty
  have hsymm : ∀ {i j}, R i j → R j i := fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩
  have hstep : ∀ (i : Fin 3) p, R p (p * Equiv.swap i.castSucc i.succ) := by
    intro i p
    obtain ⟨q, hq, he⟩ : ∃ q : box, 0 < q.1.2 ∧
        weights (3 / 4) q.1 i.castSucc = weights (3 / 4) q.1 i.succ := by
      fin_cases i
      · exact ⟨⟨(0, 1), by simp [box]⟩, one_pos, by simp⟩
      · exact ⟨⟨(1, 1), by simp [box]⟩, one_pos, by
          show weights _ _ 1 = weights _ _ 2
          simp [halfWidth]⟩
      · exact ⟨⟨(0, 1), by simp [box]⟩, one_pos, by
          show weights _ _ 2 = weights _ _ 3
          simp only [weights_two, weights_three]
          norm_num⟩
    exact ⟨surfacePoint (τ, p) q, ⟨q, hq, rfl⟩, ⟨q, hq, surfacePoint_permute_swap (τ, p) he⟩⟩
  have key : ∀ h : Equiv.Perm (Fin 4), ∀ p, Relation.ReflTransGen R p (p * h) := fun h => by
    have hm : h ∈ Submonoid.closure
        (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hm using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact fun p => .single (hstep i p)
    | one => exact fun p => by rw [mul_one]
    | mul x y _ _ ihx ihy => exact fun p => mul_assoc p x y ▸ (ihx p).trans (ihy (p * x))
  intro i j
  simpa using key (i⁻¹ * j) i

/-- Every point of the circle of a triangle is in the closure of the regions of both tetrahedra
at the triangle. -/
theorem lowerCircle_subset_closure_lowerRegion (s : T.Simplex 2) (ε : ℤˣ) :
    lowerCircle s ⊆ closure (lowerRegion (coface T s ε).1) := by
  intro x hx
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  obtain ⟨hq, hs⟩ := (surfacePoint_mem_lowerCircle_iff F q s).1 hx
  obtain ⟨G, hG, hGq⟩ : ∃ G : Flag T, G.1 = (coface T s ε).1 ∧
      surfacePoint G q = surfacePoint F q := by
    subst hs
    by_cases hε : T.inducedSign (F.1, F.2 3) = ε
    · exact ⟨F, congrArg Prod.fst (eq_coface T (q := (F.1, F.2 3)) rfl hε), rfl⟩
    · refine ⟨across F, ?_, surfacePoint_across F hq⟩
      rcases Int.units_eq_one_or (T.inducedSign (F.1, F.2 3)) with a | a <;>
        rcases Int.units_eq_one_or ε with b | b <;>
        first
          | exact absurd (a.trans b.symm) hε
          | simp [across, acrossCoface, a, b]
  rw [← hGq]
  refine map_mem_closure (continuous_surfacePoint G) (s := {p : box | 0 < p.1.2}) ?_
    fun p hp => (surfacePoint_mem_lowerRegion_iff G p _).2 ⟨hp, hG⟩
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
  refine mem_closure_of_tendsto (f := fun t : ℝ => (q.1.1, t)) (b := 𝓝[>] 0) ?_ ?_
  · have h : Filter.Tendsto (fun t : ℝ => (q.1.1, t)) (𝓝 0) (𝓝 q.1) :=
      (Continuous.prodMk_right q.1.1).tendsto' 0 q.1 (Prod.ext rfl hq.symm)
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact ⟨⟨(q.1.1, t), (mem_prod.1 q.2).1, ht.1.le, ht.2.le⟩, ht.1, rfl⟩

/-- Every point of the circle of an edge is in the closure of the regions of both its ends. -/
theorem upperCircle_subset_closure_upperRegion (e : T.Simplex 1) {v : V} (hv : v ∈ e.vertices) :
    upperCircle e ⊆ closure (upperRegion v) := by
  intro x hx
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  obtain ⟨hq, he⟩ := (surfacePoint_mem_upperCircle_iff F q e).1 hx
  obtain ⟨G, hG, hGq⟩ : ∃ G : Flag T, vertexAt G 0 = v ∧
      surfacePoint G q = surfacePoint F q := by
    rw [he, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨F, rfl, rfl⟩
    · refine ⟨permute F (Equiv.swap 0 1), ?_, surfacePoint_permute_swap F ?_⟩
      · rw [vertexAt_permute, Equiv.swap_apply_left]
      · simp [hq]
  rw [← hGq]
  refine map_mem_closure (continuous_surfacePoint G) (s := {p : box | 0 < p.1.1}) ?_
    fun p hp => (surfacePoint_mem_upperRegion_iff G p _).2 ⟨hp, hG⟩
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
  refine mem_closure_of_tendsto (f := fun t : ℝ => (t, q.1.2)) (b := 𝓝[>] 0) ?_ ?_
  · have h : Filter.Tendsto (fun t : ℝ => (t, q.1.2)) (𝓝 0) (𝓝 q.1) :=
      (Continuous.prodMk_left q.1.2).tendsto' 0 q.1 (Prod.ext hq.symm rfl)
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact ⟨⟨(t, q.1.2), ⟨ht.1.le, ht.2.le⟩, (mem_prod.1 q.2).2⟩, ht.1, rfl⟩

/-- The circle of a triangle is not empty. -/
theorem nonempty_lowerCircle (s : T.Simplex 2) : (lowerCircle s).Nonempty := by
  refine ⟨surfacePoint ((coface T s 1).1, Equiv.swap 3 (coface T s 1).2) ⟨(0, 0), by simp [box]⟩,
    (surfacePoint_mem_lowerCircle_iff _ _ s).2 ⟨rfl, ?_⟩⟩
  rw [Equiv.swap_apply_left]
  exact coface_face T s 1

/-- The circle of an edge in a tetrahedron is not empty. -/
theorem nonempty_upperCircle (e : T.Simplex 1) : (upperCircle e).Nonempty := by
  obtain ⟨τ, hτ⟩ := exists_tetrahedron_superset (T := T) e.2.2 (Simplex.card_vertices e).ge
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hτ (Finset.mem_image_of_mem e.1 (Finset.mem_univ 0)))
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hτ (Finset.mem_image_of_mem e.1 (Finset.mem_univ 1)))
  have hij : i ≠ j := fun h => absurd (e.injective (hi.symm.trans (h ▸ hj))) (by decide)
  let p : Equiv.Perm (Fin 4) := Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j)
  have hj0 : Equiv.swap 0 i j ≠ 0 := fun h => hij (by
    rw [← Equiv.swap_apply_self 0 i j, h, Equiv.swap_apply_left])
  have hp0 : p 0 = i := by
    simp only [p, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj0.symm, Equiv.swap_apply_left]
  have hp1 : p 1 = j := by
    simp only [p, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  refine ⟨surfacePoint (τ, p) ⟨(0, 0), by simp [box]⟩,
    (surfacePoint_mem_upperCircle_iff _ _ e).2 ⟨rfl, ?_⟩⟩
  ext w
  simp only [vertexAt, hp0, hp1, hi, hj, Simplex.vertices, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [show (∃ a, e.1 a = w) ↔ e.1 0 = w ∨ e.1 1 = w from Fin.exists_fin_two]
  exact or_congr eq_comm eq_comm

section Connected

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)}

/-- Off the circles of the triangles in `K` the level is connected if the other triangles join
all tetrahedra. -/
theorem isPreconnected_compl_lowerCircles (K : Set (T.Simplex 2))
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => ∃ s, s ∉ K ∧
      s((triangleEnds T s).1, (triangleEnds T s).2) = s(a, b)) x y) :
    IsPreconnected (⋃ s ∈ K, lowerCircle s)ᶜ := by
  let U : T.Simplex 3 → Set (Surface T) := fun τ => lowerRegion τ ∪
    {x | ∃ s ∉ K, ((coface T s 1).1 = τ ∨ (coface T s (-1)).1 = τ) ∧ x ∈ lowerCircle s}
  have hcl : ∀ τ, U τ ⊆ closure (lowerRegion τ) := fun τ x hx => by
    rcases hx with hx | ⟨s, -, rfl | rfl, hx⟩
    exacts [subset_closure hx, lowerCircle_subset_closure_lowerRegion s 1 hx,
      lowerCircle_subset_closure_lowerRegion s (-1) hx]
  have heq : (⋃ s ∈ K, lowerCircle s)ᶜ = ⋃ τ, U τ := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · intro h
      rcases exists_mem_lowerRegion_or_lowerCircle x with ⟨τ, hτ⟩ | ⟨s, hs⟩
      · exact ⟨τ, .inl hτ⟩
      · exact ⟨_, .inr ⟨s, fun hK => h s hK hs, .inl rfl, hs⟩⟩
    · rintro ⟨τ, hx | ⟨s', hs', -, hx⟩⟩ s hs hxs
      · exact disjoint_left.1 (disjoint_lowerRegion_lowerCircle τ s) hx hxs
      · exact hs' (by
          rwa [(pairwise_disjoint_lowerCircle.eq fun h => disjoint_left.1 h hx hxs : s' = s)])
  rw [heq]
  refine IsPreconnected.iUnion_of_reflTransGen
    (fun τ => (isPreconnected_lowerRegion τ).subset_closure subset_union_left (hcl τ))
    fun a b => Relation.ReflTransGen.mono (fun a b ⟨s, hs, hab⟩ => ?_) a b (hc a b)
  obtain ⟨x, hx⟩ := nonempty_lowerCircle s
  rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [⟨x, .inr ⟨s, hs, .inl h1, hx⟩, .inr ⟨s, hs, .inr h2, hx⟩⟩,
    ⟨x, .inr ⟨s, hs, .inr h2, hx⟩, .inr ⟨s, hs, .inl h1, hx⟩⟩]

variable {M : Type*} [TopologicalSpace M]
  (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)
  (hM : IsTopologicalManifoldWithBoundary 3 M)

include f hM

/-- The regions of the vertices are connected. -/
theorem isPreconnected_upperRegion (v : Fin n) : IsPreconnected (upperRegion (T := T) v) := by
  classical
  let ι := {F : Flag T // vertexAt F 0 = v}
  let piece : ι → Set (Surface T) := fun F => surfacePoint F.1 '' {q : box | 0 < q.1.1}
  have heq : upperRegion (T := T) v = ⋃ F, piece F := by
    ext x
    constructor
    · intro hx
      obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
      obtain ⟨hq, hF⟩ := (surfacePoint_mem_upperRegion_iff _ q v).1 hx
      exact mem_iUnion.2 ⟨⟨F, hF⟩, q, hq, rfl⟩
    · intro hx
      obtain ⟨⟨F, hF⟩, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact (surfacePoint_mem_upperRegion_iff F q v).2 ⟨hq, hF⟩
  rw [heq]
  refine IsPreconnected.iUnion_of_reflTransGen
    (fun F => isPreconnected_setOf_pos_fst.image _ (continuous_surfacePoint _).continuousOn) ?_
  set R := fun i j : ι => (piece i ∩ piece j).Nonempty
  have hswap : ∀ {i j : Fin 4}, (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) → ∀ F G : ι,
      G.1 = permute F.1 (Equiv.swap i j) → R F G := by
    intro i j hij F G hG
    obtain ⟨q, hq, he⟩ : ∃ q : box, 0 < q.1.1 ∧
        weights (3 / 4) q.1 i = weights (3 / 4) q.1 j := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨(1, 1), by simp [box]⟩, one_pos, by simp [halfWidth]⟩
      · exact ⟨⟨(1, 1), by simp [box]⟩, one_pos, by
          simp only [weights_two, weights_three]; norm_num⟩
    exact ⟨surfacePoint F.1 q, ⟨q, hq, rfl⟩,
      ⟨q, hq, hG ▸ surfacePoint_permute_swap F.1 he⟩⟩
  -- within one tetrahedron
  have hsame : ∀ F G : ι, F.1.1 = G.1.1 → Relation.ReflTransGen R F G := by
    intro F G hFG
    obtain ⟨p, hp⟩ := permute_eq_of_vertices_eq (F := F.1) (F' := G.1) (by rw [hFG])
    have hp0 : p 0 = 0 := vertexAt_injective F.1 (by
      rw [← vertexAt_permute, ← hp, G.2, F.2])
    have h1 : ∀ F : ι, vertexAt (permute F.1 (Equiv.swap 1 2)) 0 = v := fun F => by
      rw [vertexAt_permute, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), F.2]
    have h2 : ∀ F : ι, vertexAt (permute F.1 (Equiv.swap 2 3)) 0 = v := fun F => by
      rw [vertexAt_permute, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), F.2]
    let a : ι → ι := fun F => ⟨_, h1 F⟩
    let b : ι → ι := fun F => ⟨_, h2 F⟩
    have ha : ∀ F, R F (a F) := fun F => hswap (.inl ⟨rfl, rfl⟩) F _ rfl
    have hb : ∀ F, R F (b F) := fun F => hswap (.inr ⟨rfl, rfl⟩) F _ rfl
    have hmem := mem_of_apply_zero p hp0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show G = F from Subtype.ext (hp.trans (Prod.ext rfl (mul_one _)))]
    · exact (show G = a F from Subtype.ext hp) ▸ .single (ha F)
    · exact (show G = b F from Subtype.ext hp) ▸ .single (hb F)
    · exact (show G = b (a F) from Subtype.ext (hp.trans
        (Prod.ext rfl (mul_assoc _ _ _).symm))) ▸ (Relation.ReflTransGen.single (ha F)).tail (hb _)
    · exact (show G = a (b F) from Subtype.ext (hp.trans
        (Prod.ext rfl (mul_assoc _ _ _).symm))) ▸ (Relation.ReflTransGen.single (hb F)).tail (ha _)
    · exact (show G = a (b (a F)) from Subtype.ext (hp.trans
        (Prod.ext rfl (by simp [a, b, permute, mul_assoc])))) ▸
          ((Relation.ReflTransGen.single (ha F)).tail (hb _)).tail (ha _)
  have hflag : ∀ τ : T.Simplex 3, v ∈ τ.vertices → ∃ F : ι, F.1.1 = τ := fun τ hτ => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hτ
    exact ⟨⟨(τ, Equiv.swap 0 i), by simp [vertexAt, hi]⟩, rfl⟩
  -- across a triangle at the vertex
  have hadj : ∀ (F G : ι) (w : Fin n), w ∈ F.1.1.vertices → w ≠ v → w ∉ G.1.1.vertices →
      (F.1.1.vertices ∩ G.1.1.vertices).card = 3 → Relation.ReflTransGen R F G := by
    intro F G w hw hwv hwG hcard
    obtain ⟨k, hk⟩ := exists_vertexAt_eq hw
    have hk0 : k ≠ 0 := fun h => hwv (by rw [← hk, h, F.2])
    have h0 : vertexAt (permute F.1 (Equiv.swap 3 k)) 0 = v := by
      rw [vertexAt_permute, Equiv.swap_apply_of_ne_of_ne (by decide) hk0.symm, F.2]
    let F' : ι := ⟨_, h0⟩
    refine (hsame F F' rfl).trans ?_
    have h3 : vertexAt F'.1 3 = w := by
      show vertexAt (permute F.1 _) 3 = w
      rw [vertexAt_permute, Equiv.swap_apply_left, hk]
    let F'' : ι := ⟨across F'.1, (vertexAt_across F'.1 (by decide)).trans h0⟩
    refine Relation.ReflTransGen.head (b := F'')
      ⟨surfacePoint F'.1 ⟨(1, 0), by simp [box]⟩, ⟨_, by simp, rfl⟩,
        ⟨_, by simp, surfacePoint_across F'.1 rfl⟩⟩ (hsame F'' G ?_)
    -- the two tetrahedra at the triangle are those of `F'` and `F''`
    have hface : (F.1.1.face (F'.1.2 3)).vertices = F.1.1.vertices ∩ G.1.1.vertices := by
      symm
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_)
        (by rw [Simplex.card_vertices, hcard])
      rw [Simplex.vertices_face, Finset.mem_erase]
      exact ⟨fun h => hwG ((h.trans h3) ▸ (Finset.mem_inter.1 hu).2), (Finset.mem_inter.1 hu).1⟩
    obtain ⟨j, hj⟩ := exists_face_eq T (s := F.1.1.face (F'.1.2 3)) (τ := G.1.1)
      (hface ▸ Finset.inter_subset_right)
    have hsign := T.sign_coherent F.1.1 G.1.1 (F'.1.2 3) j
      (fun h => hwG (h ▸ hw)) hj.symm
    exact (congrArg Prod.fst (eq_coface T (q := (G.1.1, j)) hj hsign)).symm
  intro F G
  let Tr : Triangulation M := ⟨n, T.toAbstractSimplicialComplex, f⟩
  have htop : ∀ τ : T.Simplex 3,
      τ.vertices.map unitVertex ∈ topFaces Tr.finite_faces_geometricComplex 3 := fun τ =>
    (mem_topFaces _).2 ⟨Tr.map_mem_faces_geometricComplex.2 τ.2.2,
      by rw [Finset.card_map, τ.card_vertices]⟩
  have hv : ∀ F : ι, v ∈ F.1.1.vertices := fun F => by
    have h : vertexAt F.1 0 ∈ F.1.1.vertices := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact (congrArg (· ∈ F.1.1.vertices) F.2).mp h
  suffices ∀ q, Relation.ReflTransGen (AdjAround Tr.geometricComplex 3 {unitVertex v})
      (F.1.1.vertices.map unitVertex) q → ∀ H : ι, H.1.1.vertices.map unitVertex = q →
        Relation.ReflTransGen R F H from
    this _ (reflTransGen_adjAround_vertex Tr.finite_faces_geometricComplex
      (isManifoldVertex_of_manifold _ (hM.of_homeomorph Tr.spaceHomeo.symm))
      (by
        rw [show ({unitVertex v} : Finset (Fin n → ℝ)) = ({v} : Finset (Fin n)).map unitVertex by
          simp]
        exact Tr.map_mem_faces_geometricComplex.2 (T.singleton_mem v))
      (htop _) (Finset.mem_map_of_mem _ (hv F)) (htop _) (Finset.mem_map_of_mem _ (hv G))) G rfl
  intro q h
  induction h with
  | refl =>
    intro H hH
    exact hsame F H (Simplex.eq_of_vertices_eq (Finset.map_injective _ hH)).symm
  | @tail p q _ hpq ih =>
    intro H hH
    obtain ⟨⟨⟨u, hu, rfl⟩, hvu, hpc⟩, -, hcard⟩ := hpq
    obtain ⟨τ, hτ⟩ := exists_simplex (K := T.toOrderedSimplicialComplex) (n := 3) hu
      (by rwa [Finset.card_map] at hpc)
    rw [Finset.singleton_subset_iff, Finset.mem_map'] at hvu
    obtain ⟨D, hD⟩ := hflag τ (hτ ▸ hvu)
    refine (ih D (by rw [hD, hτ])).trans ?_
    subst hH
    rw [← Finset.map_inter, Finset.card_map, ← hτ, ← hD] at hcard
    obtain ⟨w, hw, hwH⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (D.1.1.vertices ∩ H.1.1.vertices).card < D.1.1.vertices.card by
        rw [hcard, Simplex.card_vertices]; norm_num)
    have hwH' : w ∉ H.1.1.vertices := fun h => hwH (Finset.mem_inter.2 ⟨hw, h⟩)
    exact hadj D H w hw (fun h => hwH' (h ▸ hv H)) hwH' hcard

/-- Off the circles of the edges in `K` the level is connected if the other edges join all
vertices. -/
theorem isPreconnected_compl_upperCircles (K : Set (T.Simplex 1))
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => ∃ e, e ∉ K ∧
      s((edgeEnds T e).1, (edgeEnds T e).2) = s(a, b)) x y) :
    IsPreconnected (⋃ e ∈ K, upperCircle e)ᶜ := by
  let U : Fin n → Set (Surface T) := fun v => upperRegion v ∪
    {x | ∃ e ∉ K, v ∈ e.vertices ∧ x ∈ upperCircle e}
  have hcl : ∀ v, U v ⊆ closure (upperRegion v) := fun v x hx => by
    rcases hx with hx | ⟨e, -, hv, hx⟩
    exacts [subset_closure hx, upperCircle_subset_closure_upperRegion e hv hx]
  have hends : ∀ (e : T.Simplex 1) k, e.1 k ∈ e.vertices := fun e k =>
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have heq : (⋃ e ∈ K, upperCircle e)ᶜ = ⋃ v, U v := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · intro h
      rcases exists_mem_upperRegion_or_upperCircle x with ⟨v, hv⟩ | ⟨e, he⟩
      · exact ⟨v, .inl hv⟩
      · exact ⟨_, .inr ⟨e, fun hK => h e hK he, hends e 0, he⟩⟩
    · rintro ⟨v, hx | ⟨e', he', -, hx⟩⟩ e he hxe
      · exact disjoint_left.1 (disjoint_upperRegion_upperCircle v e) hx hxe
      · exact he' (by
          rwa [(pairwise_disjoint_upperCircle.eq fun h => disjoint_left.1 h hx hxe : e' = e)])
  rw [heq]
  refine IsPreconnected.iUnion_of_reflTransGen
    (fun v => (isPreconnected_upperRegion f hM v).subset_closure subset_union_left (hcl v))
    fun a b => Relation.ReflTransGen.mono (fun a b ⟨e, he, hab⟩ => ?_) a b (hc a b)
  obtain ⟨x, hx⟩ := nonempty_upperCircle e
  rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨x, .inr ⟨e, he, hends e 0, hx⟩, .inr ⟨e, he, hends e 1, hx⟩⟩,
    ⟨x, .inr ⟨e, he, hends e 1, hx⟩, .inr ⟨e, he, hends e 0, hx⟩⟩]

end Connected

end Canon.Kuperberg.TriangulationDiagram

end
