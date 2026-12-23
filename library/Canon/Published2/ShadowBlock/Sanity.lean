import Canon.Lemmas.Links2.KleinOctahedron
import Canon.Lemmas.Links2.ShadowBlock
import Canon.Published2.ShadowBlock

/-!
# Tests for the pieces of the complement of a fundamental shadow link

* The faces: two hexagons meet, and a hexagon meets the triangles at the other three corners; a
  hexagon has six vertices and a triangle three; two triangles are disjoint.
* The truncated tetrahedron without its edges: an open set, with the centres of all faces, without
  the middles of the edges, not compact.
* The hyperbolic truncated tetrahedron with all dihedral angles zero, the regular ideal octahedron,
  is the truncated tetrahedron without its edges, with the same faces and truncation faces.
* The complement of the link: the images of the truncated tetrahedra without their edges, all of
  these and nothing else; an open set, not compact.
-/

namespace Published2.ShadowBlockTest

open ShadowBlock Filter Topology
open FundamentalShadowLink hiding Complement hexagon openPiece triangle
open Hyperbolic.IsBorromeanStructure (idealOctahedron idealOctahedronFace)
open KleinOctahedron (corner)

/-! ### The faces -/

/-- Property.  Two triangles are disjoint: the tetrahedron is cut off before the middles of its
edges. -/
theorem disjoint_triangle {i j : Fin 4} (h : i ≠ j) : Disjoint (triangle i) (triangle j) := by
  refine Set.disjoint_left.2 fun p hi hj => ?_
  have hi' : p.1 i = 2 / 3 := hi
  have hj' : p.1 j = 2 / 3 := hj
  have h1 : p.1 i + p.1 j ≤ ∑ k, p.1 k := by
    rw [← Finset.sum_pair h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => (p.2.1 k).1
  rw [p.2.2, hi', hj'] at h1
  norm_num at h1

/-- The vertex near the corner `i` on the edge from `i` to `j`. -/
noncomputable def vertex (x : {x : Fin 4 × Fin 4 // x.1 ≠ x.2}) : Block :=
  ⟨Pi.single x.1.1 (2 / 3) + Pi.single x.1.2 (1 / 3), by
    refine ⟨fun k => ?_, ?_⟩
    · rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) x.2
      all_goals norm_num
    · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        if_true]
      norm_num⟩

/-- The coordinates of a vertex. -/
theorem vertex_apply (x : {x : Fin 4 × Fin 4 // x.1 ≠ x.2}) (k : Fin 4) :
    (vertex x).1 k = if k = x.1.1 then 2 / 3 else if k = x.1.2 then 1 / 3 else 0 := by
  change (Pi.single x.1.1 (2 / 3) + Pi.single x.1.2 (1 / 3) : Fin 4 → ℝ) k = _
  rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) x.2
  all_goals norm_num

/-- The hexagons through a vertex. -/
theorem vertex_mem_hexagon {x : {x : Fin 4 × Fin 4 // x.1 ≠ x.2}} {k : Fin 4} :
    vertex x ∈ hexagon k ↔ k ≠ x.1.1 ∧ k ≠ x.1.2 := by
  change (vertex x).1 k = 0 ↔ _
  rw [vertex_apply]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

/-- The triangle through a vertex. -/
theorem vertex_mem_triangle {x : {x : Fin 4 × Fin 4 // x.1 ≠ x.2}} {k : Fin 4} :
    vertex x ∈ triangle k ↔ k = x.1.1 := by
  change (vertex x).1 k = 2 / 3 ↔ _
  rw [vertex_apply]
  split_ifs with h1 h2
  · simp [h1]
  · simp only [h1, iff_false]
    norm_num
  · simp only [h1, iff_false]
    norm_num

/-- Two vertices with the same coordinates are equal. -/
theorem vertex_injective : Function.Injective vertex := by
  intro x y h
  have h1 : x.1.1 = y.1.1 := by
    rw [← vertex_mem_triangle, ← h, vertex_mem_triangle]
  have h2 : x.1.2 = y.1.2 := by
    by_contra h2
    have h3 := (vertex_mem_hexagon (x := y) (k := x.1.2)).2 ⟨fun h => x.2 (h1.trans h.symm), h2⟩
    rw [← h, vertex_mem_hexagon] at h3
    exact h3.2 rfl
  exact Subtype.ext (Prod.ext h1 h2)

/-- A point on two hexagons and a triangle is a vertex. -/
theorem exists_eq_vertex {p : Block} {i j k : Fin 4} (hij : i ≠ j) (hi : p ∈ hexagon i)
    (hj : p ∈ hexagon j) (hk : p ∈ triangle k) : ∃ x, p = vertex x := by
  have hi' : p.1 i = 0 := hi
  have hj' : p.1 j = 0 := hj
  have hk' : p.1 k = 2 / 3 := hk
  have hki : k ≠ i := by
    rintro rfl
    rw [hi'] at hk'
    norm_num at hk'
  have hkj : k ≠ j := by
    rintro rfl
    rw [hj'] at hk'
    norm_num at hk'
  obtain ⟨l, hl⟩ : ∃ l : Fin 4, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧
      (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
    revert hij hki hkj
    clear hi hj hk hi' hj' hk'
    revert i j k
    decide
  have hs : ∑ m ∈ ({i, j, k, l} : Finset (Fin 4)), p.1 m = 1 :=
    (Finset.sum_congr hl.2.2.2.symm fun _ _ => rfl).trans p.2.2
  rw [Finset.sum_insert (by simp [hij, hki.symm, hl.1.symm]),
    Finset.sum_insert (by simp [hkj.symm, hl.2.1.symm]),
    Finset.sum_insert (by simp [hl.2.2.1.symm]), Finset.sum_singleton, hi', hj', hk'] at hs
  refine ⟨⟨(k, l), hl.2.2.1.symm⟩, Subtype.ext (funext fun m => ?_)⟩
  rw [vertex_apply]
  have hm : m ∈ ({i, j, k, l} : Finset (Fin 4)) := hl.2.2.2 ▸ Finset.mem_univ m
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · rw [hi', if_neg hki.symm, if_neg hl.1.symm]
  · rw [hj', if_neg hkj.symm, if_neg hl.2.1.symm]
  · rw [hk', if_pos rfl]
  · rw [if_neg hl.2.2.1, if_pos rfl]
    linarith

/-- Value.  Two different hexagons meet: they have an edge in common. -/
theorem hexagon_inter_hexagon {i j : Fin 4} (h : i ≠ j) : (hexagon i ∩ hexagon j).Nonempty := by
  obtain ⟨x, hi, hj⟩ : ∃ x : {x : Fin 4 × Fin 4 // x.1 ≠ x.2},
      (i ≠ x.1.1 ∧ i ≠ x.1.2) ∧ j ≠ x.1.1 ∧ j ≠ x.1.2 := by
    revert h
    revert i j
    decide
  exact ⟨vertex x, vertex_mem_hexagon.2 hi, vertex_mem_hexagon.2 hj⟩

/-- Value.  A hexagon meets the triangles at the three other corners. -/
theorem hexagon_inter_triangle (i j : Fin 4) : (hexagon i ∩ triangle j).Nonempty ↔ i ≠ j := by
  constructor
  · rintro ⟨p, hi, hj⟩ rfl
    have hi' : p.1 i = 0 := hi
    have hj' : p.1 i = 2 / 3 := hj
    rw [hi'] at hj'
    norm_num at hj'
  · intro h
    obtain ⟨x, hi, hj⟩ : ∃ x : {x : Fin 4 × Fin 4 // x.1 ≠ x.2},
        (i ≠ x.1.1 ∧ i ≠ x.1.2) ∧ j = x.1.1 := by
      revert h
      revert i j
      decide
    exact ⟨vertex x, vertex_mem_hexagon.2 hi, vertex_mem_triangle.2 hj⟩

/-- Value.  A hexagon has six vertices, points that it shares with another hexagon and a
triangle. -/
theorem ncard_vertices_hexagon (j : Fin 4) :
    {p | p ∈ hexagon j ∧ (∃ i, i ≠ j ∧ p ∈ hexagon i) ∧ ∃ k, p ∈ triangle k}.ncard = 6 := by
  have h : {p | p ∈ hexagon j ∧ (∃ i, i ≠ j ∧ p ∈ hexagon i) ∧ ∃ k, p ∈ triangle k} =
      vertex '' {x | j ≠ x.1.1 ∧ j ≠ x.1.2} := by
    ext p
    constructor
    · rintro ⟨hj, ⟨i, hi, hi'⟩, k, hk⟩
      obtain ⟨x, rfl⟩ := exists_eq_vertex hi hi' hj hk
      exact ⟨x, vertex_mem_hexagon.1 hj, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, hi'⟩ : ∃ i, i ≠ j ∧ i ≠ x.1.1 ∧ i ≠ x.1.2 := by
        clear hx
        revert x j
        decide
      exact ⟨vertex_mem_hexagon.2 hx, ⟨i, hi, vertex_mem_hexagon.2 hi'⟩, _,
        vertex_mem_triangle.2 rfl⟩
  rw [h, Set.ncard_image_of_injective _ vertex_injective, Set.ncard_eq_toFinset_card']
  clear h
  revert j
  decide

/-- Value.  A triangle has three vertices, points that it shares with two hexagons. -/
theorem ncard_vertices_triangle (i : Fin 4) :
    {p | p ∈ triangle i ∧ ∃ j k, j ≠ k ∧ p ∈ hexagon j ∧ p ∈ hexagon k}.ncard = 3 := by
  have h : {p | p ∈ triangle i ∧ ∃ j k, j ≠ k ∧ p ∈ hexagon j ∧ p ∈ hexagon k} =
      vertex '' {x | i = x.1.1} := by
    ext p
    constructor
    · rintro ⟨hi, j, k, hjk, hj, hk⟩
      obtain ⟨x, rfl⟩ := exists_eq_vertex hjk hj hk hi
      exact ⟨x, vertex_mem_triangle.1 hi, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, k, hjk, hj, hk⟩ : ∃ j k, j ≠ k ∧ (j ≠ x.1.1 ∧ j ≠ x.1.2) ∧
          k ≠ x.1.1 ∧ k ≠ x.1.2 := by
        clear hx
        revert x
        decide
      exact ⟨vertex_mem_triangle.2 hx, j, k, hjk, vertex_mem_hexagon.2 hj,
        vertex_mem_hexagon.2 hk⟩
  rw [h, Set.ncard_image_of_injective _ vertex_injective, Set.ncard_eq_toFinset_card']
  clear h
  revert i
  decide

/-! ### The truncated tetrahedron without its edges -/

/-- Property.  Only the edges are missing: the points where two barycentric coordinates vanish. -/
theorem notMem_openPiece_iff {p : Block} :
    p ∉ openPiece ↔ ∃ i j, i ≠ j ∧ p.1 i = 0 ∧ p.1 j = 0 := by
  constructor
  · intro h
    by_contra h'
    exact h fun i j hi hj => by_contra fun hij => h' ⟨i, j, hij, hi, hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩ h
    exact hij (h i j hi hj)

/-- Non-example.  The middles of the edges are missing. -/
theorem edgeMiddle_notMem_openPiece (j : Fin 6) : edgeMiddle j ∉ openPiece := by
  obtain ⟨i, k, hik, hi, hk⟩ : ∃ i k, i ≠ k ∧ (i ≠ (strandEnds j).1 ∧ i ≠ (strandEnds j).2) ∧
      k ≠ (strandEnds j).1 ∧ k ≠ (strandEnds j).2 := by
    revert j
    decide
  exact notMem_openPiece_iff.2 ⟨i, k, hik, if_neg (not_or.2 hi), if_neg (not_or.2 hk)⟩

/-- Value.  The hexagons stay, but for their edges: the centre of a hexagon. -/
theorem hexagon_inter_openPiece (j : Fin 4) : (hexagon j ∩ openPiece).Nonempty := by
  refine ⟨⟨fun k => if k = j then 0 else 1 / 3, fun k => by dsimp only; split_ifs <;> norm_num, ?_⟩,
    if_pos rfl, fun i k hi hk => ?_⟩
  · simp only [Finset.sum_ite, Finset.sum_const, Finset.filter_ne']
    simp
  · have h : ∀ l, (if l = j then 0 else 1 / 3 : ℝ) = 0 → l = j := fun l hl => by
      by_contra h
      rw [if_neg h] at hl
      norm_num at hl
    exact (h i hi).trans (h k hk).symm

/-- Value.  The triangles stay, but for their corners: the centre of a triangle. -/
theorem triangle_inter_openPiece (i : Fin 4) : (triangle i ∩ openPiece).Nonempty := by
  refine ⟨⟨fun k => if k = i then 2 / 3 else 1 / 9,
    fun k => by dsimp only; split_ifs <;> norm_num, ?_⟩, if_pos rfl, fun j k hj hk => ?_⟩
  · simp only [Finset.sum_ite, Finset.sum_const, Finset.filter_ne', Finset.filter_eq']
    simp
    norm_num
  · have hj' : (if j = i then 2 / 3 else 1 / 9 : ℝ) = 0 := hj
    split_ifs at hj' <;> norm_num at hj'

/-- Value.  The sides of the triangles stay, but for their ends: the middle of a side. -/
theorem hexagon_inter_triangle_inter_openPiece {i j : Fin 4} (h : i ≠ j) :
    (hexagon i ∩ triangle j ∩ openPiece).Nonempty := by
  have h' : ∀ k, (1 / 6 + (if k = j then 1 / 2 else 0) - if k = i then 1 / 6 else 0 : ℝ) =
      if k = j then 2 / 3 else if k = i then 0 else 1 / 6 := by
    intro k
    split_ifs with h1 h2 h2
    · exact absurd (h2.symm.trans h1) h
    all_goals norm_num
  refine ⟨⟨fun k => 1 / 6 + (if k = j then 1 / 2 else 0) - if k = i then 1 / 6 else 0,
    fun k => ?_, ?_⟩, ⟨(h' i).trans ((if_neg h).trans (if_pos rfl)), (h' j).trans (if_pos rfl)⟩,
    fun k l hk hl => ?_⟩
  · dsimp only
    rw [h']
    split_ifs <;> norm_num
  · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · have h0 : ∀ m, (if m = j then 2 / 3 else if m = i then 0 else 1 / 6 : ℝ) = 0 → m = i := by
      intro m hm
      split_ifs at hm with h1 h2
      · norm_num at hm
      · exact h2
      · norm_num at hm
    exact (h0 k ((h' k).symm.trans hk)).trans (h0 l ((h' l).symm.trans hl)).symm

/-- Property.  It is an open subset of the truncated tetrahedron. -/
theorem isOpen_openPiece : IsOpen openPiece := by
  have h : openPiece = ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {p : Block | p.1 i = 0 ∧ p.1 j = 0}ᶜ := by
    ext p
    simp only [Set.mem_iInter]
    exact ⟨fun h i j hij hp => hij (h i j hp.1 hp.2),
      fun h i j hi hj => by_contra fun hij => h i j hij ⟨hi, hj⟩⟩
  have hc : ∀ i, Continuous fun p : Block => p.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ =>
      ((isClosed_eq (hc i) continuous_const).inter
        (isClosed_eq (hc j) continuous_const)).isOpen_compl

/-- The product of the sums of two coordinates, which vanishes exactly on the edges. -/
noncomputable def pairProduct (p : Block) : ℝ :=
  ∏ x : {x : Fin 4 × Fin 4 // x.1 ≠ x.2}, (p.1 x.1.1 + p.1 x.1.2)

/-- The product is continuous. -/
theorem continuous_pairProduct : Continuous pairProduct :=
  continuous_finsetProd _ fun _ _ => (continuous_coord _).add (continuous_coord _)

/-- The product is positive away from the edges. -/
theorem pairProduct_pos {p : Block} (hp : p ∈ openPiece) : 0 < pairProduct p := by
  refine Finset.prod_pos fun x _ => ?_
  have h0 := (p.2.1 x.1.1).1
  have h1 := (p.2.1 x.1.2).1
  refine lt_of_le_of_ne (add_nonneg h0 h1) fun h => x.2 (hp _ _ ?_ ?_)
  · exact le_antisymm (by linarith) h0
  · exact le_antisymm (by linarith) h1

/-- Points near the middle of an edge. -/
noncomputable def near (n : ℕ) : Block :=
  ⟨fun k => if k = 0 ∨ k = 1 then 1 / 2 - 1 / (n + 4) else 1 / (n + 4), by
    have h : (0 : ℝ) < 1 / (n + 4) := by positivity
    have h' : (1 : ℝ) / (n + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨fun k => ?_, ?_⟩
    · dsimp only
      split_ifs <;> constructor <;> linarith
    · rw [Fin.sum_univ_four]
      simp
      ring⟩

/-- The points near the middle of the edge do not lie on an edge. -/
theorem near_mem_openPiece (n : ℕ) : near n ∈ openPiece := by
  have h : (0 : ℝ) < 1 / (n + 4) := by positivity
  have h' : (1 : ℝ) / (n + 4) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  intro i j hi _
  have hi' : (if i = 0 ∨ i = 1 then 1 / 2 - 1 / (n + 4) else 1 / (n + 4) : ℝ) = 0 := hi
  split_ifs at hi' <;> linarith

/-- They tend to the middle of the edge, so the product tends to zero. -/
theorem tendsto_pairProduct_near : Tendsto (fun n => pairProduct (near n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 4)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 4)
    refine h1.congr fun n => ?_
    simp
  have h1 : Tendsto near atTop (𝓝 (edgeMiddle 0)) := by
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun k => ?_)
    change Tendsto (fun n : ℕ => (if k = 0 ∨ k = 1 then 1 / 2 - 1 / (n + 4) else 1 / (n + 4) : ℝ))
      atTop (𝓝 (if k = 0 ∨ k = 1 then 1 / 2 else 0))
    split_ifs
    · have h3 := h.const_sub (1 / 2 : ℝ)
      rwa [sub_zero] at h3
    · exact h
  have h2 : pairProduct (edgeMiddle 0) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨(2, 3), by decide⟩) (by simp [edgeMiddle, strandEnds])
  rw [← h2]
  exact (continuous_pairProduct.tendsto _).comp h1

/-- A space with a positive continuous function that has values near zero is not compact. -/
theorem not_compactSpace_of_tendsto {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (h0 : ∀ x, 0 < f x) {u : ℕ → X}
    (hu : Tendsto (fun n => f (u n)) atTop (𝓝 0)) : ¬ CompactSpace X := by
  intro _
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn ⟨u 0, Set.mem_univ _⟩ hf.continuousOn
  exact absurd (ge_of_tendsto hu (Eventually.of_forall fun n => hx (Set.mem_univ (u n))))
    (not_le.2 (h0 x))

/-- Property.  The truncated tetrahedron without its edges is not compact. -/
theorem not_compactSpace_openPiece : ¬ CompactSpace openPiece :=
  not_compactSpace_of_tendsto (f := fun p : openPiece => pairProduct p.1)
    (continuous_pairProduct.comp continuous_subtype_val) (fun p => pairProduct_pos p.2)
    (u := fun n => ⟨near n, near_mem_openPiece n⟩) tendsto_pairProduct_near

/-- Example.  The regular ideal octahedron, which is the truncated tetrahedron of hyperbolic space
with all dihedral angles zero, is homeomorphic to the truncated tetrahedron without its edges.  Four
of its faces go to the truncation faces and the opposite ones to the faces. -/
theorem exists_homeomorph_idealOctahedron : ∃ e : ↥idealOctahedron ≃ₜ openPiece, ∀ x i,
    ((e x).1 ∈ triangle i ↔ x.1 ∈ idealOctahedronFace (corner i)) ∧
      ((e x).1 ∈ hexagon i ↔ x.1 ∈ idealOctahedronFace (-corner i)) :=
  ⟨KleinOctahedron.octahedronHomeomorph, fun x i =>
    ⟨KleinOctahedron.octahedronHomeomorph_mem_triangle_iff x i,
      KleinOctahedron.octahedronHomeomorph_mem_hexagon_iff x i⟩⟩

/-! ### The complement of the link -/

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- Points that are glued lie both on an edge or both on none. -/
theorem mem_openPiece_of_glued {x y : Fin g × Block × Bool} (h : D.Glued x y) :
    x.2.1 ∈ openPiece ↔ y.2.1 ∈ openPiece := by
  rcases h with ⟨-, h, -⟩ | ⟨i, -, -, h, -⟩
  · rw [h]
  · constructor
    · intro hx j k hj hk
      obtain ⟨j, rfl⟩ := (D.gluing (x.1, i)).surjective j
      obtain ⟨k, rfl⟩ := (D.gluing (x.1, i)).surjective k
      exact congrArg _ (hx j k ((h j).symm.trans hj) ((h k).symm.trans hk))
    · exact fun hy j k hj hk =>
        (D.gluing (x.1, i)).injective (hy _ _ ((h j).trans hj) ((h k).trans hk))

/-- The point of the closed manifold given by a point of a truncated tetrahedron. -/
def point (x : Fin g × Block × Bool) : D.Space :=
  Quot.mk D.Glued x

/-- Property.  A point of a truncated tetrahedron goes to the complement exactly when it does not
lie on an edge. -/
theorem point_mem_compl_link_iff (x : Fin g × Block × Bool) :
    point D x ∈ D.linkᶜ ↔ x.2.1 ∈ openPiece := by
  rw [← not_iff_not, Set.notMem_compl_iff]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h : ∀ u v, Relation.EqvGen D.Glued u v → (u.2.1 ∈ openPiece ↔ v.2.1 ∈ openPiece) := by
      intro u v huv
      induction huv with
      | rel _ _ h => exact mem_openPiece_of_glued D h
      | refl _ => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h h' => exact h.trans h'
    rw [← h y x (Quot.eqvGen_exact hyx)]
    exact notMem_openPiece_iff.2 hy
  · exact fun h => ⟨x, notMem_openPiece_iff.1 h, rfl⟩

/-- Property.  The complement of the link is the union of the truncated tetrahedra without their
edges, two for each vertex of the graph. -/
theorem exists_eq_point (x : Complement D) :
    ∃ (v : Fin g) (p : openPiece) (b : Bool), x.1 = point D (v, p.1, b) := by
  obtain ⟨⟨⟨v, p, b⟩⟩, hx⟩ := x
  exact ⟨v, ⟨p, (point_mem_compl_link_iff D _).1 hx⟩, b, rfl⟩

/-- Property.  Every truncated tetrahedron without its edges lies in the complement. -/
theorem point_openPiece_mem (v : Fin g) (p : openPiece) (b : Bool) :
    point D (v, p.1, b) ∈ D.linkᶜ :=
  (point_mem_compl_link_iff D _).2 p.2

/-- Non-example.  The middle of an edge is not in the complement. -/
theorem ne_point_edgeMiddle (x : Complement D) (v : Fin g) (j : Fin 6) (b : Bool) :
    x.1 ≠ point D (v, edgeMiddle j, b) := by
  intro h
  exact edgeMiddle_notMem_openPiece j ((point_mem_compl_link_iff D _).1 (h ▸ x.2))

/-- Property.  Different points inside the truncated tetrahedra are different points of the
complement. -/
theorem eq_of_point_eq {x y : Fin g × Block × Bool} (h0 : ∀ j, x.2.1 ∉ hexagon j)
    (h1 : ∀ i, x.2.1 ∉ triangle i) (h : point D x = point D y) : x = y := by
  have key : ∀ u v, Relation.EqvGen D.Glued u v → (x = u → u = v) ∧ (x = v → u = v) := by
    intro u v huv
    induction huv with
    | rel u v h =>
      refine ⟨?_, ?_⟩
      · rintro rfl
        rcases h with ⟨-, -, i, hi⟩ | ⟨i, hi, -⟩
        exacts [absurd hi (h0 i), absurd hi (h1 i)]
      · rintro rfl
        rcases h with ⟨-, h, i, hi⟩ | ⟨i, hi, -, h, -⟩
        exacts [absurd (h ▸ hi) (h0 i), absurd ((h i).trans hi) (h1 _)]
    | refl _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm _ _ _ h => exact ⟨fun hx => (h.2 hx).symm, fun hx => (h.1 hx).symm⟩
    | trans _ _ _ _ _ h h' =>
      exact ⟨fun hx => (h.1 hx).trans (h'.1 (hx.trans (h.1 hx))),
        fun hx => (h.2 (hx.trans (h'.2 hx).symm)).trans (h'.2 hx)⟩
  exact (key x y (Quot.eqvGen_exact h)).1 rfl

/-- Points that are glued have the same product. -/
theorem pairProduct_eq_of_glued {x y : Fin g × Block × Bool} (h : D.Glued x y) :
    pairProduct x.2.1 = pairProduct y.2.1 := by
  rcases h with ⟨-, h, -⟩ | ⟨i, -, -, h, -⟩
  · rw [h]
  · refine Fintype.prod_equiv (((D.gluing (x.1, i)).prodCongr (D.gluing (x.1, i))).subtypeEquiv
      fun a => (D.gluing (x.1, i)).injective.ne_iff.symm) _ _ fun a => ?_
    exact congrArg₂ _ (h _).symm (h _).symm

/-- Property.  The complement is not compact. -/
theorem not_compactSpace_complement : ¬ CompactSpace (Complement D) := by
  let f : D.Space → ℝ := Quot.lift (fun x => pairProduct x.2.1) fun _ _ => pairProduct_eq_of_glued D
  have hf : Continuous f := continuous_quot_lift _
    (continuous_pairProduct.comp (continuous_fst.comp continuous_snd))
  refine not_compactSpace_of_tendsto (f := fun x : Complement D => f x.1)
    (hf.comp continuous_subtype_val) (fun x => ?_)
    (u := fun n => ⟨point D (⟨0, D.pos⟩, near n, true),
      (point_mem_compl_link_iff D _).2 (near_mem_openPiece n)⟩) tendsto_pairProduct_near
  obtain ⟨v, p, b, h⟩ := exists_eq_point D x
  rw [h]
  exact pairProduct_pos p.2

/-- Property.  The complement is open. -/
theorem isOpen_compl_link : IsOpen D.linkᶜ := by
  have hq : Topology.IsQuotientMap (point D) := isQuotientMap_quot_mk
  refine hq.isOpen_preimage.1 ?_
  have h : point D ⁻¹' D.linkᶜ = {x | x.2.1 ∈ openPiece} := by
    ext x
    exact point_mem_compl_link_iff D x
  rw [h]
  exact isOpen_openPiece.preimage (continuous_fst.comp continuous_snd)

end Published2.ShadowBlockTest
