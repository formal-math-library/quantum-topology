/-
Tests for triangulations that are connected by a flip.
-/
import Canon.Lemmas.Links2.VectorConfiguration.Points
import Canon.Published3.Geometry.RegularFlip.Sanity
import Canon.Published3.PointConfiguration.Flip.Sanity
import Canon.Published3.PointConfiguration.FlipStep
import Mathlib.Analysis.Convex.Independent

/-!
# Triangulations connected by a flip: tests

* For a set of points without labels, triangulations are the usual ones.
* The relative interiors of different faces of the simplices are disjoint.
* Triangulations and flips of the points `p j` are those of the vectors `(1, p j)`.
* A segment with two labels at each end has four triangulations.
* The two triangulations of a square and of a double pyramid over a triangle are connected by a
  flip, in both directions.
* The square may lie in a larger configuration.
* Flips connect every triangulation with others only, and they have no direction.
* The vertices of a simplex have no flip.
* In space, and when no point lies in the convex hull of others, all flips are 2–3 flips and 2–2
  flips.
-/

namespace Published3.PointConfiguration.FlipStepSanity

open FlipSanity PointedCone
open Published2.VectorConfiguration (exists_subset_pos isFlip_points_iff isTriangulation_points_iff
  linearIndepOn_points_iff mem_convexHull_image_iff mem_hull_image_iff subset_of_pos_mem_hull)

variable {J E : Type*} [AddCommGroup E] [Module ℝ E] {p : J → E} {P N A : Set J}
  {T T' : Set (Set J)}

/-- When every point is its own label, these are the triangulations of a set of points. -/
theorem isTriangulation_id_iff {A : Set E} {T : Set (Set E)} :
    IsTriangulation id A T ↔ RegularFlip.IsTriangulation A T := by
  have h : Set.image (id : E → E) = id := funext Set.image_id
  rw [IsTriangulation, h, Set.image_id, id_eq]
  exact ⟨fun h => h.2.2, fun h => ⟨Set.injOn_id _, fun C hC => (h.1.1 C hC).1, h⟩⟩

/-- **Relative interiors.**  Sets of labels of affinely independent points with the affine span of
the configuration are the simplices of a triangulation when their convex hulls cover that of the
configuration and the relative interiors of two different faces of them are disjoint. The points of
a relative interior are the combinations with positive coefficients. -/
theorem isTriangulation_iff_relint : IsTriangulation p A T ↔
    (∀ C ∈ T, C ⊆ A ∧ AffineIndependent ℝ (fun j : C => p j) ∧
      affineSpan ℝ (p '' C) = affineSpan ℝ (p '' A)) ∧
    convexHull ℝ (p '' A) ⊆ ⋃ C ∈ T, convexHull ℝ (p '' C) ∧
    ∀ F G : Finset J, (∃ C ∈ T, (F : Set J) ⊆ C) → (∃ D ∈ T, (G : Set J) ⊆ D) → F ≠ G →
      ∀ c d : J → ℝ, (∀ j ∈ F, 0 < c j) → ∑ j ∈ F, c j = 1 → (∀ j ∈ G, 0 < d j) →
        ∑ j ∈ G, d j = 1 → ∑ j ∈ F, c j • p j ≠ ∑ j ∈ G, d j • p j := by
  rw [isTriangulation_iff]
  refine and_congr_right fun h1 => and_congr_right fun _ => ⟨?_, fun h C hC D hD x hx => ?_⟩
  · rintro h F G ⟨C, hC, hFC⟩ ⟨D, hD, hGD⟩ hne c d hc hc1 hd hd1 hcd
    have mem {F : Finset J} {c : J → ℝ} (hc : ∀ j ∈ F, 0 < c j) :
        ∑ j ∈ F, c j • ((1 : ℝ), p j) ∈ hull ℝ ((fun j => ((1 : ℝ), p j)) '' (F : Set J)) :=
      mem_hull_image_iff.2 ⟨c, fun j hj => (hc j hj).le, rfl⟩
    have hcd' : ∑ j ∈ F, c j • ((1 : ℝ), p j) = ∑ j ∈ G, d j • ((1 : ℝ), p j) := by
      simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, hc1, hd1, hcd]
    have hx : ∑ j ∈ F, c j • ((1 : ℝ), p j) = ((1 : ℝ), ∑ j ∈ F, c j • p j) := by
      simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, hc1]
    have hCD := mem_convexHull_image_iff.1 (h C hC D hD
      ⟨convexHull_mono (Set.image_mono hFC) (mem_convexHull_image_iff.2 (hx ▸ mem hc)),
        convexHull_mono (Set.image_mono hGD) (mem_convexHull_image_iff.2 (hx ▸ hcd' ▸ mem hd))⟩)
    have hFD := (subset_of_pos_mem_hull (linearIndepOn_points_iff.2 (h1 C hC).2.1) hFC
      Set.inter_subset_left hc (hx ▸ hCD)).trans Set.inter_subset_right
    have hD := linearIndepOn_points_iff.2 (h1 D hD).2.1
    exact hne (Finset.coe_injective ((subset_of_pos_mem_hull hD hFD hGD hc
      (hcd' ▸ mem hd)).antisymm (subset_of_pos_mem_hull hD hGD hFD hd (hcd' ▸ mem hc))))
  · obtain ⟨F, hF, c, hc, hcx⟩ := exists_subset_pos (mem_convexHull_image_iff.1 hx.1)
    obtain ⟨G, hG, d, hd, hdx⟩ := exists_subset_pos (mem_convexHull_image_iff.1 hx.2)
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
      at hcx hdx
    obtain rfl : F = G := by_contra fun hne =>
      h F G ⟨C, hC, hF⟩ ⟨D, hD, hG⟩ hne c d hc hcx.1 hd hdx.1 (hcx.2.trans hdx.2.symm)
    rw [← hcx.2]
    exact (convex_convexHull ℝ _).sum_mem (fun j hj => (hc j hj).le) hcx.1
      fun j hj => subset_convexHull ℝ _ ⟨j, ⟨hF hj, hG hj⟩, rfl⟩

/-- **Vectors.**  The triangulations and the flips of the points `p j` are those of the vectors
`(1, p j)`, whose triangulations are given by all cells. -/
theorem isFlip_iff_vectors (hA : A.Finite) (hA' : A.Nonempty)
    (hT : ∀ s ∈ T ∪ T', affineSpan ℝ (p '' s) = affineSpan ℝ (p '' A)) [DecidableEq J] :
    (IsTriangulation p A T ∧ IsTriangulation p A T' ∧ ∃ P N, IsFlip p P N T T') ↔
      Published2.VectorConfiguration.IsTriangulation ℝ (fun j => ((1 : ℝ), p j)) A
          {C | ∃ s ∈ T, (C : Set J) ⊆ s} ∧
        Published2.VectorConfiguration.IsTriangulation ℝ (fun j => ((1 : ℝ), p j)) A
          {C | ∃ s ∈ T', (C : Set J) ⊆ s} ∧
        Published2.VectorConfiguration.IsFlip ℝ (fun j => ((1 : ℝ), p j))
          {C | ∃ s ∈ T, (C : Set J) ⊆ s} {C | ∃ s ∈ T', (C : Set J) ⊆ s} := by
  rw [isTriangulation_points_iff hA hA' fun s hs => hT s (Or.inl hs),
    isTriangulation_points_iff hA hA' fun s hs => hT s (Or.inr hs)]
  exact and_congr_right fun h => and_congr_right fun h' => (isFlip_points_iff hA h h').symm

/-- **Several labels.**  A segment with two labels at each end has four triangulations. -/
theorem isTriangulation_twoLabels_iff {T : Set (Set (Fin 4))} :
    IsTriangulation (![0, 0, 1, 1] : Fin 4 → ℝ) Set.univ T ↔
      ∃ a ∈ ({0, 1} : Set (Fin 4)), ∃ b ∈ ({2, 3} : Set (Fin 4)), T = {{a, b}} := by
  set p : Fin 4 → ℝ := ![0, 0, 1, 1] with hp
  have hA : p '' Set.univ = {0, 1} := by
    ext x
    simp [hp, or_comm]
  have h01 (j : Fin 4) : j ∈ ({0, 1} : Set (Fin 4)) ∧ p j = 0 ∨
      j ∈ ({2, 3} : Set (Fin 4)) ∧ p j = 1 := by
    fin_cases j <;> simp [hp]
  constructor
  · rintro ⟨hi, -, h⟩
    rw [RegularFlip.isTriangulation_iff, hA] at h
    obtain ⟨h1, h2, -⟩ := h
    have key (C : Set (Fin 4)) (hC : C ∈ T) (y : ℝ) (hy : y ∈ ({0, 1} : Set ℝ)) :
        ∃ j ∈ C, p j = y := by
      by_contra! hne
      have h3 : affineSpan ℝ (p '' C) ≤ affineSpan ℝ {1 - y} := affineSpan_mono ℝ fun x hx => by
        obtain ⟨j, hj, rfl⟩ := hx
        have := hne j hj
        rcases h01 j with h | h <;> rcases hy with rfl | rfl <;> simp_all
      rw [(h1 _ ⟨C, hC, rfl⟩).2.2] at h3
      have h4 := (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).1 (h3 (subset_affineSpan ℝ _ hy))
      rcases hy with rfl | rfl <;> norm_num at h4
    obtain ⟨_, ⟨C, hC, rfl⟩, -⟩ := Set.mem_iUnion₂.1 (h2 (subset_convexHull ℝ _ (Or.inl rfl)))
    obtain ⟨a, ha, ha0⟩ := key C hC 0 (Or.inl rfl)
    obtain ⟨b, hb, hb1⟩ := key C hC 1 (Or.inr rfl)
    have hD (D : Set (Fin 4)) (hD : D ∈ T) : D = {a, b} := by
      obtain ⟨a', ha', h0⟩ := key D hD 0 (Or.inl rfl)
      obtain ⟨b', hb', h1⟩ := key D hD 1 (Or.inr rfl)
      ext j
      constructor
      · intro hj
        exact (h01 j).imp (fun h => hi ⟨D, hD, hj⟩ ⟨C, hC, ha⟩ (h.2.trans ha0.symm))
          fun h => hi ⟨D, hD, hj⟩ ⟨C, hC, hb⟩ (h.2.trans hb1.symm)
      · rintro (rfl | rfl)
        · rwa [hi ⟨C, hC, ha⟩ ⟨D, hD, ha'⟩ (ha0.trans h0.symm)]
        · rwa [hi ⟨C, hC, hb⟩ ⟨D, hD, hb'⟩ (hb1.trans h1.symm)]
    refine ⟨a, ?_, b, ?_, Set.eq_singleton_iff_unique_mem.2 ⟨hD C hC ▸ hC, hD⟩⟩
    · exact ((h01 a).resolve_right fun h => by simp [h.2] at ha0).1
    · exact ((h01 b).resolve_left fun h => by simp [h.2] at hb1).1
  · rintro ⟨a, ha, b, hb, rfl⟩
    have ha0 : p a = 0 := by rcases ha with rfl | rfl <;> rfl
    have hb1 : p b = 1 := by rcases hb with rfl | rfl <;> rfl
    refine ⟨?_, fun _ _ => Set.subset_univ _, ?_⟩
    · rw [Set.sUnion_singleton]
      rintro i (rfl | rfl) j (rfl | rfl) h <;> first | rfl | simp [ha0, hb1] at h
    · rw [Set.image_singleton, Set.image_pair, ha0, hb1, hA, RegularFlip.isTriangulation_iff]
      simp only [Set.mem_singleton_iff, forall_eq, subset_rfl, true_and, Set.iUnion_iUnion_eq_left,
        Set.inter_self, and_true]
      rw [← Matrix.range_cons_cons_empty 0 1 ![]]
      exact (affineIndependent_of_ne ℝ zero_ne_one).range

/-- The labels of a point do not all count as its triangulation. -/
theorem not_isTriangulation_twoLabels :
    ¬IsTriangulation (fun _ : Bool => (0 : ℝ)) Set.univ {{false}, {true}} := fun h =>
  absurd (h.1 ⟨_, Or.inl rfl, rfl⟩ ⟨_, Or.inr rfl, rfl⟩ rfl) (by decide)

/-- The simplices are given by labels of the configuration. -/
theorem not_isTriangulation_otherLabel :
    ¬IsTriangulation (fun _ : Bool => (0 : ℝ)) {true} {{false}} := fun h =>
  absurd (h.2.1 _ rfl (Set.mem_singleton _)) (by simp)

/-- The sets of all points but one of one part are a triangulation of a circuit. -/
private theorem isTriangulation_circuit (hc : IsCircuit p P N) (hf : (P ∪ N).Finite)
    (hi : Set.InjOn p (P ∪ N)) :
    IsTriangulation p (P ∪ N) {σ | ∃ x ∈ P, σ = (P ∪ N) \ {x}} := by
  have := hf.fintype
  let q : ↥(P ∪ N) → E := fun j => p j
  have hq : Function.Injective q := hi.injective
  have himg {Q : Set J} (hQ : Q ⊆ P ∪ N) : q '' ((↑) ⁻¹' Q) = p '' Q := by
    rw [show q = p ∘ (↑) from rfl, Set.image_comp, Subtype.image_preimage_coe,
      Set.inter_eq_right.mpr hQ]
  have hcq : IsCircuit q ((↑) ⁻¹' P) ((↑) ⁻¹' N) := by
    refine ⟨hc.disjoint.preimage _, ?_, fun x _ => ?_⟩
    · rw [himg Set.subset_union_left, himg Set.subset_union_right]
      exact hc.nonempty_inter
    · let f (y : ↥(((↑) ⁻¹' P ∪ (↑) ⁻¹' N : Set ↥(P ∪ N)) \ {x})) : ↥((P ∪ N) \ {x.1}) :=
        ⟨y.1.1, y.1.2, fun h => y.2.2 (Subtype.ext h)⟩
      exact (hc.affineIndependent x x.2).comp_embedding ⟨f, fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : ↥((P ∪ N) \ {x.1}) => z.1) h))⟩
  have huniv : ((↑) ⁻¹' P ∪ (↑) ⁻¹' N : Set ↥(P ∪ N)) = Set.univ :=
    Set.eq_univ_of_forall fun x => x.2
  obtain ⟨hA, h, h1, h2⟩ := (FlipSanity.isRegularTriangulation_iff hcq huniv hq _).2 (Or.inl rfl)
  have hr : Set.range q = p '' (P ∪ N) := by
    rw [← Set.image_univ, ← himg subset_rfl, Subtype.coe_preimage_self]
  rw [hr] at hA h1 h2
  have hsub : ∀ σ ∈ {σ | ∃ x ∈ P, σ = (P ∪ N) \ {x}}, σ ⊆ P ∪ N := by
    rintro _ ⟨x, -, rfl⟩
    exact Set.sdiff_subset
  refine ⟨hi.mono (Set.sUnion_subset hsub), hsub, ?_⟩
  · have h3 : Set.image p '' {σ | ∃ x ∈ P, σ = (P ∪ N) \ {x}} =
        {F | Geometry.IsLowerFacet (p '' (P ∪ N)) h F} := by
      rw [← h2]
      ext F
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨⟨x, Or.inl hx⟩, hx, ?_⟩
        rw [huniv, ← himg Set.sdiff_subset]
        congr 1
        ext y
        simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
          Subtype.ext_iff, true_and, and_iff_right_iff_imp]
        exact fun _ => y.2
      · rintro ⟨x, hx, rfl⟩
        refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
        rw [huniv, ← himg Set.sdiff_subset]
        congr 1
        ext y
        simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
          Subtype.ext_iff, true_and, and_iff_right_iff_imp]
        exact fun _ => y.2
    rw [h3]
    exact ⟨RegularFlipSanity.isSubdivision_isLowerFacet hA h, h1⟩

/-- **The two triangulations of a circuit** with two parts of two points, or with parts of two and
three points, are connected by a flip. -/
theorem isFlipStep_circuit (hc : IsCircuit p P N) (hi : Set.InjOn p (P ∪ N)) (hP : P.ncard = 2)
    (hN : N.ncard = 2 ∨ N.ncard = 3) :
    IsFlipStep p (P ∪ N) {σ | ∃ x ∈ P, σ = (P ∪ N) \ {x}} {σ | ∃ x ∈ N, σ = (P ∪ N) \ {x}} := by
  have hf : (P ∪ N).Finite := (Set.finite_of_ncard_pos (by omega)).union
    (Set.finite_of_ncard_pos (by omega))
  refine ⟨isTriangulation_circuit hc hf hi, ?_, ?_⟩
  · rw [Set.union_comm] at hi hf ⊢
    exact isTriangulation_circuit (IsCircuit.symm hc) hf hi
  · rcases hN with hN | hN
    · exact Or.inr (Or.inr ⟨P, N, hP, hN, isFlip_circuit hc⟩)
    · exact Or.inl ⟨P, N, hP, hN, isFlip_circuit hc⟩

/-- A flip from a triangulation can be undone by a flip. -/
theorem isFlip_symm (hA : A.Finite) (hT : IsTriangulation p A T) (h : IsFlip p P N T T') :
    IsFlip p N P T' T := by
  obtain ⟨hc, L, hL, hd, hP, rfl⟩ := h
  obtain ⟨y, hy⟩ : P.Nonempty :=
    (convexHull_nonempty_iff.mp (hc.nonempty_inter.mono Set.inter_subset_left)).of_image
  obtain ⟨τ₀, hτ₀⟩ := hL
  have h0 (x : J) (hx : x ∈ P) (τ : Set J) (hτ : τ ∈ L) : (P ∪ N) \ {x} ∪ τ ∈ T :=
    ((hP x hx).symm.subset ⟨τ, hτ, rfl⟩).1
  have hNsub (x : J) (hx : x ∈ P) : N ⊆ (P ∪ N) \ {x} := fun z hz =>
    ⟨Or.inr hz, fun h => hc.disjoint.ne_of_mem hx hz h.symm⟩
  have hPsub (x : J) (hx : x ∈ N) : P ⊆ (P ∪ N) \ {x} := fun z hz =>
    ⟨Or.inl hz, fun h => hc.disjoint.ne_of_mem hz hx h⟩
  have hkeep (σ : Set J) (hσ : σ ∈ T) (x : J) (hx : x ∈ N) : ¬(P ∪ N) \ {x} ⊆ σ := fun h =>
    Published2.VectorConfiguration.not_subset_of_isCircuit hA hT hc hσ (h0 y hy τ₀ hτ₀)
      ((hPsub x hx).trans h) ((hNsub y hy).trans Set.subset_union_left)
  have hTeq : T = {σ | ∃ x ∈ P, ∃ τ ∈ L, σ = (P ∪ N) \ {x} ∪ τ} ∪
      {σ ∈ T | ∀ x ∈ P, ¬(P ∪ N) \ {x} ⊆ σ} := by
    ext σ
    constructor
    · intro hσ
      by_cases h : ∃ x ∈ P, (P ∪ N) \ {x} ⊆ σ
      · obtain ⟨x, hx, h⟩ := h
        obtain ⟨τ, hτ, rfl⟩ := (hP x hx).subset ⟨hσ, h⟩
        exact Or.inl ⟨x, hx, τ, hτ, rfl⟩
      · push Not at h
        exact Or.inr ⟨hσ, h⟩
    · rintro (⟨x, hx, τ, hτ, rfl⟩ | h)
      exacts [h0 x hx τ hτ, h.1]
  have h1 := isFlip_join (IsCircuit.symm hc) ⟨τ₀, hτ₀⟩ (by rwa [Set.union_comm])
    (S := {σ ∈ T | ∀ x ∈ P, ¬(P ∪ N) \ {x} ⊆ σ}) fun σ hσ x hx => by
      rw [Set.union_comm]
      exact hkeep σ hσ.1 x hx
  rw [Set.union_comm N P, ← hTeq, Set.union_comm {σ | ∃ x ∈ N, _}] at h1
  exact h1

/-- **Flips have no direction.** -/
theorem isFlipStep_comm (hA : A.Finite) : IsFlipStep p A T T' ↔ IsFlipStep p A T' T := by
  have key {T T' : Set (Set J)} (h : IsFlipStep p A T T') : IsFlipStep p A T' T := by
    obtain ⟨hT, hT', h | h | ⟨P, N, hP, hN, h⟩⟩ := h
    exacts [⟨hT', hT, Or.inr (Or.inl h)⟩, ⟨hT', hT, Or.inl h⟩,
      ⟨hT', hT, Or.inr (Or.inr ⟨N, P, hN, hP, isFlip_symm hA hT h⟩)⟩]
  exact ⟨key, key⟩

/-- A flip changes the triangulation. -/
theorem not_isFlipStep_self : ¬IsFlipStep p A T T := by
  have key {P N : Set J} (h : IsFlip p P N T T) : False := by
    obtain ⟨hc, L, ⟨τ, hτ⟩, hd, hP, hT⟩ := h
    obtain ⟨y, hy⟩ : P.Nonempty :=
      (convexHull_nonempty_iff.mp (hc.nonempty_inter.mono Set.inter_subset_left)).of_image
    have h1 := ((hP y hy).symm.subset ⟨τ, hτ, rfl⟩).1
    rw [hT] at h1
    obtain h1 | ⟨x, hx, τ', -, h1⟩ := h1
    · exact h1.2 y hy Set.subset_union_left
    · have h2 : y ∈ (P ∪ N) \ {y} ∪ τ := by
        rw [h1]
        exact Or.inl ⟨Or.inl hy, fun h => hc.disjoint.ne_of_mem hy hx h⟩
      rcases h2 with h2 | h2
      exacts [h2.2 rfl, (hd τ hτ).ne_of_mem h2 (Or.inl hy) rfl]
  rintro ⟨-, -, ⟨P, N, -, -, h⟩ | ⟨P, N, -, -, h⟩ | ⟨P, N, -, -, h⟩⟩ <;> exact key h

/-- The points of a circuit belong to the configuration. -/
private theorem subset_of_isFlip (hT : IsTriangulation p A T) (hT' : IsTriangulation p A T')
    (h : IsFlip p P N T T') : P ∪ N ⊆ A := by
  obtain ⟨hc, L, ⟨τ, hτ⟩, hd, hP, rfl⟩ := h
  obtain ⟨x, hx⟩ : P.Nonempty :=
    (convexHull_nonempty_iff.mp (hc.nonempty_inter.mono Set.inter_subset_left)).of_image
  obtain ⟨y, hy⟩ : N.Nonempty :=
    (convexHull_nonempty_iff.mp (hc.nonempty_inter.mono Set.inter_subset_right)).of_image
  have h1 := hT.2.1 _ ((hP x hx).symm.subset ⟨τ, hτ, rfl⟩).1
  have h2 := hT'.2.1 _ (Or.inr ⟨y, hy, τ, hτ, rfl⟩)
  rintro z (hz | hz)
  · exact h2 (Or.inl ⟨Or.inl hz, fun h => hc.disjoint.ne_of_mem hz hy h⟩)
  · exact h1 (Or.inl ⟨Or.inr hz, fun h => hc.disjoint.ne_of_mem hx hz h.symm⟩)

/-- The vertices of a simplex have only one triangulation, and no flip. -/
theorem not_isFlipStep_of_affineIndependent (h : AffineIndependent ℝ fun a : A => p a) :
    ¬IsFlipStep p A T T' := by
  rintro ⟨hT, hT', ⟨P, N, -, -, h1⟩ | ⟨P, N, -, -, h1⟩ | ⟨P, N, -, -, h1⟩⟩
  exacts [IsCircuit.not_affineIndependent h1.1 (subset_of_isFlip hT hT' h1) h,
    IsCircuit.not_affineIndependent h1.1 (subset_of_isFlip hT' hT h1) h,
    IsCircuit.not_affineIndependent h1.1 (subset_of_isFlip hT hT' h1) h]

/-- **The flips in space**: when no point of the configuration lies in the convex hull of others, as
for points on a sphere, every flip between two triangulations is a 2–3 flip, in one of its two
directions, or a 2–2 flip. -/
theorem isFlipStep_of_isFlip [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3) (hA : A.Finite)
    (hconv : ConvexIndependent ℝ fun a : A => p a) (hT : IsTriangulation p A T)
    (hT' : IsTriangulation p A T') (h : IsFlip p P N T T') : IsFlipStep p A T T' := by
  have hsub := subset_of_isFlip hT hT' h
  have hfP : P.Finite := hA.subset (Set.subset_union_left.trans hsub)
  have hfN : N.Finite := hA.subset (Set.subset_union_right.trans hsub)
  have hc := h.1
  have two {P N : Set J} (hc : IsCircuit p P N) (hsub : P ∪ N ⊆ A) (hf : P.Finite) :
      2 ≤ P.ncard := by
    by_contra! h2
    obtain ⟨q, hq, hq'⟩ := hc.nonempty_inter
    obtain ⟨x, hx⟩ : P.Nonempty := (convexHull_nonempty_iff.mp ⟨q, hq⟩).of_image
    have h1 : P = {x} := by
      have h3 := (Set.ncard_pos hf).2 ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := Set.ncard_eq_one.1 (by omega : P.ncard = 1)
      rw [Set.mem_singleton_iff.1 hx]
    rw [h1, Set.image_singleton, convexHull_singleton] at hq
    obtain rfl : q = p x := hq
    have h4 := hconv ((↑) ⁻¹' N) ⟨x, hsub (Or.inl hx)⟩ (by
      rw [show (fun a : A => p a) = p ∘ (↑) from rfl, Set.image_comp, Subtype.image_preimage_coe,
        Set.inter_eq_right.mpr (Set.subset_union_right.trans hsub)]
      exact hq')
    exact hc.disjoint.ne_of_mem hx h4 rfl
  have hP := two hc hsub hfP
  have hN := two (IsCircuit.symm hc) (by rwa [Set.union_comm]) hfN
  have hZ : P.ncard + N.ncard ≤ 5 := by
    obtain ⟨x, hx⟩ : P.Nonempty := (Set.ncard_pos hfP).1 (by omega)
    have := (hfP.union hfN).fintype
    have := ((hfP.union hfN).subset (Set.sdiff_subset (t := {x}))).fintype
    have h1 := (hc.affineIndependent x (Or.inl hx)).card_le_finrank_succ
    have h2 := Submodule.finrank_le
      (vectorSpan ℝ (Set.range fun y : ↥((P ∪ N) \ {x}) => p y))
    have h3 := Set.ncard_sdiff_singleton_add_one (s := P ∪ N) (Or.inl hx) (hfP.union hfN)
    rw [Set.ncard_union_eq hc.disjoint hfP hfN] at h3
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h1
    omega
  refine ⟨hT, hT', ?_⟩
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ : (P.ncard = 2 ∧ N.ncard = 3) ∨
    (N.ncard = 2 ∧ P.ncard = 3) ∨ (P.ncard = 2 ∧ N.ncard = 2) := by omega
  exacts [Or.inl ⟨P, N, h1, h2, h⟩, Or.inr (Or.inl ⟨N, P, h1, h2, isFlip_symm hA hT h⟩),
    Or.inr (Or.inr ⟨P, N, h1, h2, h⟩)]

/-- **The bipyramid**: two tetrahedra with a common triangle and three tetrahedra around the segment
between the apexes are connected by a flip. -/
theorem isFlipStep_bipyramid : IsFlipStep
    (![(0, 0, 1), (0, 0, -1), (1, 0, 0), (0, 1, 0), (-1, -1, 0)] : Fin 5 → ℝ × ℝ × ℝ) Set.univ
    {{1, 2, 3, 4}, {0, 2, 3, 4}} {{0, 1, 3, 4}, {0, 1, 2, 4}, {0, 1, 2, 3}} := by
  have hZ : ({0, 1} ∪ {2, 3, 4} : Set (Fin 5)) = Set.univ := by
    ext j
    fin_cases j <;> simp
  have hi : Function.Injective bipyramid := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [bipyramid] at h ⊢ <;> norm_num at h
  have h0 : (Set.univ : Set (Fin 5)) \ {0} = {1, 2, 3, 4} := by ext j; fin_cases j <;> simp
  have h1 : (Set.univ : Set (Fin 5)) \ {1} = {0, 2, 3, 4} := by ext j; fin_cases j <;> simp
  have h2 : (Set.univ : Set (Fin 5)) \ {2} = {0, 1, 3, 4} := by ext j; fin_cases j <;> simp
  have h3 : (Set.univ : Set (Fin 5)) \ {3} = {0, 1, 2, 4} := by ext j; fin_cases j <;> simp
  have h4 : (Set.univ : Set (Fin 5)) \ {4} = {0, 1, 2, 3} := by ext j; fin_cases j <;> simp
  have h := isFlipStep_circuit isCircuit_bipyramid hi.injOn (Set.ncard_pair (by decide))
    (Or.inr (Set.ncard_eq_three.2 ⟨2, 3, 4, by decide, by decide, by decide, rfl⟩))
  simp only [hZ, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, h0,
    h1, h2, h3, h4] at h
  exact h

/-- The same flip backwards, from three tetrahedra to two. -/
theorem isFlipStep_bipyramid_symm : IsFlipStep
    (![(0, 0, 1), (0, 0, -1), (1, 0, 0), (0, 1, 0), (-1, -1, 0)] : Fin 5 → ℝ × ℝ × ℝ) Set.univ
    {{0, 1, 3, 4}, {0, 1, 2, 4}, {0, 1, 2, 3}} {{1, 2, 3, 4}, {0, 2, 3, 4}} :=
  (isFlipStep_comm Set.finite_univ).1 isFlipStep_bipyramid

/-- **The square** between the two apexes of an octahedron, a configuration of four of its vertices:
the exchange of the diagonal is a flip. -/
theorem isFlipStep_square : IsFlipStep
    (![(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0), (0, 0, 1), (0, 0, -1)] : Fin 6 → ℝ × ℝ × ℝ)
    {0, 1, 2, 3} {{1, 2, 3}, {0, 1, 3}} {{0, 2, 3}, {0, 1, 2}} := by
  have hZ : ({0, 2} ∪ {1, 3} : Set (Fin 6)) = {0, 1, 2, 3} := by
    ext j
    fin_cases j <;> simp
  have hi : Function.Injective octahedron := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [octahedron] at h ⊢ <;> norm_num at h
  have h0 : ({0, 1, 2, 3} : Set (Fin 6)) \ {0} = {1, 2, 3} := by ext j; fin_cases j <;> simp
  have h1 : ({0, 1, 2, 3} : Set (Fin 6)) \ {1} = {0, 2, 3} := by ext j; fin_cases j <;> simp
  have h2 : ({0, 1, 2, 3} : Set (Fin 6)) \ {2} = {0, 1, 3} := by ext j; fin_cases j <;> simp
  have h3 : ({0, 1, 2, 3} : Set (Fin 6)) \ {3} = {0, 1, 2} := by ext j; fin_cases j <;> simp
  have h := isFlipStep_circuit isCircuit_octahedron hi.injOn (Set.ncard_pair (by decide))
    (Or.inl (Set.ncard_pair (by decide)))
  simp only [hZ, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, h0,
    h1, h2, h3] at h
  exact h

end Published3.PointConfiguration.FlipStepSanity
