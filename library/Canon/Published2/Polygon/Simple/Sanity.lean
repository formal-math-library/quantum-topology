import Canon.Knot.Polygonal
import Canon.Lemmas.Links2.PlanePolygon.EdgePath
import Canon.Published2.Polygon.Simple
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Tests for simple polygons
-/

namespace Published2.Polygon.SimpleSanity

open Set Complex

section General

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {n : ℕ}

/-! ### Simple polygons are those that run through no point twice -/

/-- A polygon is simple exactly if it has a vertex and the path that runs through its edges one
after the other, each from its start, included, to its end, left out, passes through no point
twice. -/
theorem isSimple_iff_injOn (p : Polygon P n) :
    IsSimple p ↔ n ≠ 0 ∧
      InjOn (fun x : Fin n × ℝ => p.edgePath ℝ x.1 x.2) (univ ×ˢ Ico (0 : ℝ) 1) :=
  isSimple_iff_injOn_edgePath

/-- Polygonal knots are the boundaries of simple polygons. -/
theorem isPolygonal_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) :
    Knot.IsPolygonal K ↔ ∃ (n : ℕ) (p : Polygon E n), IsSimple p ∧ p.boundary ℝ = K := by
  have key : ∀ (n : ℕ) (v : Fin (n + 1) → E), Knot.polygonPath v =
      fun x : Fin (n + 1) × ℝ => (Polygon.mk v).edgePath ℝ x.1 x.2 := fun n v => by
    funext x
    simp [Knot.polygonPath, Polygon.edgePath, finRotate_apply]
  constructor
  · rintro ⟨n, v, h, rfl⟩
    rw [key] at h ⊢
    exact ⟨n + 1, ⟨v⟩, (isSimple_iff_injOn _).2 ⟨n.succ_ne_zero, h⟩, boundary_eq_image _⟩
  · rintro ⟨n, p, hp, rfl⟩
    obtain ⟨h0, h⟩ := (isSimple_iff_injOn _).1 hp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact ⟨m, p.vertices, by rwa [key], by rw [key, boundary_eq_image]⟩

/-- A polygon with at least three vertices has three different vertices in a row. -/
theorem finRotate_ne (hn : 3 ≤ n) (i : Fin n) :
    finRotate n i ≠ i ∧ finRotate n (finRotate n i) ≠ i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [finRotate_apply, finRotate_apply, add_assoc, ne_eq, add_eq_left, ne_eq, add_eq_left]
  exact ⟨Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < n + 3 by omega)])⟩

/-- A polygon with at least three vertices is simple exactly when no edge is a point, two edges that
follow each other have only their common vertex in common, and all other edges are disjoint. -/
theorem isSimple_iff_edgeSet (hn : 3 ≤ n) (p : Polygon P n) :
    IsSimple p ↔ p.HasNondegenerateEdges ∧
      (∀ i, p.edgeSet ℝ i ∩ p.edgeSet ℝ (finRotate n i) = {p (finRotate n i)}) ∧
        ∀ i j, i ≠ j → finRotate n i ≠ j → finRotate n j ≠ i →
          Disjoint (p.edgeSet ℝ i) (p.edgeSet ℝ j) := by
  have h0 : ∀ i, p.edgePath ℝ i 0 = p i := fun i => AffineMap.lineMap_apply_zero _ _
  have h1 : ∀ i, p.edgePath ℝ i 1 = p (finRotate n i) := fun i => AffineMap.lineMap_apply_one _ _
  rw [isSimple_iff_injOn, and_iff_right (by omega)]
  constructor
  · intro h
    have key : ∀ {i j a b}, a ∈ Ico (0 : ℝ) 1 → b ∈ Ico (0 : ℝ) 1 →
        p.edgePath ℝ i a = p.edgePath ℝ j b → i = j ∧ a = b := fun {i j a b} ha hb hab =>
      Prod.ext_iff.1 (@h (i, a) ⟨mem_univ _, ha⟩ (j, b) ⟨mem_univ _, hb⟩ hab)
    have hI : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
    have key' : ∀ {i j a b}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        p.edgePath ℝ i a = p.edgePath ℝ j b → i = j ∨ (finRotate n i = j ∧ a = 1 ∧ b = 0) ∨
          (finRotate n j = i ∧ b = 1 ∧ a = 0) := by
      intro i j a b ha hb hab
      rcases ha.2.lt_or_eq with ha1 | rfl <;> rcases hb.2.lt_or_eq with hb1 | rfl
      · exact Or.inl (key ⟨ha.1, ha1⟩ ⟨hb.1, hb1⟩ hab).1
      · rw [h1, ← h0] at hab
        obtain ⟨h2, h3⟩ := key ⟨ha.1, ha1⟩ hI hab
        exact Or.inr (Or.inr ⟨h2.symm, rfl, h3⟩)
      · rw [h1, ← h0] at hab
        obtain ⟨h2, h3⟩ := key hI ⟨hb.1, hb1⟩ hab
        exact Or.inr (Or.inl ⟨h2, rfl, h3.symm⟩)
      · rw [h1, h1, ← h0, ← h0] at hab
        exact Or.inl ((finRotate n).injective (key hI hI hab).1)
    refine ⟨fun i hi => ?_, fun i => ?_, fun i j hij hij' hji => ?_⟩
    · rw [← h0, ← h0] at hi
      exact (finRotate_ne hn i).1 (key hI hI hi).1.symm
    · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨1, ⟨zero_le_one, le_rfl⟩, h1 i⟩,
        ⟨0, ⟨le_rfl, zero_le_one⟩, h0 _⟩⟩)
      rintro x ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
      rcases key' ha hb hab.symm with h2 | ⟨-, rfl, -⟩ | ⟨h2, -⟩
      · exact absurd h2.symm (finRotate_ne hn i).1
      · exact h1 i
      · exact absurd h2 (finRotate_ne hn i).2
    · refine disjoint_left.2 ?_
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      rcases key' ha hb hab.symm with h2 | ⟨h2, -⟩ | ⟨h2, -⟩ <;> contradiction
  · rintro ⟨hne, hnext, hdisj⟩
    have key : ∀ {i a b}, a ∈ Ico (0 : ℝ) 1 → b ∈ Ico (0 : ℝ) 1 →
        p.edgePath ℝ i a ≠ p.edgePath ℝ (finRotate n i) b := fun {i a b} ha hb hab => by
      have h2 : p.edgePath ℝ i a ∈ ({p (finRotate n i)} : Set P) :=
        hnext i ▸ ⟨⟨a, Ico_subset_Icc_self ha, rfl⟩, b, Ico_subset_Icc_self hb, hab.symm⟩
      have h3 : p.edgePath ℝ i a = p.edgePath ℝ i 1 := h2.trans (h1 i).symm
      exact ha.2.ne (AffineMap.lineMap_injective ℝ (hne i) h3)
    rintro ⟨i, a⟩ ⟨-, ha⟩ ⟨j, b⟩ ⟨-, hb⟩ hab
    by_cases hij : i = j
    · subst hij
      exact congrArg (Prod.mk i) (AffineMap.lineMap_injective ℝ (hne i) hab)
    · by_cases h2 : finRotate n i = j
      · subst h2
        exact (key ha hb hab).elim
      · by_cases h3 : finRotate n j = i
        · subst h3
          exact (key hb ha hab.symm).elim
        · exact (disjoint_left.1 (hdisj i j hij h2 h3) ⟨a, Ico_subset_Icc_self ha, rfl⟩
            ⟨b, Ico_subset_Icc_self hb, hab.symm⟩).elim

/-- A polygon with at least three vertices is simple if its vertices are independent. -/
theorem isSimple_of_affineIndependent (hn : 3 ≤ n) {p : Polygon P n}
    (h : AffineIndependent ℝ p.vertices) : IsSimple p := by
  refine (isSimple_iff_injOn p).2 ⟨by omega, ?_⟩
  rintro ⟨i, a⟩ ⟨-, ha⟩ ⟨j, b⟩ ⟨-, hb⟩ hab
  have key := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ p.vertices).1 h
    (Finset.affineCombinationLineMapWeights i (finRotate n i) a)
    (Finset.affineCombinationLineMapWeights j (finRotate n j) b)
    (Finset.sum_affineCombinationLineMapWeights _ (Finset.mem_univ _) (Finset.mem_univ _) _)
    (Finset.sum_affineCombinationLineMapWeights _ (Finset.mem_univ _) (Finset.mem_univ _) _)
    (by
      rw [Finset.univ.affineCombination_affineCombinationLineMapWeights _ (Finset.mem_univ _)
        (Finset.mem_univ _), Finset.univ.affineCombination_affineCombinationLineMapWeights _
        (Finset.mem_univ _) (Finset.mem_univ _)]
      exact hab)
  have hi := (finRotate_ne hn i).1
  have hj := (finRotate_ne hn j).1
  by_cases hij : i = j
  · subst hij
    have h1 := congrFun key (finRotate n i)
    rw [Finset.affineCombinationLineMapWeights_apply_right hi.symm,
      Finset.affineCombinationLineMapWeights_apply_right hi.symm] at h1
    rw [h1]
  · exfalso
    have h1 := congrFun key i
    have h2 := congrFun key j
    rw [Finset.affineCombinationLineMapWeights_apply_left hi.symm] at h1
    rw [Finset.affineCombinationLineMapWeights_apply_left hj.symm] at h2
    have h3 : i = finRotate n j := by
      by_contra h3
      rw [Finset.affineCombinationLineMapWeights_apply_of_ne hij h3] at h1
      exact ha.2.ne (sub_eq_zero.1 h1).symm
    have h4 : j = finRotate n i := by
      by_contra h4
      rw [Finset.affineCombinationLineMapWeights_apply_of_ne (Ne.symm hij) h4] at h2
      exact hb.2.ne (sub_eq_zero.1 h2.symm).symm
    exact (finRotate_ne hn i).2 (h4 ▸ h3.symm)

/-! ### Triangles -/

/-- A triangle is simple exactly if its corners do not lie on a line. -/
theorem isSimple_triangle_iff (p : Polygon P 3) :
    IsSimple p ↔ AffineIndependent ℝ p.vertices := by
  constructor
  · rintro ⟨-, hv, hi⟩
    rw [affineIndependent_iff_not_collinear]
    intro h
    have key : ∀ i j k : Fin 3, finRotate 3 i = j → finRotate 3 j = k → finRotate 3 k = i →
        i ≠ k → j ≠ k → j ≠ i → ¬ Wbtw ℝ (p i) (p j) (p k) := by
      rintro i _ _ rfl rfl hi' hik hjk hji hw
      have h1 := hi i _ hik ⟨right_mem_affineSegment ℝ _ _, by
        rwa [Polygon.edgeSet, affineSegment_comm, hi']⟩
      rw [hi'] at h1
      rcases h1.2 with h2 | h2
      exacts [hjk (hv h2), hji (hv h2)]
    have hr : range p.vertices = {p 0, p 1, p 2} := by
      ext x; simp [Fin.exists_fin_succ, eq_comm]
    rw [hr] at h
    rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
    · exact key 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
    · exact key 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
    · exact key 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
  · intro h
    refine ⟨le_rfl, h.injective, fun i j hij x hx => ?_⟩
    have hsub : ∀ i : Fin 3, p.edgeSet ℝ i ⊆ affineSpan ℝ (p.vertices '' {i, finRotate 3 i}) := by
      rintro i _ ⟨t, -, rfl⟩
      rw [image_pair]
      exact AffineMap.lineMap_mem_affineSpan_pair ..
    have h1 : x ∈ affineSpan ℝ (p.vertices '' ({i, finRotate 3 i} ∩ {j, finRotate 3 j})) := by
      rw [← h.inf_affineSpan_eq_affineSpan_inter]
      exact ⟨hsub i hx.1, hsub j hx.2⟩
    have h2 : ∀ i j : Fin 3, i ≠ j → ∃ k, ({i, finRotate 3 i} ∩ {j, finRotate 3 j} : Finset (Fin 3)) = {k} := by
      decide
    obtain ⟨k, hk⟩ := h2 i j hij
    have hk' : ({i, finRotate 3 i} ∩ {j, finRotate 3 j} : Set (Fin 3)) = {k} := by
      simpa only [Finset.coe_inter, Finset.coe_insert, Finset.coe_singleton] using
        congrArg (fun s : Finset (Fin 3) => (s : Set (Fin 3))) hk
    rw [hk', image_singleton, AffineSubspace.mem_affineSpan_singleton] at h1
    subst h1
    have hk2 : k ∈ ({i, finRotate 3 i} ∩ {j, finRotate 3 j} : Set (Fin 3)) := hk' ▸ rfl
    simpa [h.injective.eq_iff] using hk2

end General

/-! ### Polygons in the plane -/

/-- The unit square is simple. -/
theorem isSimple_square : IsSimple (Polygon.mk ![0, 1, 1 + I, I]) := by
  refine (isSimple_iff_injOn _).2 ⟨by norm_num, ?_⟩
  rintro ⟨i, s⟩ ⟨-, hs0, hs1⟩ ⟨j, t⟩ ⟨-, ht0, ht1⟩ h
  simp only at hs0 hs1 ht0 ht1 h
  fin_cases i <;> fin_cases j <;>
    simp [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply, Complex.ext_iff] at h ⊢ <;>
    first | exact h | linarith [h.1, h.2]

/-- A triangle remains simple when the midpoint of a side is added to its vertices: a simple polygon
may have a straight angle. -/
theorem isSimple_straight : IsSimple (Polygon.mk ![-1, 0, 1, I]) := by
  refine (isSimple_iff_injOn _).2 ⟨by norm_num, ?_⟩
  rintro ⟨i, s⟩ ⟨-, hs0, hs1⟩ ⟨j, t⟩ ⟨-, ht0, ht1⟩ h
  simp only at hs0 hs1 ht0 ht1 h
  fin_cases i <;> fin_cases j <;>
    simp [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply, Complex.ext_iff] at h ⊢ <;>
    first | exact h | linarith

/-- A single point, which is a closed polygon with one vertex, is not simple. -/
theorem not_isSimple_point : ¬ IsSimple (Polygon.mk ![(0 : ℂ)]) := fun h =>
  absurd h.three_le (by norm_num)

/-- With its corners in a wrong order, so that two sides cross, the square is not simple. -/
theorem not_isSimple_crossed : ¬ IsSimple (Polygon.mk ![0, 1 + I, 1, I]) := fun h => by
  have := @((isSimple_iff_injOn _).1 h).2 (0, 1 / 2) ⟨trivial, by norm_num⟩ (2, 1 / 2)
    ⟨trivial, by norm_num⟩ (by
      simp [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply, Complex.ext_iff]; norm_num)
  simp at this

/-- A polygon that touches one of its sides with a vertex is not simple. -/
theorem not_isSimple_touching : ¬ IsSimple (Polygon.mk ![0, 2, 2 + I, 1, I]) := fun h => by
  have := @((isSimple_iff_injOn _).1 h).2 (0, 1 / 2) ⟨trivial, by norm_num⟩ (3, 0)
    ⟨trivial, by norm_num⟩ (by
      simp [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply])
  simp at this

/-- Two triangles with a common corner, run through one after the other, are no simple polygon. -/
theorem not_isSimple_figureEight :
    ¬ IsSimple (Polygon.mk ![0, 2 - I, 2 + I, 0, -2 - I, -2 + I]) := fun h =>
  absurd (@IsSimple.injective _ _ _ _ _ _ _ h 0 3 rfl) (by decide)

end Published2.Polygon.SimpleSanity
