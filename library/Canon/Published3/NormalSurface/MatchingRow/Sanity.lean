import Canon.Published3.NormalSurface.MatchingRow
import Canon.Published3.SimplicialComplex.Generated
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi

/-!
# The rows of the matching equations: tests

The arc row gives the number of arcs as a product with the vector of disc counts, and it has exactly
two entries `1`, one for a triangle and one for a quadrilateral. The Haken cone consists of the
nonnegative vectors that are orthogonal to the matching rows. The example is two tetrahedra with a
common triangle.
-/

namespace Published3.MatchingRowSanity

open NormalSurface Finset

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- The product of the arc row with the disc counts of a surface is its number of arcs. -/
theorem sum_arcRow [Fintype {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}]
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ)
    (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n)) (u : Fin n) :
    ∑ p, (arcRow K s F u p : ℝ) * x p = arcCount K x s F u := by
  simp only [arcRow, arcCount, Int.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with h
  · simp [Pi.single_apply]
  · simp

/-- The Haken cone is cut out by the matching rows. -/
theorem mem_hakenCone_iff [Fintype {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}]
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ) :
    x ∈ hakenCone K ↔ (∀ p, 0 ≤ x p) ∧ ∀ r ∈ matchingRows K, ∑ p, (r p : ℝ) * x p = 0 := by
  refine and_congr_right fun _ => ⟨?_, fun h s t F hF hs ht u hu => ?_⟩
  · rintro h r ⟨s, t, F, u, hF, hs, ht, hu, rfl⟩
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib, sum_arcRow,
      h s t F hF hs ht u hu, sub_self]
  · have := h _ ⟨s, t, F, u, hF, hs, ht, hu, rfl⟩
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib, sum_arcRow] at this
    exact sub_eq_zero.1 this

/-- The disc types of a tetrahedron in terms of those of the standard one. -/
theorem discCut_eq_map {s : Finset (Fin n)} (h : s.card = 4) (k : Fin 7) :
    discCut s k = (discCut univ k).map (s.orderEmbOfFin h).toEmbedding := by
  have hr : ∀ i, (s.filter fun w => w < s.orderEmbOfFin h i).card =
      ((univ : Finset (Fin 4)).filter fun j => j < i).card := fun i => by
    rw [← card_map (s.orderEmbOfFin h).toEmbedding]
    congr 1
    ext w
    simp only [mem_filter, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨hw, hi⟩
      obtain ⟨j, rfl⟩ : w ∈ Set.range (s.orderEmbOfFin h) := by simpa using hw
      exact ⟨j, (s.orderEmbOfFin h).lt_iff_lt.1 hi, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨s.orderEmbOfFin_mem h j, (s.orderEmbOfFin h).lt_iff_lt.2 hj⟩
  ext v
  simp only [discCut, mem_filter, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨hv, hk⟩
    obtain ⟨i, rfl⟩ : v ∈ Set.range (s.orderEmbOfFin h) := by simpa using hv
    exact ⟨i, hr i ▸ hk, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨s.orderEmbOfFin_mem h i, (hr i).symm ▸ hi⟩

/-- At each corner of each face of a tetrahedron there are arcs on discs of exactly two types, a
triangle and a quadrilateral, with one arc on each disc. -/
theorem arcRow_eq_single (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) {F : Finset (Fin n)}
    (hF : F.card = 3) (hs : F ⊆ s.1) {u : Fin n} (hu : u ∈ F) :
    ∃ k l : Fin 7, k < 4 ∧ 4 ≤ l ∧ arcRow K s F u = Pi.single (s, k) 1 + Pi.single (s, l) 1 := by
  obtain ⟨s, hsK, h⟩ := s
  set e := (s.orderEmbOfFin h).toEmbedding
  obtain ⟨F, rfl⟩ : ∃ F' : Finset (Fin 4), F = F'.map e := by
    refine ⟨univ.filter fun i => e i ∈ F, ?_⟩
    ext w
    simp only [mem_map, mem_filter, mem_univ, true_and]
    refine ⟨fun hw => ?_, fun ⟨i, hi, hiw⟩ => hiw ▸ hi⟩
    obtain ⟨i, rfl⟩ : w ∈ Set.range (s.orderEmbOfFin h) := by simpa using hs hw
    exact ⟨i, hw, rfl⟩
  obtain ⟨u, hu', rfl⟩ := mem_map.1 hu
  rw [card_map] at hF
  obtain ⟨k, l, hk, hl, hkl⟩ := (by decide : ∀ F : Finset (Fin 4), F.card = 3 → ∀ u ∈ F,
    ∃ k l : Fin 7, k < 4 ∧ 4 ≤ l ∧ ∀ m, (discCut univ m ∩ F = {u} ∨ F \ discCut univ m = {u}) ↔
      m = k ∨ m = l) F hF u hu'
  refine ⟨k, l, hk, hl, funext fun p => ?_⟩
  have hne : k ≠ l := fun e => absurd (e ▸ hk) (not_lt.2 hl)
  have hc : ∀ m, (discCut s m ∩ F.map e = {e u} ∨ F.map e \ discCut s m = {e u}) ↔
      m = k ∨ m = l := fun m => by
    rw [← hkl m, discCut_eq_map h, ← map_inter, ← map_sdiff, ← map_singleton, map_inj, map_inj]
  simp only [arcRow, arcCount, hc, Pi.add_apply, Pi.single_comm p]
  rw [← sum_filter, show univ.filter (fun m => m = k ∨ m = l) = {k, l} by ext; simp, sum_pair hne]

/-- A single tetrahedron has no matching equations: its only matching row is zero. -/
theorem matchingRows_top : matchingRows (⊤ : AbstractSimplicialComplex (Fin 4)) = {0} := by
  have hs (s : {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧ s.card = 4}) :
      s.1 = univ := card_eq_iff_eq_univ _ |>.1 s.2.2
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ?_)
  · rintro r ⟨s, t, F, u, -, -, -, -, rfl⟩
    rw [Subtype.ext ((hs s).trans (hs t).symm), sub_self]
    rfl
  · let s : {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧ s.card = 4} :=
      ⟨univ, ⟨0, mem_univ 0⟩, rfl⟩
    exact ⟨s, s, {0, 1, 2}, 0, rfl, subset_univ _, subset_univ _, by decide, (sub_self _).symm⟩

/-- The complex of the example: two tetrahedra with the common triangle `{1, 2, 3}`. -/
def twoTetrahedra : AbstractSimplicialComplex (Fin 5) :=
  generatedComplex {({0, 1, 2, 3} : Finset (Fin 5)), {1, 2, 3, 4}}

/-- The matching equation of the example at the corner `1`. In the first tetrahedron the triangle at
`1` and the quadrilateral between `0, 1` and `2, 3` have an arc there, in the second the triangle at
`1` and the quadrilateral between `1, 4` and `2, 3`. -/
theorem mem_matchingRows_twoTetrahedra
    (s t : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4})
    (hs : s.1 = {0, 1, 2, 3}) (ht : t.1 = {1, 2, 3, 4}) :
    Pi.single (s, 1) 1 + Pi.single (s, 4) 1 - (Pi.single (t, 0) 1 + Pi.single (t, 6) 1) ∈
      matchingRows twoTetrahedra := by
  refine ⟨s, t, {1, 2, 3}, 1, rfl, hs ▸ by decide, ht ▸ by decide, by decide, ?_⟩
  congr 1 <;> funext p
  · rw [arcRow, arcCount, hs, Fin.sum_univ_seven, if_neg (by decide), if_pos (by decide),
      if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide),
      if_neg (by decide), Pi.single_comm p, Pi.single_comm p]
    simp
  · rw [arcRow, arcCount, ht, Fin.sum_univ_seven, if_pos (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_pos (by decide), Pi.single_comm p, Pi.single_comm p]
    simp

end Published3.MatchingRowSanity
