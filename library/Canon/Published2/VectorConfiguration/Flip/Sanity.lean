import Canon.Lemmas.Links2.VectorConfiguration.Points
import Canon.Published2.VectorConfiguration.Flip
import Canon.Published2.VectorConfiguration.Triangulation.Sanity

/-!
# Tests for flips of triangulations of vector configurations

For the vectors `(1, p j)` of a point configuration the circuits and flips are those of the points.
-/

namespace Published2.VectorConfiguration.FlipTest

section General

variable {𝕜 J V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [DecidableEq J] {v : J → V} {A : Set J} {T T' : Set (Finset J)}
  {P N : Finset J}

omit [IsStrictOrderedRing 𝕜] in
/-- The two parts of a circuit can be exchanged. -/
theorem isCircuit_symm (h : IsCircuit 𝕜 v P N) : IsCircuit 𝕜 v N P := by
  obtain ⟨h₁, h₂, ⟨c, hc, h₃⟩, h₄⟩ := h
  rw [Finset.union_comm] at h₁ h₄ hc
  exact ⟨h₁, h₂.symm, ⟨c, hc, h₃.symm⟩, h₄⟩

/-- A flip turns a triangulation into a triangulation. -/
theorem isTriangulation_of_isFlip (h : IsFlip 𝕜 v T T') (hT : IsTriangulation 𝕜 v A T)
    (hA : ∀ C ∈ T', (C : Set J) ⊆ A) : IsTriangulation 𝕜 v A T' :=
  h.isTriangulation hT hA

/-- The two parts of a circuit are not both cells of a triangulation. -/
theorem not_mem_of_isCircuit (h : IsCircuit 𝕜 v P N) (hN : N.Nonempty)
    (hT : IsTriangulation 𝕜 v A T) (hPT : P ∈ T) : N ∉ T :=
  h.notMem hN hT hPT

/-- A flip of a triangulation can be undone by a flip. -/
theorem isFlip_symm (h : IsFlip 𝕜 v T T') (hT : IsTriangulation 𝕜 v A T) : IsFlip 𝕜 v T' T := by
  obtain ⟨P, N, L, hc, hN, hNT, hL, h₁, rfl⟩ := h
  obtain ⟨Q, hQ, E, hE, hE'⟩ := (h₁ ▸ ⟨hNT, subset_rfl⟩ :
    N ∈ {C | ∃ Q ⊂ P, ∃ E ∈ L, C = N ∪ Q ∪ E})
  have hE₀ : E = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦
    Finset.disjoint_left.1 (hL E hE) hj
      (Finset.mem_union_right _ (hE' ▸ Finset.mem_union_right _ hj))
  have hP : P.Nonempty := Finset.empty_ssubset.1 ((Finset.empty_subset Q).trans_ssubset hQ)
  have hPT {C} (hC : C ∈ T) : ¬P ⊆ C := fun h ↦
    not_mem_of_isCircuit hc hN hT (hT.mem_of_subset C hC P h) hNT
  subst hE₀
  refine ⟨N, P, L, isCircuit_symm hc, hP, .inr ⟨∅, Finset.empty_ssubset.2 hN, ∅, hE, by simp⟩,
    by rwa [Finset.union_comm], ?_, ?_⟩
  · ext C
    constructor
    · rintro ⟨⟨hC, -⟩ | hC, hPC⟩
      exacts [(hPT hC hPC).elim, hC]
    · rintro ⟨M, hM, E, hE, rfl⟩
      exact ⟨.inr ⟨M, hM, E, hE, rfl⟩, by rw [Finset.union_assoc]; exact Finset.subset_union_left⟩
  · ext C
    constructor
    · intro hC
      by_cases hNC : N ⊆ C
      · exact .inr (h₁ ▸ ⟨hC, hNC⟩ : C ∈ {C | ∃ Q ⊂ P, ∃ E ∈ L, C = N ∪ Q ∪ E})
      · exact .inl ⟨.inl ⟨hC, hNC⟩, hPT hC⟩
    · rintro (⟨⟨hC, -⟩ | ⟨M, -, E, -, rfl⟩, hPC⟩ | hC)
      · exact hC
      · exact (hPC (by rw [Finset.union_assoc]; exact Finset.subset_union_left)).elim
      · exact (h₁.symm ▸ hC : C ∈ {C ∈ T | N ⊆ C}).1

omit [IsStrictOrderedRing 𝕜] in
/-- A flip changes the triangulation. -/
theorem ne_of_isFlip (h : IsFlip 𝕜 v T T') : T ≠ T' := by
  obtain ⟨P, N, L, hc, -, hNT, -, h₁, rfl⟩ := h
  obtain ⟨Q, hQ, -⟩ := (h₁ ▸ ⟨hNT, subset_rfl⟩ :
    N ∈ {C | ∃ Q ⊂ P, ∃ E ∈ L, C = N ∪ Q ∪ E})
  obtain ⟨p, hp⟩ := Finset.empty_ssubset.1 ((Finset.empty_subset Q).trans_ssubset hQ)
  intro h
  rw [h] at hNT
  obtain ⟨-, h⟩ | ⟨M, -, E, -, h⟩ := hNT
  · exact h subset_rfl
  · exact Finset.disjoint_left.1 hc.disjoint hp (h ▸ by simp [hp])

omit [IsStrictOrderedRing 𝕜] in
/-- A **2-2 flip**: in a quadrilateral with the corners `a`, `b`, `c`, `d` the two triangles on the
diagonal `bd` are replaced by the two triangles on the diagonal `ac`. -/
theorem isFlip_quadrilateral {a b c d : J} (hac : a ≠ c) (hbd : b ≠ d)
    (h : IsCircuit 𝕜 v {a, c} {b, d})
    (hT : {C ∈ T | {b, d} ⊆ C} = {{b, d}, {a, b, d}, {b, c, d}}) :
    IsFlip 𝕜 v T ({C ∈ T | ¬{b, d} ⊆ C} ∪ {{a, c}, {a, b, c}, {a, c, d}}) := by
  have key {x y : J} (hxy : x ≠ y) (Q : Finset J) : Q ⊂ {x, y} ↔ Q = ∅ ∨ Q = {x} ∨ Q = {y} := by
    constructor
    · intro h
      have h' : (Q : Set J) ⊆ {x, y} := fun j hj ↦ by simpa using h.1 hj
      obtain h' | h' | h' | h' := Set.subset_pair_iff_eq.1 h'
      · exact .inl (by exact_mod_cast h')
      · exact .inr (.inl (by exact_mod_cast h'))
      · exact .inr (.inr (by exact_mod_cast h'))
      · exact (h.ne (by exact_mod_cast h')).elim
    · rintro (rfl | rfl | rfl)
      · simp
      · exact ⟨by simp, fun h ↦ hxy.symm (Finset.mem_singleton.1 (h (by simp)))⟩
      · exact ⟨by simp, fun h ↦ hxy (Finset.mem_singleton.1 (h (by simp)))⟩
  have e {x y z : J} : ({x, y} ∪ {z} : Finset J) = {z, x, y} := by
    rw [Finset.union_comm, Finset.insert_eq z]
  refine ⟨{a, c}, {b, d}, {∅}, h, by simp, ?_, by simp, ?_, ?_⟩
  · exact (hT.symm ▸ .inl rfl : {b, d} ∈ {C ∈ T | {b, d} ⊆ C}).1
  · rw [hT]
    ext C
    simp only [key hac, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      exists_eq_left, or_and_right, exists_or, Finset.union_empty]
    rw [e, e, Finset.insert_comm c b]
  · congr 1
    ext C
    simp only [key hbd, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      exists_eq_left, or_and_right, exists_or, Finset.union_empty]
    rw [e, e, Finset.insert_comm b a, Finset.insert_comm d a, Finset.pair_comm d c]

end General

section Points

variable {J E : Type*} [DecidableEq J] [AddCommGroup E] [Module ℝ E] {p : J → E}

/-- **The circuits of a point configuration** are those of the vectors `(1, p j)`. -/
theorem isCircuit_points_iff {P N : Finset J} : IsCircuit ℝ (fun j => ((1 : ℝ), p j)) P N ↔
    Published3.PointConfiguration.IsCircuit p (P : Set J) N :=
  VectorConfiguration.isCircuit_points_iff

/-- **The flips of a point configuration** are those of the vectors `(1, p j)`.  The triangulations
of the points are given by their maximal simplices, those of the vectors by all cells. -/
theorem isFlip_points_iff {A : Set J} {T T' : Set (Set J)} (hA : A.Finite)
    (hT : Published3.PointConfiguration.IsTriangulation p A T)
    (hT' : Published3.PointConfiguration.IsTriangulation p A T') :
    IsFlip ℝ (fun j => ((1 : ℝ), p j)) {C | ∃ s ∈ T, (C : Set J) ⊆ s}
        {C | ∃ s ∈ T', (C : Set J) ⊆ s} ↔
      ∃ P N, Published3.PointConfiguration.IsFlip p P N T T' :=
  VectorConfiguration.isFlip_points_iff hA hT hT'

end Points

/-- The middle one of the three vectors is the sum of the other two. -/
theorem isCircuit_three : IsCircuit ℚ three {1} {0, 2} where
  nonempty := by simp
  disjoint := by decide
  exists_sum_eq := ⟨1, by simp, by simp [three]⟩
  linearIndepOn C hC := by
    obtain ⟨i, hi, hiC⟩ := Finset.exists_of_ssubset hC
    exact linearIndepOn_three hiC

/-- Linearly independent vectors do not form a circuit. -/
theorem not_isCircuit_three : ¬IsCircuit ℚ three {0} {2} := by
  rintro ⟨-, -, ⟨c, hc, h⟩, -⟩
  have h₀ := hc 0 (by simp)
  rw [Finset.sum_singleton, Finset.sum_singleton] at h
  have := congrArg Prod.fst h
  simp [three] at this
  exact h₀.ne' this

/-- The empty set is not a circuit. -/
theorem not_isCircuit_empty : ¬IsCircuit ℚ three ∅ ∅ := fun h ↦ by
  simpa using h.nonempty

/-- Putting in the middle vector is a flip of the two triangulations of the quadrant. -/
theorem isFlip_three : IsFlip ℚ three {C | C ⊆ {0, 2}} {C | C ⊆ {0, 1} ∨ C ⊆ {1, 2}} := by
  refine ⟨{1}, {0, 2}, {∅}, isCircuit_three, by simp, by simp, by simp, ?_, ?_⟩
  · ext C
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
    revert C
    decide
  · ext C
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, exists_eq_left]
    revert C
    decide

/-- A triangulation is not a flip of itself. -/
theorem not_isFlip_three : ¬IsFlip ℚ three {C | C ⊆ {0, 2}} {C | C ⊆ {0, 2}} := fun h ↦
  ne_of_isFlip h rfl

/-- The two triangulations of the quadrant are neighbours in the flip graph. -/
theorem adj_three : ∃ (h : IsTriangulation ℚ three Set.univ {C | C ⊆ {0, 2}})
    (h' : IsTriangulation ℚ three Set.univ {C | C ⊆ {0, 1} ∨ C ⊆ {1, 2}}),
    (flipGraph ℚ three Set.univ).Adj ⟨_, h⟩ ⟨_, h'⟩ :=
  ⟨Triangulation.Sanity.isTriangulation_three_coarse, Triangulation.Sanity.isTriangulation_three,
    fun h ↦ ne_of_isFlip isFlip_three (congrArg Subtype.val h), .inl isFlip_three⟩

/-- The vectors of the four corners of a square. -/
def square : Fin 4 → ℚ × ℚ × ℚ := ![(1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 0, 1)]

/-- The diagonals of a square form a circuit. -/
theorem isCircuit_square : IsCircuit ℚ square {0, 2} {1, 3} where
  nonempty := by simp
  disjoint := by decide
  exists_sum_eq := ⟨1, by simp, by simp [square]⟩
  linearIndepOn C hC := by
    obtain ⟨i, -, hiC⟩ := Finset.exists_of_ssubset hC
    refine linearIndepOn_finset_iff.2 fun c hc j hj ↦ ?_
    let d (j : Fin 4) : ℚ := if j ∈ C then c j else 0
    have hd : ∑ j ∈ C, c j • square j = ∑ j, d j • square j := by
      simp [d, ite_smul, Finset.sum_ite_mem]
    have hi : d i = 0 := if_neg hiC
    have hj : d j = c j := if_pos hj
    rw [hd, Fin.sum_univ_four] at hc
    simp only [square, Matrix.cons_val, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      Prod.mk_add_mk, Prod.mk_eq_zero, add_zero, zero_add] at hc
    obtain ⟨h₁, h₂, h₃⟩ := hc
    rw [← hj]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue] at hi ⊢ <;> linarith

/-- The two diagonals of a square are exchanged by a flip. -/
theorem isFlip_square : IsFlip ℚ square {C | C ⊆ {0, 1, 3} ∨ C ⊆ {1, 2, 3}}
    {C | C ⊆ {0, 1, 2} ∨ C ⊆ {0, 2, 3}} := by
  convert isFlip_quadrilateral (by decide) (by decide) isCircuit_square ?_ using 1
  · ext C
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    revert C
    decide
  · ext C
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    revert C
    decide

end Published2.VectorConfiguration.FlipTest
