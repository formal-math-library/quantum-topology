import Canon.Skein.Algebra.DegreeMap
import Mathlib.Algebra.Polynomial.Degree.Domain

noncomputable section

open Set
open scoped Polynomial

/-- The degree map `ℂ[X]* → ℕ`, `p ↦ natDegree p`, of one-variable polynomials: the source's
motivating example (fkl-dimension-trace, §5.1, pdf p. 21).
Catalogue: qt-def-degree-map. -/
def DegreeMap.polynomialNatDegree : DegreeMap ℂ[X] ℕ where
  toFun p := p.1.natDegree
  map_mul' p q _ := Polynomial.natDegree_mul p.2 q.2
  sum_ne_zero' s hs hinj hsum := by
    obtain ⟨q, hq, hmax⟩ := s.exists_max_image (fun p ↦ p.1.natDegree) hs
    have hc := congrArg (fun f : ℂ[X] ↦ f.coeff q.1.natDegree) hsum
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single q (fun p hp hpq ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_ne (hmax p hp) fun h ↦ hpq (hinj hp hq h))) (fun h ↦ absurd hq h)] at hc
    exact q.2 (Polynomial.leadingCoeff_eq_zero.1 hc)

/-- The degree `ℂ[X]* → ℕ` of one-variable polynomials is a degree map.
Catalogue: qt-def-degree-map. -/
theorem DegreeMap.exists_polynomial_natDegree :
    ∃ D : DegreeMap ℂ[X] ℕ, ∀ p, D.toFun p = p.1.natDegree :=
  ⟨DegreeMap.polynomialNatDegree, fun _ ↦ rfl⟩

/-- Non-instance: no degree map on `ℤ` separates `-1` from `1` (so the sign `ℤ* → ℤ/2` is not one),
since `-1 + 1 = 0`.
Catalogue: qt-def-degree-map. -/
theorem DegreeMap.toFun_neg_one_eq {M : Type*} [AddMonoid M] (D : DegreeMap ℤ M) :
    D.toFun ⟨-1, by decide⟩ = D.toFun ⟨1, by decide⟩ := by
  by_contra hne
  have hab : (⟨-1, by decide⟩ : {x : ℤ // x ≠ 0}) ≠ ⟨1, by decide⟩ :=
    fun h ↦ hne (congrArg D.toFun h)
  refine D.sum_ne_zero' {⟨-1, by decide⟩, ⟨1, by decide⟩} (Finset.insert_nonempty _ _) ?_ ?_
  · intro a ha b hb hfab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact absurd hfab hne
    · exact absurd hfab.symm hne
    · rfl
  · rw [Finset.sum_pair hab]
    simp

/-- A degree map with values in the natural numbers is zero at `1`, since `1 * 1 = 1`. -/
theorem DegreeMap.toFun_one (D : DegreeMap ℤ ℕ) : D.toFun ⟨1, one_ne_zero⟩ = 0 := by
  have h := D.map_mul' ⟨1, one_ne_zero⟩ ⟨1, one_ne_zero⟩ (by decide)
  simp only [mul_one] at h
  omega

/-- Degenerate: the constant map `0` is a degree map on any semiring (only singleton families
have pairwise distinct degrees, and their sums are their nonzero members).
Catalogue: qt-def-degree-map. -/
theorem DegreeMap.exists_const_zero (R M : Type*) [Semiring R] [AddMonoid M] :
    ∃ D : DegreeMap R M, ∀ x, D.toFun x = 0 := by
  refine ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ (add_zero 0).symm, fun s hs hinj ↦ ?_⟩, fun _ ↦ rfl⟩
  obtain ⟨a, ha⟩ := hs
  obtain rfl : s = {a} := Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb ↦ hinj hb ha rfl⟩
  rw [Finset.sum_singleton]
  exact a.2

/-- Characterisation (easy half of `A = Ā ∩ Q∞`): every point of the coordinate monoid lies in
the infinite sector.
Catalogue: qt-def-infinite-sector-q-of-dt-coordinates. -/
theorem DehnThurston.cast_mem_infiniteSector {ι κ : Type*} (leg : κ → Fin 3 → ι)
    (v : (ι → ℤ) × (ι → ℤ)) (hv : v ∈ DehnThurston.coordinateMonoid leg) :
    ((fun i ↦ (v.1 i : ℝ)), fun i ↦ (v.2 i : ℝ)) ∈ DehnThurston.infiniteSector ι := by
  obtain ⟨hn, -, ht⟩ := hv
  show (0 ≤ fun i ↦ (v.1 i : ℝ)) ∧ ∀ i, (v.1 i : ℝ) = 0 → 0 ≤ (v.2 i : ℝ)
  exact ⟨fun i ↦ Int.cast_nonneg (hn i),
    fun i hi ↦ Int.cast_nonneg (ht i (Int.cast_eq_zero.1 hi))⟩

/-- Non-instance: length `0` and negative twist is outside `Q∞`.
Catalogue: qt-def-infinite-sector-q-of-dt-coordinates. -/
theorem DehnThurston.not_mem_infiniteSector_zero_neg :
    ((fun _ ↦ 0, fun _ ↦ -1) : (Unit → ℝ) × (Unit → ℝ)) ∉ DehnThurston.infiniteSector Unit := by
  rintro ⟨-, h2⟩
  have := h2 () rfl
  norm_num at this

/-- Positive length allows a negative twist in `Q∞`.
Catalogue: qt-def-infinite-sector-q-of-dt-coordinates. -/
theorem DehnThurston.mem_infiniteSector_one_neg :
    ((fun _ ↦ 1, fun _ ↦ -1) : (Unit → ℝ) × (Unit → ℝ)) ∈ DehnThurston.infiniteSector Unit := by
  show (0 ≤ fun _ : Unit ↦ (1 : ℝ)) ∧ ∀ i : Unit, (1 : ℝ) = 0 → 0 ≤ (-1 : ℝ)
  exact ⟨fun _ ↦ zero_le_one, fun _ h ↦ absurd h one_ne_zero⟩

section SectorValues

/-- Clause (ii) of `Q∞` is read curve by curve. With two curves, lengths `(1, 0)` and twists
`(0, -1)`: the second curve has length `0` and a negative twist, so the point is outside `Q∞`,
although not all the lengths vanish.
Catalogue: qt-def-infinite-sector-q-of-dt-coordinates. -/
theorem DehnThurston.not_mem_infiniteSector_fin_two :
    ((![1, 0], ![0, -1]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∉ DehnThurston.infiniteSector (Fin 2) := by
  rintro ⟨-, h2⟩
  have := h2 1 rfl
  norm_num at this

/-- With two curves, lengths `(1, 0)` and twists `(-1, 0)`: the negative twist sits on the curve
of positive length, and the point is in `Q∞`.
Catalogue: qt-def-infinite-sector-q-of-dt-coordinates. -/
theorem DehnThurston.mem_infiniteSector_fin_two :
    ((![1, 0], ![-1, 0]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∈ DehnThurston.infiniteSector (Fin 2) := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i
    · exact zero_le_one
    · exact le_rfl
  · fin_cases i
    · exact absurd hi one_ne_zero
    · exact le_rfl

end SectorValues

end
