/-
Tests for the vertices of an orthoscheme complex.
-/
import Canon.Published.Geometry.OrthoschemeVertex
import Canon.Lemmas.Geometry.OrthoschemeComplex

namespace Published.Geometry

namespace OrthoschemeVertexSanity

open Geometry.OrthoschemeComplex

variable {V : Type*} {K : AbstractSimplicialComplex V} {rank : V → ℤ}

/-- Different elements have different vertices. -/
theorem orthoschemeVertex_injective : Function.Injective (orthoschemeVertex K rank) := by
  intro x y h
  have h1 := congrArg (fun p : Geometry.OrthoschemeComplex K rank => p.weight) h
  exact (Finsupp.single_left_inj one_ne_zero).1 h1

/-- The vertices are the points with a barycentric coordinate equal to one. -/
theorem eq_orthoschemeVertex_iff (p : Geometry.OrthoschemeComplex K rank) (x : V) :
    p = orthoschemeVertex K rank x ↔ p.weight x = 1 := by
  classical
  constructor
  · rintro rfl
    exact Finsupp.single_eq_same
  · intro h
    refine Point.ext (Finsupp.ext fun y => ?_)
    rcases eq_or_ne y x with rfl | hy
    · rw [h]
      exact Finsupp.single_eq_same.symm
    · have hx : x ∈ p.weight.support := by simp [h]
      have h1 : ∑ v ∈ p.weight.support.erase x, p.weight v = 0 := by
        have h2 := Finset.add_sum_erase _ (fun v => p.weight v) hx
        have h3 : ∑ v ∈ p.weight.support, p.weight v = 1 := p.sum_weight
        linarith
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => p.weight_nonneg v).1 h1 y
      have h3 : p.weight y = 0 := by
        by_contra h4
        exact h4 (h2 (Finset.mem_erase.2 ⟨hy, Finsupp.mem_support_iff.2 h4⟩))
      rw [h3]
      exact (Finsupp.single_eq_of_ne hy).symm

/-- The barycentric coordinates express a point as a convex combination of vertices. -/
theorem weight_eq_sum (p : Geometry.OrthoschemeComplex K rank) :
    p.weight = p.weight.sum fun x w => w • (orthoschemeVertex K rank x).weight := by
  conv_lhs => rw [← Finsupp.sum_single p.weight]
  refine Finsupp.sum_congr fun x _ => ?_
  simp [orthoschemeVertex]

/-- The distance of two vertices in coordinates. -/
theorem coordDist_orthoschemeVertex {x y : V} (h : rank x ≤ rank y) :
    coordDist (orthoschemeVertex K rank x) (orthoschemeVertex K rank y) =
      √((rank y - rank x : ℤ) : ℝ) := by
  have hs : ∀ z, ∀ v ∈ (orthoschemeVertex K rank z).weight.support, v = z := fun z v hv => by
    simpa [orthoschemeVertex] using hv
  have h1 : coordDist (orthoschemeVertex K rank x) (orthoschemeVertex K rank y) ^ 2 =
      ((rank y - rank x : ℤ) : ℝ) := by
    rw [sq_coordDist (lo := rank x) (hi := rank y)
      (fun v hv => by rw [hs x v hv]; exact ⟨le_rfl, h⟩)
      (fun v hv => by rw [hs y v hv]; exact ⟨h, le_rfl⟩)]
    have h2 : ∀ i ∈ Finset.Ico (rank x) (rank y), (coord (orthoschemeVertex K rank x) i -
        coord (orthoschemeVertex K rank y) i) ^ 2 = 1 := by
      intro i hi
      rw [coord_eq_zero fun v hv => by rw [hs x v hv]; exact (Finset.mem_Ico.1 hi).1,
        coord_eq_one fun v hv => by rw [hs y v hv]; exact (Finset.mem_Ico.1 hi).2]
      norm_num
    have h3 : (((rank y - rank x).toNat : ℤ) : ℝ) = ((rank y - rank x : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (sub_nonneg.2 h)]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Int.card_Ico, ← h3, nsmul_one, Int.cast_natCast]
  rw [← h1, Real.sqrt_sq (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _)]

/-- **Edges of an orthoscheme complex.**  The edge from `v_x` to `v_y` has length `√k`, where `k` is
the difference of the ranks of `x` and `y`. -/
theorem edist_orthoschemeVertex [DecidableEq V] {x y : V} (hxy : {x, y} ∈ K.faces)
    (h : rank x ≤ rank y) :
    edist (orthoschemeVertex K rank x) (orthoschemeVertex K rank y) =
      ENNReal.ofReal √((rank y - rank x : ℤ) : ℝ) := by
  rw [edist_eq_coordDist_of_subset hxy, coordDist_orthoschemeVertex h]
  · simp [orthoschemeVertex]
  · simp [orthoschemeVertex]

/-- In a chain of three elements ranked by their places, the first and the last vertex are `√2`
apart. -/
theorem edist_fin_three :
    edist (orthoschemeVertex (⊤ : AbstractSimplicialComplex (Fin 3)) (fun i => ((i : ℕ) : ℤ)) 0)
      (orthoschemeVertex (⊤ : AbstractSimplicialComplex (Fin 3)) (fun i => ((i : ℕ) : ℤ)) 2) =
        ENNReal.ofReal √2 := by
  rw [edist_orthoschemeVertex (Finset.insert_nonempty _ _) (by decide)]
  norm_num

end OrthoschemeVertexSanity

end Published.Geometry
