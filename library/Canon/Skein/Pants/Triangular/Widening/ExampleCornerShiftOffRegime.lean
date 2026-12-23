import Canon.Skein.Pants.Triangular
import Canon.QT.Witnesses.Skein.MultiCurve.DehnThurston

noncomputable section

namespace CornerShiftOffRegime

open QT.Witnesses.Skein.MultiCurve.DehnThurston

/-- Off the regime, rounding: on one triangle with edges `0, 1, 2` in counterclockwise order, the
colouring `n = (1, 0, 0)` has an odd sum. The half-sums
`(n_{i+1} - n_{i+2})/2` are `0, -1/2, 1/2`, and the declared values are rounded down to
`q(n) = (0, -1, 0)`.
Catalogue: qt-def-the-map-q-n-attached-to-a-triangular-pants-coordinate-tuple. -/
theorem cornerShift_one_triangle_odd :
    ¬ Even ((![1, 0, 0] : Fin 3 → ℕ) 0 + ![1, 0, 0] 1 + ![1, 0, 0] 2) ∧
      DehnThurston.cornerShift (fun (_ : Unit) (k : Fin 3) ↦ k) ![1, 0, 0] = ![0, -1, 0] := by
  refine ⟨by decide, ?_⟩
  funext i
  fin_cases i <;>
    simp [DehnThurston.cornerShift, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]

/-- Off the regime, an infinite sum: when every triangle `c : ℕ` has the same legs `0, 1, 2`,
the edge `1` has infinitely many sides, each with the term `n_2 - n_0 = -1` at `n = (1, 0, 0)`.
The declared value there is `0`, where one such triangle alone gives `-1`.
Catalogue: qt-def-the-map-q-n-attached-to-a-triangular-pants-coordinate-tuple. -/
theorem cornerShift_infinite_fan :
    DehnThurston.cornerShift (fun (_ : ℕ) (k : Fin 3) ↦ k) ![1, 0, 0] 1 = 0 ∧
      DehnThurston.cornerShift (fun (_ : Unit) (k : Fin 3) ↦ k) ![1, 0, 0] 1 = -1 := by
  refine ⟨?_, by
    simp [DehnThurston.cornerShift, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]⟩
  rw [DehnThurston.cornerShift, finsum_of_infinite_support]
  · rfl
  · refine Set.infinite_of_injective_forall_mem (f := fun c : ℕ ↦ ((c, 1) : ℕ × Fin 3))
      (fun a b h ↦ by simpa using h) fun c ↦ ?_
    simp [Function.mem_support]

/-- Off the regime, at the pants level: on the collared pants the colouring `n = (1, 0, 0)` is
not triangular (the sum around the pair of pants is odd). With the legs reversed,
`q(n)_i = (n_{i-1} - n_{i+1})/2`, and the declared value is `(0, 0, -1)`: the half-sums
`0, 1/2, -1/2` are rounded down.
Catalogue: qt-def-the-map-q-n-attached-to-a-triangular-pants-coordinate-tuple. -/
theorem collared_cornerShift_odd :
    ¬ collaredPantsDecomposition.IsTriangular (![1, 0, 0] : Fin 3 → ℕ) ∧
      collaredPantsDecomposition.cornerShift (![1, 0, 0] : Fin 3 → ℕ) =
        (![0, 0, -1] : Fin 3 → ℤ) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hb : collaredPantsDecomposition.BoundShrunkenPants
        (collaredPantsDecomposition.leg () 0).1 (collaredPantsDecomposition.leg () 1).1
        (collaredPantsDecomposition.leg () 2).1 :=
      ⟨(), 1, by funext m; fin_cases m <;> rfl⟩
    have h1 := (h _ _ _ hb).1
    change Even (1 + 0 + 0) at h1
    exact absurd h1 (by decide)
  · show DehnThurston.cornerShift (fun (_ : Unit) (k : Fin 3) ↦ -k) ![1, 0, 0] = ![0, 0, -1]
    funext i
    fin_cases i <;>
      simp [DehnThurston.cornerShift, finsum_eq_sum_of_fintype, Fintype.sum_prod_type] <;>
      decide

/-- On the regime, at the pants level: on the collared pants the colouring `n = (2, 4, 6)` is
triangular (sum `12`, and `6 ≤ 2 + 4`). With the legs reversed its corner values are
`q(n) = (1, -2, 1)`.
Catalogue: qt-def-the-map-q-n-attached-to-a-triangular-pants-coordinate-tuple. -/
theorem collared_cornerShift_triangular :
    collaredPantsDecomposition.IsTriangular (![2, 4, 6] : Fin 3 → ℕ) ∧
      collaredPantsDecomposition.cornerShift (![2, 4, 6] : Fin 3 → ℕ) =
        (![1, -2, 1] : Fin 3 → ℤ) := by
  refine ⟨?_, ?_⟩
  · rintro i j k ⟨c, σ, hσ⟩
    have hi : i = σ 0 := congrFun hσ 0
    have hj : j = σ 1 := congrFun hσ 1
    have hk : k = σ 2 := congrFun hσ 2
    have hij : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hik : σ 0 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    have hjk : σ 1 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    change Even ((![2, 4, 6] : Fin 3 → ℕ) i + ![2, 4, 6] j + ![2, 4, 6] k) ∧
      (![2, 4, 6] : Fin 3 → ℕ) i ≤ ![2, 4, 6] j + ![2, 4, 6] k
    rw [hi, hj, hk]
    revert hij hik hjk
    generalize σ 0 = a
    generalize σ 1 = b
    generalize σ 2 = d
    fin_cases a <;> fin_cases b <;> fin_cases d <;> decide
  · show DehnThurston.cornerShift (fun (_ : Unit) (k : Fin 3) ↦ -k) ![2, 4, 6] = ![1, -2, 1]
    funext i
    fin_cases i <;>
      simp [DehnThurston.cornerShift, finsum_eq_sum_of_fintype, Fintype.sum_prod_type] <;>
      decide

end CornerShiftOffRegime
