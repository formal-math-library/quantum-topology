import Canon.Lemmas.Jacobi.GaussianParts.Recolour
import Canon.Lemmas.Jacobi.Wheeling.StrutSquare
import Canon.Published2.WheelsProduct

/-!
# Tests for the product of the wheels elements

* Without colours the product is the empty diagram.
* For one colour it is the wheels element, read with that colour.
* The term of degree two is the sum of the wheels with two spokes over all colours, divided by 48.
* A new colour gives one more factor.
-/

namespace Published2.WheelsProduct.Sanity

open Jacobi GradedCompletion GaussianParts

variable (k : Type) [Field k] [CharZero k]

/-- Without colours the product is the empty diagram. -/
theorem series_zero : series k 0 = 1 :=
  rfl

/-- For one colour the product is the wheels element. -/
theorem component_series_one (d : ℕ) :
    component _ d (series k 1) =
      TangleSpace.union k (colourKinds 1) 0 (Or.inl rfl) (component _ d (wheelsElement k)) 1 := by
  rw [← component_wheelsColour, series, List.finRange_succ, List.finRange_zero, List.map_nil,
    List.map_singleton, List.prod_singleton]

/-- **The first term.** The wheels with two spokes at the colours are added up, with the modified
Bernoulli number `1 / 48`. -/
theorem component_two_series (p : ℕ) :
    component _ 2 (series k p) = ∑ x, (1 / 48 : k) •
      TangleSpace.union k (colourKinds p) x (Or.inl rfl) (wheel k 2) 1 := by
  have h0 (x : Colour p) : component _ 0 (wheelsColour k x) = 1 := by
    rw [← map_atColour_wheelsElement, component_map, component_zero_wheelsElement, map_one]
  have h1 (x : Colour p) : component _ 1 (wheelsColour k x) = 0 := by
    rw [← map_atColour_wheelsElement, component_map, component_one_wheelsElement, map_zero]
  have h2 (x : Colour p) : component _ 2 (wheelsColour k x) = (1 / 48 : k) •
      TangleSpace.union k (colourKinds p) x (Or.inl rfl) (wheel k 2) 1 := by
    rw [component_wheelsColour, component_two_wheelsElement_eq, map_smul, LinearMap.smul_apply]
  have h (l : List (Colour p)) : component _ 0 (l.map (wheelsColour k)).prod = 1 ∧
      component _ 1 (l.map (wheelsColour k)).prod = 0 ∧
      component _ 2 (l.map (wheelsColour k)).prod =
        (l.map fun x => component _ 2 (wheelsColour k x)).sum := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, component_one]
      norm_num
    | cons x l ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      simp only [List.map_cons, List.prod_cons, List.sum_cons, component_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_zero, h0, h1, i0, i1, i2]
      simp only [zero_add, one_mul, mul_one, mul_zero, add_zero, true_and]
      exact add_comm _ _
  rw [series, (h _).2.2]
  simp only [h2]
  exact (Fin.sum_univ_def _).symm

/-- A new colour gives one more factor, and the old colours are renumbered. -/
theorem series_succ (p : ℕ) :
    series k (p + 1) = wheelsColour k 0 *
      map (recolourHom Fin.succ) (recolourHom_mem_degreePart _) (series k p) := by
  rw [series, series, List.finRange_succ, List.map_cons, List.prod_cons, map_list_prod,
    List.map_map, List.map_map]
  congr 3
  funext x
  exact (map_recolourHom_wheelsColour _ _).symm

end Published2.WheelsProduct.Sanity
