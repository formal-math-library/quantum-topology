import Canon.Skein.WRT.SolidTorus

/-!
# Tests for the skein theory of the solid torus and the Verlinde numbers
-/

namespace Kauffman

/-! ### The Verlinde numbers -/

/-- At level `p = 5` the dimensions of the closed surfaces of genus `0, 1, 2, 3` are
`1, 2, 5, 15`. -/
theorem verlindeDimension_five :
    verlindeDimension 5 0 0 = 1 ∧ verlindeDimension 5 1 0 = 2 ∧ verlindeDimension 5 2 0 = 5 ∧
      verlindeDimension 5 3 0 = 15 := by
  decide +kernel

/-- At level `p = 7` the dimensions of the closed surfaces of genus `0, 1, 2, 3` are
`1, 3, 14, 98`. -/
theorem verlindeDimension_seven :
    verlindeDimension 7 0 0 = 1 ∧ verlindeDimension 7 1 0 = 3 ∧ verlindeDimension 7 2 0 = 14 ∧
      verlindeDimension 7 3 0 = 98 := by
  decide +kernel

/-- The torus has dimension `d = (p - 1) / 2` and the surface of genus two has dimension
`1² + 2² + ⋯ + d² = (p³ - p) / 24`, a polynomial in `p`: the values for `p = 5, 7, 9, 11`. -/
theorem verlindeDimension_genus_two :
    ∀ d ∈ ({2, 3, 4, 5} : Finset ℕ), verlindeDimension (2 * d + 1) 1 0 = d ∧
      24 * verlindeDimension (2 * d + 1) 2 0 = (2 * d + 1) ^ 3 - (2 * d + 1) := by
  decide +kernel

/-- A torus with one point coloured `2c` has dimension `d - c`, a polynomial in `p = 2d + 1`
and `c`: the values for `p = 7` and `p = 9`. -/
theorem verlindeDimension_genus_one :
    (∀ c ∈ Finset.range 3, verlindeDimension 7 1 c = 3 - c) ∧
      ∀ c ∈ Finset.range 4, verlindeDimension 9 1 c = 4 - c := by
  decide +kernel

/-- A surface of genus two with one point: the values `14, 21, 14` at level `7`. The colour of
the point matters, and the values are not monotone in it. -/
theorem verlindeDimension_seven_genus_two :
    verlindeDimension 7 2 0 = 14 ∧ verlindeDimension 7 2 1 = 21 ∧ verlindeDimension 7 2 2 = 14 := by
  decide +kernel

/-- A sphere with one point has dimension `1` when the point is coloured `0` and `0`
otherwise: the values at levels `5` and `7`. -/
theorem verlindeDimension_genus_zero :
    verlindeDimension 5 0 0 = 1 ∧ verlindeDimension 5 0 1 = 0 ∧ verlindeDimension 7 0 0 = 1 ∧
      verlindeDimension 7 0 1 = 0 ∧ verlindeDimension 7 0 2 = 0 := by
  decide +kernel

/-- At the lowest level `p = 3` the only colour is `0` and every closed surface has
dimension `1`. -/
theorem verlindeDimension_three (g : ℕ) : verlindeDimension 3 g 0 = 1 := by
  have h : ∀ g : ℕ, so3ChainCount 3 (List.replicate g none) 0 = 1 := by
    intro g
    induction g with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, so3ChainCount]
      simp only [show (3 : ℕ) - 2 = 1 from rfl, Finset.range_one, Finset.sum_singleton]
      rw [if_pos (by decide), ih]
      decide
  unfold verlindeDimension
  rw [so3ChainCount]
  simp only [show (3 : ℕ) - 2 = 1 from rfl, Finset.range_one, Finset.sum_singleton, mul_zero]
  rw [if_pos (by decide), h]

/-- Colours beyond the allowed ones give `0`: at level `7` the allowed colours are `0, 2, 4`. -/
theorem verlindeDimension_seven_of_large (g : ℕ) (hg : g < 3) : verlindeDimension 7 g 3 = 0 := by
  interval_cases g <;> decide +kernel

end Kauffman
