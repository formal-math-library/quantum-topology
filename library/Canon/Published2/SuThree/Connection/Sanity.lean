import Canon.Lemmas.Links2.SuThree.Connection
import Canon.Published2.SuThree.Connection

/-!
# Tests for the connection of `su(3)`

* The connection is biunitary at every level.
* Its values on the mirrored cells satisfy the quadratic relation of the Hecke algebra.
* Its values on two cells at level `4` are `q ^ 3` and `q ^ 5 / (q + q⁻¹)`, for `q = exp (π i / 7)`.
-/

namespace Published2.SuThree.ConnectionSanity

open Real

/-- Property. The connection is biunitary: it satisfies Ocneanu's two conditions. -/
theorem isBiunitary (k : ℕ) : (connection k).IsBiunitary :=
  isBiunitary_connection k

/-- Property. On the cells with an odd vertex as upper left corner, the values form symmetric
unitary matrices `T`, and the imaginary part of `T` is `-sin (π / (k + 3))` times the identity
matrix.  So `T - T⁻¹ = q⁻¹ - q` for `q = exp (π i / (k + 3))`, which is the relation of the Hecke
algebra. -/
theorem im_value {k : ℕ} {a b c d : Vertex k} (ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 1)
    (m₁ : Fin ((graphPair k).perronFourGraphs.upper.adj a b))
    (m₂ : (graphPair k).perronFourGraphs.Edge a c) (m₃ : (graphPair k).perronFourGraphs.Edge b d)
    (m₄ : Fin ((graphPair k).perronFourGraphs.lower.adj c d)) :
    (connection k m₁ m₂ m₃ m₄).im = if c = conjugate b then -sin (π / (k + 3)) else 0 :=
  im_connection (by omega) m₁ m₂ m₃ m₄

/-- Value. At level `4` there is a cell with the trivial representation as upper left and lower
right corner, and its value is `q ^ 3`. -/
theorem value_four : ∃ m₁ m₂ m₃ m₄, connection 4 (a := ⟨(0, 0), by decide⟩)
    (b := ⟨(1, 0), by decide⟩) (c := ⟨(1, 0), by decide⟩) (d := ⟨(0, 0), by decide⟩) m₁ m₂ m₃ m₄ =
      Complex.exp (3 * (π / 7) * Complex.I) := by
  obtain ⟨m₁, m₂, m₃, m₄, -⟩ := exists_cell (k := 4) (a := ⟨(0, 0), by decide⟩)
    (b := ⟨(1, 0), by decide⟩) (c := ⟨(1, 0), by decide⟩) (d := ⟨(0, 0), by decide⟩) (by decide)
    ((adj_ne_zero_iff_of_even (by decide)).2 (by decide))
    ((adj_ne_zero_iff_of_even (by decide)).2 (by decide)) (by decide)
  refine ⟨m₁, m₂, m₃, m₄, ?_⟩
  have h0 : 0 < π / 7 := by positivity
  have h1 : sin (π / 7) ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne'
  have h2 : sin (2 * (π / 7)) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have h3 : sin (3 * (π / 7)) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have h4 : angle (k := 4) ⟨(0, 0), by decide⟩ ⟨(1, 0), by decide⟩ ⟨(1, 0), by decide⟩ =
      3 * (π / 7) := by
    simp [angle, halfCasimir]
    ring
  have h5 : dimSine (k := 4) ⟨(0, 0), by decide⟩ =
      sin (π / 7) * sin (π / 7) * sin (2 * (π / 7)) := by
    rw [dimSine_eq_sineTriple, sineTriple]
    norm_num [← two_mul]
  have h6 : dimSine (k := 4) ⟨(1, 0), by decide⟩ =
      sin (2 * (π / 7)) * sin (π / 7) * sin (3 * (π / 7)) := by
    rw [dimSine_eq_sineTriple, sineTriple]
    norm_num
    exact .inl (by ring_nf)
  rw [connection_apply, cornerValue, if_pos (by decide), if_pos (by decide), returnValue, h4,
    Real.sqrt_mul_self (dimSine_pos _).le, h5, h6]
  have h7 : sin (2 * (π / 7)) * sin (π / 7) * sin (3 * (π / 7)) /
      (sin (π / 7) * sin (π / 7) * sin (2 * (π / 7))) *
      (sin (π / ((4 : ℕ) + 3)) / sin (3 * (π / 7))) = 1 := by
    norm_num
    generalize sin (2 * (π / 7)) = x at *
    generalize sin (3 * (π / 7)) = y at *
    field_simp
  rw [h7]
  push_cast
  rw [one_mul]

/-- Value. At level `4` there is a cell with the adjoint representation as upper left and lower
right corner and `(2, 1)` as the other two corners, and its value is `q ^ 5 / (q + q⁻¹)`. -/
theorem value_adjoint : ∃ m₁ m₂ m₃ m₄, connection 4 (a := ⟨(1, 1), by decide⟩)
    (b := ⟨(2, 1), by decide⟩) (c := ⟨(2, 1), by decide⟩) (d := ⟨(1, 1), by decide⟩) m₁ m₂ m₃ m₄ =
      (2 * cos (π / 7) : ℝ)⁻¹ * Complex.exp (5 * (π / 7) * Complex.I) := by
  obtain ⟨m₁, m₂, m₃, m₄, -⟩ := exists_cell (k := 4) (a := ⟨(1, 1), by decide⟩)
    (b := ⟨(2, 1), by decide⟩) (c := ⟨(2, 1), by decide⟩) (d := ⟨(1, 1), by decide⟩) (by decide)
    ((adj_ne_zero_iff_of_even (by decide)).2 (by decide))
    ((adj_ne_zero_iff_of_even (by decide)).2 (by decide)) (by decide)
  refine ⟨m₁, m₂, m₃, m₄, ?_⟩
  have h0 : 0 < π / 7 := by positivity
  have h1 : sin (π / 7) ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne'
  have h2 : sin (2 * (π / 7)) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have h3 : sin (3 * (π / 7)) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have h4 : sin (4 * (π / 7)) = sin (3 * (π / 7)) := by rw [← sin_pi_sub]; ring_nf
  have h5 : sin (5 * (π / 7)) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have h6 : angle (k := 4) ⟨(1, 1), by decide⟩ ⟨(2, 1), by decide⟩ ⟨(2, 1), by decide⟩ =
      5 * (π / 7) := by
    simp [angle, halfCasimir]
    ring
  have h7 : dimSine (k := 4) ⟨(1, 1), by decide⟩ =
      sin (2 * (π / 7)) * sin (2 * (π / 7)) * sin (4 * (π / 7)) := by
    rw [dimSine_eq_sineTriple, sineTriple]
    norm_num
    exact .inl (by ring_nf)
  have h8 : dimSine (k := 4) ⟨(2, 1), by decide⟩ =
      sin (3 * (π / 7)) * sin (2 * (π / 7)) * sin (5 * (π / 7)) := by
    rw [dimSine_eq_sineTriple, sineTriple]
    norm_num
    exact .inl (by ring_nf)
  have h9 : sin (2 * (π / 7)) = 2 * sin (π / 7) * cos (π / 7) := sin_two_mul _
  have h10 : sin (3 * (π / 7)) * sin (2 * (π / 7)) * sin (5 * (π / 7)) /
      (sin (2 * (π / 7)) * sin (2 * (π / 7)) * sin (4 * (π / 7))) *
      (sin (π / ((4 : ℕ) + 3)) / sin (5 * (π / 7))) = (2 * cos (π / 7))⁻¹ := by
    norm_num
    rw [h4]
    have h11 : cos (π / 7) ≠ 0 := fun h => h2 (by rw [h9, h, mul_zero])
    generalize sin (2 * (π / 7)) = x at *
    generalize sin (3 * (π / 7)) = y at *
    generalize sin (5 * (π / 7)) = z at *
    subst h9
    field_simp
  rw [connection_apply, cornerValue, if_pos (by decide), if_pos (by decide), returnValue, h6,
    Real.sqrt_mul_self (dimSine_pos _).le, h7, h8, h10]
  push_cast
  rfl

end Published2.SuThree.ConnectionSanity
