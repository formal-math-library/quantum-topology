/-
Tests for the primitive Dehn surgery coefficients.
-/
import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Manifold3.CoefficientFilling
import Canon.Published2.DehnFilling.Coefficient
import Canon.Published2.Slope.Sanity

/-!
# Tests for the primitive Dehn surgery coefficients

The coefficients of every Dehn filling are primitive coefficients; the primitive coefficients other
than `∞` are the generalized coefficients with coprime integral entries, and two of them have the
same slope exactly when they agree up to sign.
-/

namespace Published2.DehnFilling.CoefficientSanity

open scoped OnePoint

/-- A pair of integers is a coefficient exactly when its entries are coprime. -/
theorem coe_mem_iff (α β : ℤ) :
    (((α, β) : ℤ × ℤ) : OnePoint (ℤ × ℤ)) ∈ primitiveCoefficients ↔ IsCoprime α β := by
  constructor
  · rintro (h | ⟨p, q, h, he⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (OnePoint.coe_injective he)
      exact h
  · exact fun h => Or.inr ⟨α, β, h, rfl⟩

/-- Example. A torus near which nothing is glued in has the coefficient `∞`. -/
theorem infty_mem : ∞ ∈ primitiveCoefficients := Or.inl rfl

/-- Example. The pair `(5, -2)` is a coefficient. -/
theorem five_neg_two_mem : (((5, -2) : ℤ × ℤ) : OnePoint (ℤ × ℤ)) ∈ primitiveCoefficients :=
  (coe_mem_iff 5 (-2)).2 ⟨1, 2, by norm_num⟩

/-- Non-example. The pair `(4, 2)` is not primitive: it is twice the pair `(2, 1)`. -/
theorem four_two_notMem : (((4, 2) : ℤ × ℤ) : OnePoint (ℤ × ℤ)) ∉ primitiveCoefficients := by
  rw [coe_mem_iff, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- Non-example. The pair `(0, 0)` is not primitive. -/
theorem zero_notMem : (((0, 0) : ℤ × ℤ) : OnePoint (ℤ × ℤ)) ∉ primitiveCoefficients := by
  rw [coe_mem_iff, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- Link with `Manifold3.BoundaryTori.IsFilling`. The coefficients of every Dehn filling are
primitive coefficients. -/
theorem mem_of_isFilling {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {k : ℕ} {T : Manifold3.BoundaryTori M k} {d : Fin k → OnePoint (ℤ × ℤ)} {X : Type*}
    [TopologicalSpace X] (h : T.IsFilling d X) (i : Fin k) : d i ∈ primitiveCoefficients := by
  obtain ⟨p, hp, -⟩ := h
  by_cases hi : d i = ∞
  · exact Or.inl hi
  · exact Or.inr ⟨_, _, (hp ⟨i, hi⟩).2, (hp ⟨i, hi⟩).1⟩

/-- Link with `DehnSurgeryCoefficient`. Among the generalized coefficients, the pairs of real
numbers and `∞`, the primitive ones are those of the coefficients other than `∞`. -/
theorem isPrimitive_iff (d : DehnSurgeryCoefficient) :
    d.IsPrimitive ↔ ∃ c ∈ primitiveCoefficients, c ≠ ∞ ∧
      c.map (fun v => (![(v.1 : ℝ), v.2] : Fin 2 → ℝ)) = d := by
  constructor
  · rintro ⟨a, b, h, rfl⟩
    exact ⟨((a, b) : ℤ × ℤ), (coe_mem_iff a b).2 h, OnePoint.coe_ne_infty _, rfl⟩
  · rintro ⟨c, rfl | ⟨a, b, h, rfl⟩, hc, rfl⟩
    · exact absurd rfl hc
    · exact ⟨a, b, h, rfl⟩

/-- Link with `Published2.Slope`. The slopes of the standard torus `S¹ × S¹` that belong to
coefficients other than `∞` are the slopes `r ∈ ℚ ∪ {∞}`. -/
theorem exists_ofCoprime_eq_ofRat (r : OnePoint ℚ) :
    ∃ α β : ℤ, ∃ h : IsCoprime α β, (((α, β) : ℤ × ℤ) : OnePoint (ℤ × ℤ)) ∈ primitiveCoefficients ∧
      Slope.ofRat r = Slope.ofCoprime α β h := by
  obtain ⟨α, β, h, -, hr⟩ := SlopeSanity.exists_ofRat_eq r
  exact ⟨α, β, h, (coe_mem_iff α β).2 h, hr⟩

end Published2.DehnFilling.CoefficientSanity
