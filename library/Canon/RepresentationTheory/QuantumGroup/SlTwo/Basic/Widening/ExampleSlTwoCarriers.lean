import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

namespace SlTwoBasic.ExampleSlTwoCarriers

open PowerSeries QuantumSl2

/-- `Words n` is Mathlib's free `ℚ`-algebra `FreeAlgebra ℚ (Fin n × Generator)` on `n` copies of
the letters `H, E, F`. -/
theorem words_eq_freeAlgebra (n : ℕ) : Words n = FreeAlgebra ℚ (Fin n × Generator) :=
  rfl

/-- `TensorPower n` is Mathlib's `RingQuot` of `(Words n)⟦X⟧` at the relation
`a - b ∈ relationIdeal n`. -/
theorem tensorPower_eq_ringQuot (n : ℕ) :
    TensorPower n = RingQuot fun a b : (Words n)⟦X⟧ => a - b ∈ relationIdeal n :=
  rfl

/-- `Uh` is Mathlib's `RingQuot` of `(Words 1)⟦X⟧` at the relation `a - b ∈ relationIdeal 1`,
that is `TensorPower 1`. -/
theorem uh_eq_ringQuot :
    Uh = RingQuot fun a b : (Words 1)⟦X⟧ => a - b ∈ relationIdeal 1 :=
  rfl

end SlTwoBasic.ExampleSlTwoCarriers
