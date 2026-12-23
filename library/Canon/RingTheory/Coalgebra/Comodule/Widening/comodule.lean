import Canon.RingTheory.Coalgebra.Comodule

open Coalgebra

/-- Over the semiring `ℕ`, which is not a field, `ℕ` is a left and a right comodule over the
coalgebra `ℕ` with coaction `Δ`.
Catalogue: qt-def-comodule. -/
theorem LeftComodule.widening_nat :
    (∃ P : LeftComodule ℕ ℕ ℕ, P.coact = comul) ∧ (∃ P : RightComodule ℕ ℕ ℕ, P.coact = comul) ∧
      ¬ IsField ℕ :=
  ⟨⟨LeftComodule.self ℕ ℕ, rfl⟩, ⟨RightComodule.self ℕ ℕ, rfl⟩, fun hf => by
    obtain ⟨b, hb⟩ := hf.mul_inv_cancel (a := 2) (by norm_num)
    omega⟩
