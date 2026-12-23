import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Knizhnik–Zamolodchikov 1-forms

On the configuration space `X_n` of `n` pairwise distinct points of the complex plane, an open
subset of `ℂⁿ`, the function `z_i - z_j` has no zero for `i ≠ j`. Its logarithmic differential
`ω_ij = (dz_i - dz_j) / (z_i - z_j)` is the Knizhnik–Zamolodchikov 1-form
`KnizhnikZamolodchikov.oneForm`. A 1-form on the open set `X_n` is given by its value at each
point, a continuous linear form on `ℂⁿ`.
-/

namespace KnizhnikZamolodchikov

/-- The configuration space `X_n` of `n` pairwise distinct points of the complex plane: the
tuples `(z_1, …, z_n)` in `ℂⁿ` with `z_i ≠ z_j` whenever `i ≠ j`. -/
def configurationSpace (n : ℕ) : Set (Fin n → ℂ) :=
  {z | ∀ i j, i ≠ j → z i ≠ z j}

/-- The Knizhnik–Zamolodchikov 1-form `ω_ij = (dz_i - dz_j) / (z_i - z_j)` on the configuration
space `X_n` of `n` pairwise distinct points of the complex plane, for indices `i ≠ j`: its value
at the point `z` of `X_n` is the linear form `v ↦ (v_i - v_j) / (z_i - z_j)` on `ℂⁿ`. It is the
logarithmic differential of the function `z_i - z_j`, which does not vanish on `X_n`.

See more: bar-natan-vassiliev-invariants p.22 -/
noncomputable def oneForm {n : ℕ} (i j : Fin n) (_hij : i ≠ j) (z : configurationSpace n) :
    (Fin n → ℂ) →L[ℂ] ℂ :=
  (z.1 i - z.1 j)⁻¹ • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i -
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j)

end KnizhnikZamolodchikov
