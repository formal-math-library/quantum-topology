import Canon.Lemmas.QuantumMatrix.RForm

/-!
# The universal R-form of `O_q(SL_n)`

The quantized coordinate ring `O_q(SL_n)` is coquasitriangular.  The form depends on the choice of
an `n`-th root of `q`.

## Main definition

* `Published2.OqSL.rForm hc`: the universal R-form, for a scalar `c` with `c ^ n * q = 1`.
-/

namespace Published2.OqSL

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} {c : k}

/-- The **universal R-form** `r` of `O_q(SL_n)`: the coquasitriangular form with
`r (x i i, x i i) = c q`, `r (x i i, x j j) = c` for `i ≠ j`, `r (x i j, x j i) = c (q - q⁻¹)` for
`i < j`, and value `0` on all other pairs of generators.

See more: standard textbooks
Convention: `c` is a scalar with `c ^ n * q = 1`, that is `q ^ (-1 / n)`; its choice is the choice of the normalisation of the R-matrix. -/
noncomputable def rForm (hc : c ^ n * (q : k) = 1) :
    (QuantumGroup.OqSL k q n).1 →ₗ[k] (QuantumGroup.OqSL k q n).1 →ₗ[k] k :=
  (QuantumGroup.OqSL.rForm hc).form.flip

end Published2.OqSL
