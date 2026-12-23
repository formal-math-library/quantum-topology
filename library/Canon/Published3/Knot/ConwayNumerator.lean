/-
The numerator of the Alexander–Conway function of a sublink.
-/
import Canon.Published3.Knot.ConwayFunction

/-!
# The numerator of the Alexander–Conway function

The Alexander–Conway function `∇_K` of a link `K` with two or more components is a Laurent
polynomial, and that of a knot is a Laurent polynomial divided by `t - t⁻¹`.  If `K` is a sublink
of a link `L`, this polynomial can be written in the variables of the components of `L`.

## Main definition

* `Published3.IsConwayNumerator L f P`: `P` is the numerator of the sublink of `L` given by `f`.
-/

namespace Published3

open Complex Metric
open scoped Manifold

/-- The Laurent polynomial `P` in `t₁, …, tₙ` is the **numerator of the Alexander–Conway function**
of a sublink `K = (L_{f(1)}, …, L_{f(m)})` of the oriented link `L`, in the variables of the
components of `L`.  It is `∇_K` if `K` has two or more components.  If `K` is a knot with the
variable `t`, then `P` is `(t - t⁻¹) ∇_K`, the Alexander polynomial `Δ_K(t²)` with
`Δ_K(1) = 1`.

The equation is stated for the values at `tᵢ = e^{uᵢ}`, where no `tᵢ` is `1` or `-1`.

See more: turaev-surgery-formula-torsions-sw p.27
Convention: the links are in the 3-sphere instead of an integral homology sphere; the variable of the component `L_i` is `t_i`, and only the variables of `K` occur in `P`; the empty sublink has no numerator. -/
def IsConwayNumerator {m n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin m ↪ Fin n)
    (P : AddMonoidAlgebra ℤ (Fin n → ℤ)) : Prop :=
  ∃ F, IsConwayFunction (L.sublink f) F ∧
    ∀ u : Fin n → ℂ, (∀ i, exp (u i) ≠ exp (-u i)) →
      valueAtExp P u =
        F (u ∘ f) * if m = 1 then ∏ j, (exp (u (f j)) - exp (-u (f j))) else 1

end Published3
