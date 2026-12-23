/-
The braid word that is read off a closed braid diagram.
-/
import Canon.Diagram.ClosedBraidDiagram
import Canon.Published3.Braid.Word

/-!
# The braid word of a closed braid diagram

A closed braid diagram, cut open along a ray from its axis point, is the diagram of a braid.  Its
crossings, in the order of their angles, are the letters of a braid word.

## Main definitions

* `Published3.Braid.IsReadOff w D O α`: the word `w` is read off the closed braid diagram `D`.
-/

namespace Published3.Braid

/-- The word `w` on `n` strands is **read off** the closed `n`-braid diagram `D` about the point
`O`, cut open along the ray from `O` at the angle `α`.  The crossings of `D` lie at different
angles `θ₁ < ⋯ < θₘ` between `α` and `α + 2π`, and the `l`-th letter of `w` stands for the crossing
at the angle `θ_l`.  It is the generator `σ_k` or its inverse if the crossing is the `k`-th of the
points in which the ray at this angle meets `D`, counted from outside: the generator for a positive
crossing, the inverse for a negative one.

See more: rudolph-algebraic-functions-closed p.4
Convention: the strip `[θ₀, θ₀ + 2π] × ℝ` of the source is wrapped around `O` in the way that keeps its orientation, the second coordinate increasing towards `O`; the source's exponent of a letter is then the sign of the crossing. -/
def IsReadOff {k n : ℕ} (w : Word n) (D : Diagram.PlaneDiagram k) (O : EuclideanSpace ℝ (Fin 2))
    (α : ℝ) : Prop :=
  D.IsClosedBraidDiagram O n ∧ ∃ r θ : Fin w.length → ℝ, StrictMono θ ∧
    (∀ l, 0 < r l ∧ θ l ∈ Set.Ioo α (α + 2 * Real.pi)) ∧
    D.crossings = Set.range (fun l => Diagram.polarPoint O (r l) (θ l)) ∧
    ∀ l, {s | r l < s ∧ ∃ i t, D i t = Diagram.polarPoint O s (θ l)}.encard = (w.get l).1.val ∧
      D.localWrithe (Diagram.polarPoint O (r l) (θ l)) = if (w.get l).2 then 1 else -1

end Published3.Braid
