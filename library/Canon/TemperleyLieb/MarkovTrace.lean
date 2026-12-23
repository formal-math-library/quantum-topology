/-
The Markov trace on the Temperley–Lieb algebras, and the negligible morphisms of the
Temperley–Lieb category.
-/
import Canon.TemperleyLieb.Category

namespace TemperleyLiebB

open CategoryTheory

universe u

/-- The number of closed loops obtained by closing up a pairing of `n` bottom and `n` top
points. Place `n` vertical strands to the right of the strip. Below, `n` nested arcs join the
`i`-th bottom point of the strip to the foot of the `i`-th strand from the right; above, `n`
nested arcs join the `i`-th top point of the strip to the head of the same strand. So the `i`-th
bottom point is joined to the `i`-th top point around the right of the strip. The loops are
those that are closed when the strip with its strands is stacked on the lower arcs, and then
the upper arcs on the result. -/
def closureLoops {n : ℕ} (f : Fin n ⊕ Fin n → Fin n ⊕ Fin n) : ℕ :=
  let s := stack (Sum.map id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n))
    (tensorPartner f (idPartner n))
  s.2 + (stack s.1 (Sum.map Fin.rev id : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0)).2

/-- The number of closed loops of the closure of a diagram with `n` points on the bottom and `n`
points on the top. -/
def Diagram.closureLoops {n : ℕ} (a : Diagram n n) : ℕ :=
  TemperleyLiebB.closureLoops a.1

variable (k : Type u) [CommRing k] (δ : k)

/-- The Markov trace on the Temperley–Lieb algebra on `n` strands with loop value `δ`: the
linear form whose value on a diagram is obtained by closing up all `n` strands, the `i`-th
bottom point being joined to the `i`-th top point around the strip, and replacing each of the
resulting closed loops by `δ`.

See more: standard textbooks
Convention: sources differ on the normalisation; here the trace is not normalised, as the trace of a spherical category: a diagram whose closure has `a` loops has trace `δ ^ a` and the identity of `n` has trace `δ ^ n`; Jones's normalised trace is this one divided by `δ ^ n`. -/
noncomputable def markovTrace (n : ℕ) : TL k δ n →ₗ[k] k :=
  Finsupp.lift k k (Diagram n n) fun a => δ ^ a.closureLoops

/-- A morphism `x` from `a` to `b` of the Temperley–Lieb category is negligible when the Markov
trace of `y ≫ x`, the composite in which `x` comes after `y`, vanishes for every morphism `y`
from `b` to `a`. The composite is an endomorphism of `b`, that is, an element of the
Temperley–Lieb algebra on `b` strands.

See more: etingof-ostrik-semisimplification p.4
Convention: the category of the source is here the Temperley–Lieb category, whose trace is `markovTrace`: close up the strands of a diagram and count each loop as `δ`; the composite `f ∘ g` of the source is `y ≫ x`, an endomorphism of the target `b`. -/
def IsNegligible {a b : TLCat k δ} (x : a ⟶ b) : Prop :=
  ∀ y : b ⟶ a, markovTrace k δ b (y ≫ x) = 0

end TemperleyLiebB
