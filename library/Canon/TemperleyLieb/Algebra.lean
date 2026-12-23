/-
The diagram basis of the Temperley–Lieb algebra, the coefficient of the identity diagram, the
generators, and the map that adds a strand.
-/
import Canon.TemperleyLieb.Category
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

namespace TemperleyLiebB

namespace TL

universe u

variable (k : Type u) [CommRing k] (δ : k)

/-- The basis of the Temperley–Lieb algebra on `n` strands given by the diagrams: the basis
vector of a diagram `D` is the combination in which `D` has coefficient `1` and every other
diagram has coefficient `0`.

See more: costantino-le-stated-skein p.26 -/
noncomputable def basis (n : ℕ) : Module.Basis (Diagram n n) k (TL k δ n) :=
  Finsupp.basisSingleOne

/-- The linear functional on the Temperley–Lieb algebra that is dual to the identity diagram
with respect to the diagram basis: the coefficient of the identity diagram.

See more: costantino-le-stated-skein p.26 -/
noncomputable def eps (n : ℕ) : TL k δ n →ₗ[k] k :=
  (basis k δ n).coord (Diagram.id n)

/-- The generator of the Temperley–Lieb algebra on `n` strands that joins the strands `i` and
`i + 1`, for `i + 1 < n`: the basis vector of the diagram with an arc between the bottom points
`i`, `i + 1`, an arc between the top points `i`, `i + 1`, and vertical strands elsewhere.

See more: kuperberg-spiders p.6
See more: ridout-saint-aubin-temperley-lieb p.5
Convention: strands are numbered from `0`, so `gen k δ i h` is the generator with index `i + 1` of the sources. -/
noncomputable def gen {n : ℕ} (i : ℕ) (h : i + 1 < n) : TL k δ n :=
  basis k δ n (Diagram.cupCap i h)

/-- The linear map from the Temperley–Lieb algebra on `n` strands to that on `n + 1` strands
that adds one vertical strand to the right of every diagram, so that the new strand is the last
one, with index `n`. -/
noncomputable def addStrand (n : ℕ) : TL k δ n →ₗ[k] TL k δ (n + 1) :=
  (tensorLin (k := k)).flip (Finsupp.single (Diagram.id 1) 1)

end TL

end TemperleyLiebB
