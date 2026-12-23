import Canon.Skein.ChekhovFock
import Canon.Skein.QuantumTorus.FractionField
import Canon.Surface.IdealTriangulation
import Mathlib.Analysis.Complex.Basic

/-!
# The fraction algebra of the Chekhov–Fock algebra of an ideal triangulation

The Chekhov–Fock algebra of an ideal triangulation of a punctured surface, for a non-zero
complex number `q`, is an algebra of non-commutative Laurent polynomials in variables attached
to the edges.  It has no zero divisors and its non-zero elements form an Ore set, so it has a
division algebra of fractions.  The coordinate changes of the quantum Teichmüller space are
isomorphisms between these division algebras for different triangulations.

## Main definitions

* `Surface.IdealTriangulation.ChekhovFockFraction lam q`: the division algebra of fractions of
  the Chekhov–Fock algebra of the ideal triangulation `lam` with parameter `q`.
* `Surface.IdealTriangulation.toChekhovFockFraction lam q`: the embedding of the Chekhov–Fock
  algebra into it; `Surface.IdealTriangulation.ChekhovFockFraction.of lam q` is its underlying
  function.
-/

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]

/-- The *fraction algebra* `T̂^q_λ` of the Chekhov–Fock algebra of an ideal triangulation `lam`,
for a non-zero complex number `q`.

The Chekhov–Fock algebra `T^q_λ` is `Skein.ChekhovFock ℂ q lam.side`: it has an invertible
generator `X i` for every edge `i`, with `X i * X j = q ^ (2 * σ i j) • (X j * X i)`, where
`σ i j = a i j - a j i` and `a i j` counts the corners of the faces in which, seen from inside
the face and looking towards the vertex, the edge `i` is on the left and the edge `j` on the
right.  Its non-zero elements form an Ore set, and the fraction algebra is the localization at
them, `Skein.QuantumTorus.FractionField`: a division algebra over the complex numbers in which
every element is a fraction `P * Q⁻¹` with `P`, `Q` in the Chekhov–Fock algebra and `Q ≠ 0`,
two fractions being equal exactly when they agree after passing to a common denominator.  The
Chekhov–Fock algebra sits in it through `toChekhovFockFraction`.

See more: hiatt-quantum-traces p.5
See more: bonahon-wong-quantum-traces p.7
See more: bonahon-liu-quantum-teichmuller-representations p.2
Convention: stated for every ideal triangulation with finitely many faces, the triangulations of the source being those without boundary edges; fractions are localized on the left, and each is also a right fraction `P * Q⁻¹`. -/
abbrev ChekhovFockFraction (lam : IdealTriangulation S F E) (q : ℂˣ) : Type _ :=
  Skein.QuantumTorus.FractionField ℂ q (edgeForm lam.side)

/-- The embedding of the Chekhov–Fock algebra of an ideal triangulation into its fraction
algebra, as a homomorphism of algebras: an element `P` goes to the fraction with numerator `P`
and denominator `1`. -/
noncomputable def toChekhovFockFraction (lam : IdealTriangulation S F E) (q : ℂˣ) :
    Skein.ChekhovFock ℂ q lam.side →ₐ[ℂ] lam.ChekhovFockFraction q :=
  Skein.QuantumTorus.toFractionField q (edgeForm lam.side)

/-- The fraction with numerator `P` and denominator `1`, as a bare function from the
Chekhov–Fock algebra of an ideal triangulation to its fraction algebra: the function underlying
`toChekhovFockFraction`. -/
noncomputable def ChekhovFockFraction.of (lam : IdealTriangulation S F E) (q : ℂˣ)
    (P : Skein.ChekhovFock ℂ q lam.side) : lam.ChekhovFockFraction q :=
  lam.toChekhovFockFraction q P

end Surface.IdealTriangulation
