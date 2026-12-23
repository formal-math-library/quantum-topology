/-
The homomorphism of operator algebras given by filling the punctures of a surface.
-/
import Canon.Lemmas.QuantumRep.RadicalIdeal

/-!
# Filling the punctures of a surface in its operator algebra

Let `S` be an oriented surface and let `U` be the surface that is left when some punctures are made,
an open subset of `S`.  A framed link of the thickened surface `U × ℝ` is also one of `S × ℝ`, and
this gives a homomorphism from the skein algebra of `U` to that of `S`.

At a parameter `A` the skein algebra of a surface has the operator algebra as a quotient, by the
radical: the skeins that pair to zero with everything that can be glued to the thickened surface.
At the roots of unity of the Witten–Reshetikhin–Turaev theory these are the operators of the theory
on the state space of a closed surface.  The homomorphism of the skein algebras sends the radical to
the radical, so it induces a homomorphism of the operator algebras.

## Main definitions

* `Published3.QuantumRep.fillOperator o U A`: this homomorphism of operator algebras.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The homomorphism of operator algebras given by **filling punctures**: for an open subset `U` of
the oriented surface `S`, such as the complement of finitely many points, it goes from the operator
algebra of `U` to the operator algebra of `S`, each of them the skein algebra of the surface at the
parameter `A` modulo its radical, and sends the class of a framed link of `U × ℝ` to the class of
the same framed link in `S × ℝ`.

See more: korinman-stated-skein-survey p.5
See more: marche-sqrt-minus-one p.2
Convention: several punctures may be filled at once, and `U` may be any open subset of the oriented manifold `S`; the source's map of skein algebras is taken modulo the radicals. -/
def fillOperator (o : Manifold.Orientation I S) (U : TopologicalSpace.Opens S) (A : ℂˣ) :
    (_root_.QuantumRep.radicalIdeal (o.restrictOpens U) A).ringCon.Quotient →ₐ[ℂ]
      (_root_.QuantumRep.radicalIdeal o A).ringCon.Quotient :=
  _root_.QuantumRep.radicalQuotientMap contMDiff_subtype_val Subtype.val_injective
    (o.restrictOpens_preserves U)

end Published3.QuantumRep
