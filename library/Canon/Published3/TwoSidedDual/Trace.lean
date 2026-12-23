/-
The traces of an object with a chosen two-sided dual.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Conjugate

/-!
# Traces for a chosen two-sided dual

A two-sided dual `D : CategoryTheory.TwoSidedDual X` of an object `X` of a monoidal category is an
object `X* = D.obj` with two dualities, one with `𝟙 ⟶ X ⊗ X*` and `X* ⊗ X ⟶ 𝟙`, and one with
`𝟙 ⟶ X* ⊗ X` and `X ⊗ X* ⟶ 𝟙`. These four morphisms close a strand labelled `X` into a loop, on
either side.

* `Published3.TwoSidedDual.rightTrace D f` and `Published3.TwoSidedDual.leftTrace D f`: the two
  traces of an endomorphism `f` of `X`, endomorphisms of the unit object.

In a pivotal category every object has such a dual, and these are its traces.
-/

namespace Published3.TwoSidedDual

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The right trace of an endomorphism `f` of an object `X` with a two-sided dual `X*`: the
composite `𝟙 ⟶ X ⊗ X* ⟶ X ⊗ X* ⟶ 𝟙` of the coevaluation of one duality, `f ⊗ id`, and the
evaluation of the other. The dual strand lies on the right.

See more: geer-patureau-virelizier-traces-ideals p.3
Convention: the trace that closes the strand on the right, with the dual as right tensor factor, is called right, as in Geer, Patureau-Mirand and Virelizier; Müger calls it the left trace. The source's pivotal category is replaced by one object with a chosen two-sided dual. -/
def rightTrace (D : CategoryTheory.TwoSidedDual X) (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  D.rightPairing.coevaluation' ≫ f ▷ D.obj ≫ D.leftPairing.evaluation'

/-- The left trace of an endomorphism `f` of an object `X` with a two-sided dual `X*`: the
composite `𝟙 ⟶ X* ⊗ X ⟶ X* ⊗ X ⟶ 𝟙` of the coevaluation of one duality, `id ⊗ f`, and the
evaluation of the other. The dual strand lies on the left.

See more: geer-patureau-virelizier-traces-ideals p.3
Convention: the trace that closes the strand on the left, with the dual as left tensor factor, is called left, as in Geer, Patureau-Mirand and Virelizier; Müger calls it the right trace. The source's pivotal category is replaced by one object with a chosen two-sided dual. -/
def leftTrace (D : CategoryTheory.TwoSidedDual X) (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  D.leftPairing.coevaluation' ≫ D.obj ◁ f ≫ D.rightPairing.evaluation'

end Published3.TwoSidedDual
