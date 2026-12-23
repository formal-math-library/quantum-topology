import Canon.Bordism.OpenClosed.TQFT
import Canon.Lemmas.Links3.Category.CopyBraided
import Canon.Lemmas.Links3.Frobenius.FreeEvaluation
import Canon.Lemmas.OpenClosedTFT.Free
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators
import Canon.Published3.OpenClosed.KnowledgeableFrobenius

/-!
# The open-closed theory of a knowledgeable Frobenius algebra

A knowledgeable Frobenius algebra `(A, C, ι, ι*)` in a symmetric monoidal category determines an
open-closed topological quantum field theory: the interval goes to `A`, the circle to `C`, and every
surface to the composite of structure maps that belongs to a decomposition of it into generators.

## Main definitions

* `Published3.KnowledgeableFrobenius.states K l`: the tensor product of copies of `A` and `C` for a
  sequence `l`.
* `Published3.KnowledgeableFrobenius.theory K`: the theory of `K`.
-/

open CategoryTheory MonoidalCategory Published3.OpenClosed

universe v u

noncomputable section

namespace Published3.KnowledgeableFrobenius

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V)

/-- The **states of a sequence** of circles and intervals for the knowledgeable Frobenius algebra
`K = (A, C, ι, ι*)`: the tensor product of a copy of `C` for every circle and a copy of `A` for
every interval of the sequence.

See more: lauda-pfeiffer-open-closed-strings p.40
Convention: a circle is the entry `0` and an interval the entry `1`; the parentheses stand to the right and the unit object is the last factor. -/
def states : List (Fin 2) → V
  | [] => 𝟙_ V
  | 0 :: l => K.C ⊗ states l
  | 1 :: l => K.A ⊗ states l

namespace theory

instance : (evaluation V knowledgeableFrobenius).IsEquivalence :=
  isEquivalence_evaluation OpenClosedWord.planarGenerators.isFree V

/-- An open-closed theory whose knowledgeable Frobenius algebra is isomorphic to `K`. -/
def realization : OpenClosedTQFT V :=
  (evaluation V knowledgeableFrobenius).objPreimage K

/-- The knowledgeable Frobenius algebra of `realization K` is isomorphic to `K`. -/
def realizationIso : map (realization K).toFunctor knowledgeableFrobenius ≅ K :=
  (evaluation V knowledgeableFrobenius).objObjPreimageIso K

/-- The state spaces of `realization K` are isomorphic to the tensor products of `A` and `C`. -/
def statesIso : ∀ l : List (Fin 2), (realization K).obj ⟨l⟩ ≅ states K l
  | [] => (Functor.Monoidal.εIso (realization K).toFunctor).symm
  | 0 :: l => (Functor.Monoidal.μIso (realization K).toFunctor OpenClosedWord.circle ⟨l⟩).symm ≪≫
      (isoC (realizationIso K) ⊗ᵢ statesIso l)
  | 1 :: l => (Functor.Monoidal.μIso (realization K).toFunctor OpenClosedWord.interval ⟨l⟩).symm ≪≫
      (isoA (realizationIso K) ⊗ᵢ statesIso l)

end theory

open theory in
/-- The **open-closed TQFT of a knowledgeable Frobenius algebra** `K = (A, C, ι, ι*)`: the symmetric
monoidal functor `Ξ` from `2Cob^ext` that sends a sequence of circles and intervals to the tensor
product of copies of `C` and `A` and the ten generators to the structure maps of `K`.  On a general
surface its value is the composite of the values on the generators from which the surface is glued.

It is determined up to isomorphism, since `2Cob^ext` is free on its knowledgeable Frobenius algebra.

See more: lauda-pfeiffer-open-closed-strings p.40, lauda-pfeiffer-open-closed-strings p.41
Convention: in the tensor product of copies of `C` and `A` the parentheses stand to the right and the unit object is the last factor. -/
def theory : OpenClosedTQFT V :=
  BraidedFunctor.copyObj (realization K) (fun v => states K v.seq) fun v => statesIso K v.seq

end Published3.KnowledgeableFrobenius
