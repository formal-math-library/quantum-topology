/-
The duality permutation of a finite tensor category.
-/
import Canon.TensorCat.Simples
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# The duality permutation of a finite tensor category

In a finite tensor category `C` every simple object `X` has a projective cover `P_X`, an
indecomposable projective object with `X` as its only simple quotient. The dual of an
indecomposable projective object is again one, so the dual `P_X*` is the projective cover of
a simple object, determined up to isomorphism by the class of `X`. This gives a permutation
`D` of the set `O(C)` of isomorphism classes of simple objects; its value at the class of the
unit object is the distinguished index `ρ` of `C`.

* `TensorCat.dualityPermutation a`: the class `D(a)`, with `P_a* ≅ P_{D(a)}`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

open Classical in
/-- The **duality permutation** `D` of a finite tensor category `C`, a map from the set
`O(C)` of isomorphism classes of simple objects to itself: `D(a)` is the class `b` such that
the dual of the projective cover of the objects of `a` is the projective cover of the objects
of `b`, that is `P_a* ≅ P_b`. Here a projective cover of `X` is an epimorphism `p : P ⟶ X`
from a projective object that is essential: a morphism `z` to `P` is an epimorphism as soon
as `z ≫ p` is one. An object `Q` is the dual `P*` of `P` when there are an evaluation
`Q ⊗ P ⟶ 𝟙` and a coevaluation `𝟙 ⟶ P ⊗ Q` that satisfy the two zigzag identities. The
distinguished index `ρ` of `C` is the value of `D` at the class of the unit object.

Convention: written for every monoidal category with zero morphisms, with `D(a) = a` when no class `b` is as required; in a finite tensor category exactly one is. `P*` is the source's left dual, Mathlib's right dual. The source's index `ρ` is `D(0)`, the value at the class of `𝟙`.

See more: egno-tensor-categories p.143
See more: egno-tensor-categories p.143 -/
noncomputable def dualityPermutation {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [MonoidalCategory C] (a : SimpleClass C) : SimpleClass C :=
  if h : ∃ b : SimpleClass C, ∃ (P Q : C) (p : P ⟶ a.out) (q : Q ⟶ b.out),
      Nonempty (ExactPairing P Q) ∧
      (Projective P ∧ Epi p ∧ ∀ (Z : C) (z : Z ⟶ P), Epi (z ≫ p) → Epi z) ∧
      (Projective Q ∧ Epi q ∧ ∀ (Z : C) (z : Z ⟶ Q), Epi (z ≫ q) → Epi z)
  then h.choose else a

end TensorCat
