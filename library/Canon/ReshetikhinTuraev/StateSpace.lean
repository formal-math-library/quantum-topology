import Canon.BraidRep.Basic
import Canon.TensorCat.Simples
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The state spaces of the Reshetikhin–Turaev theory

The three-dimensional topological field theory that Reshetikhin and Turaev build from a
modular category `C` over a field `k` assigns a `k`-vector space to every closed oriented
surface. For a surface of genus `g` it is the space of morphisms from the unit object to the
`g`-th tensor power of the object `H = ⨁ V ⊗ V*`, the sum running over the isomorphism classes
of simple objects (Bartlett, formulas (5.26)–(5.28)).

## Main definitions

* `ReshetikhinTuraev.handleObject C`: the object `H`.
* `ReshetikhinTuraev.stateSpace k C g`: the `k`-vector space of morphisms `𝟙 ⟶ H ⊗ (H ⊗ ⋯)`,
  with `g` factors `H`.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

/-- The object `H = ⨁ V ⊗ V*` of a category with finitely many isomorphism classes of simple
objects: the direct sum, over these classes, of the tensor products of a representative `V` of
the class with its dual `V*`.

Convention: the class `a` is represented by `a.out`; `V*` is the dual with evaluation `V* ⊗ V ⟶ 𝟙`, Mathlib's right dual; other choices give an isomorphic object. Any preadditive monoidal category with right duals, finite direct sums and finitely many simple classes is allowed; the source's is modular.

See more: bartlett-thesis-categorical-aspects-tqft p.89 -/
noncomputable def handleObject (C : Type u) [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [RightRigidCategory C] [HasFiniteBiproducts C]
    [Finite (SimpleClass C)] : C :=
  ⨁ fun a : SimpleClass C => a.out ⊗ (a.out)ᘁ

/-- The state space of genus `g` of a `k`-linear category `C`: the `k`-vector space of
morphisms from the unit object to the `g`-th tensor power of the object `H = ⨁ V ⊗ V*`. For a
modular category `C` this is the definition, in formula (5.28) of Bartlett's thesis, of the
vector space `Z(Σ_g)` of a closed surface of genus `g` in the Reshetikhin–Turaev theory of `C`.

Convention: `H` is `handleObject C` and the power is `BraidRep.tensorPow`, bracketed to the right; other bracketings give isomorphic spaces. Any linear monoidal category with right duals, finite direct sums and finitely many simple classes is allowed; the source's is modular.

See more: bartlett-thesis-categorical-aspects-tqft p.89 -/
noncomputable def stateSpace (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [HasFiniteBiproducts C] [Finite (SimpleClass C)] (g : ℕ) : ModuleCat.{v} k :=
  ModuleCat.of k (𝟙_ C ⟶ BraidRep.tensorPow (handleObject C) g)

end ReshetikhinTuraev
