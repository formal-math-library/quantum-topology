import Canon.TensorCat.Simples
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The fusion rules of a fusion category

Fusion rules on a label type `ι` with a distinguished label `0` are a family of multiplicities
`N i j l : ℕ`, read as the number of times the label `l` occurs in the product of the labels `i`
and `j`. A fusion category over an algebraically closed field has these fusion rules when its
simple objects, up to isomorphism, are labelled by `ι`, the unit object carries the label `0`,
and the simple object of label `l` occurs `N i j l` times in the tensor product of those of
labels `i` and `j`.

* `TensorCat.RealisesFusionRules k N L`: the conditions on the family `L : ι → C`, stated in any
  `k`-linear monoidal category.
* `TensorCat.HasFusionRules k N L`: the fusion category `C` has the fusion rules `N`, its simple
  objects being labelled by `L : ι → C`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u t

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The family `L : ι → C` of objects of a `k`-linear monoidal category realises the multiplicities
`N` on the label type `ι`: the object `L 0` is isomorphic to the unit object, every `L i` is
simple, `L i` and `L j` are isomorphic only when `i = j`, every simple object is isomorphic to
some `L i`, and for all labels `i`, `j`, `l` the space of morphisms from `L l` to `L i ⊗ L j` has
dimension `N i j l` (`Module.finrank`, which is `0` in infinite dimension). These are the
conditions of `TensorCat.HasFusionRules`, in a form that can be stated and used in every
`k`-linear monoidal category. -/
def RealisesFusionRules {ι : Type t} [Zero ι] (N : ι → ι → ι → ℕ) (L : ι → C) : Prop :=
  Nonempty (L 0 ≅ 𝟙_ C) ∧ (∀ i, Simple (L i)) ∧ (∀ i j, Nonempty (L i ≅ L j) → i = j) ∧
    (∀ X : C, Simple X → ∃ i, Nonempty (X ≅ L i)) ∧
    ∀ i j l, fusionCoeff k (L i) (L j) (L l) = N i j l

/-- The fusion category `C` over the algebraically closed field `k` has the fusion rules `N` on
the label type `ι`, its simple objects being labelled by the family `L : ι → C`: the object
`L 0` is isomorphic to the unit object, every `L i` is simple, `L i` and `L j` are isomorphic
only when `i = j`, every simple object is isomorphic to some `L i`, and for all labels `i`, `j`,
`l` the space of morphisms from `L l` to `L i ⊗ L j` has dimension `N i j l`. So `L` is a
bijection from the labels onto the isomorphism classes of simple objects, and `L i ⊗ L j` is a
direct sum of objects `L l` in which each label `l` occurs `N i j l` times.

See more: rowell-wang-math-tqc p.13
See more: rowell-wang-math-tqc p.10
See more: rowell-stong-wang-classification-mtc p.6
See more: rowell-stong-wang-classification-mtc p.7
Convention: the labelling `L` is part of the data, with the unit object at the label `0`, as in the sources; `N i j l` is given as `dim Hom(L l, L i ⊗ L j)`, which here is the multiplicity of `L l` in `L i ⊗ L j`; `k` is any algebraically closed field, the sources' being `ℂ`. -/
def HasFusionRules [IsAlgClosed k] [IsFusion k C] {ι : Type t} [Zero ι] (N : ι → ι → ι → ℕ)
    (L : ι → C) : Prop :=
  RealisesFusionRules k N L

end TensorCat
