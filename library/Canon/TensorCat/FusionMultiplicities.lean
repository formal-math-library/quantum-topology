/-
The fusion rules of a fusion category: the family of its fusion multiplicities.
-/
import Canon.TensorCat.Simples

/-!
# The fusion rules of a fusion category

`TensorCat.fusionRules k C` is the family of the fusion multiplicities `N^c_{a,b}` of a linear
monoidal category `C` over a field `k`, indexed by three isomorphism classes `a`, `b`, `c` of
simple objects: the dimension of the space of morphisms from the simple object of the class `c`
to the tensor product of those of the classes `a` and `b`.  For a fusion category these are the
fusion rules of `C`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The fusion rules of a fusion category `C` over a field `k`: the family of the fusion
multiplicities `N^c_{a,b}`, in which `a`, `b`, `c` run over the set `Π_C` of isomorphism
classes of simple objects of `C`.  With a simple object `V_a` fixed in each class `a`, the
multiplicity `N^c_{a,b}` is the dimension over `k` of the space of morphisms from `V_c` to
`V_a ⊗ V_b`.

See more: rowell-wang-math-tqc p.13
Convention: defined for every `k`-linear monoidal category `C`, fusion or not; the dimension is `Module.finrank`, which is `0` for a space of infinite dimension, as never occurs in a fusion category; the index set is `TensorCat.SimpleClass C`; `V_a` is the representative `a.out`, whose choice is immaterial. -/
noncomputable def fusionRules (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (a b c : SimpleClass C) : ℕ :=
  fusionCoeff k a.out b.out c.out

end TensorCat
