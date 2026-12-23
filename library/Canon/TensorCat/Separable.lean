/-
Separable tensor categories.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.DrinfeldCenter
import Mathlib.FieldTheory.Perfect

/-!
# Separable tensor categories

A finite semisimple tensor category (a multifusion category, `TensorCat.IsMultifusion`) over a
perfect field is separable when its Drinfeld centre `TensorCat.DrinfeldCenter` is again
semisimple.  This is the condition of Douglas, Schommer-Pries and Snyder under which a tensor
category is fully dualizable; it holds for every multifusion category in characteristic zero
and fails for the category of vector spaces graded by a cyclic group of order `p` in
characteristic `p`.  Over a field that is not perfect no category is called separable.

* `TensorCat.IsSeparable k C`: the `k`-linear monoidal category `C` is a separable tensor
  category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A `k`-linear monoidal category `C` is a separable tensor category when the field `k` is
perfect, `C` is a multifusion category, that is a finite semisimple abelian rigid monoidal
category with bilinear tensor product, and its Drinfeld centre is semisimple: every object
of the centre is a finite direct sum of simple objects of the centre. The additivity of the
tensor product, which is part of being multifusion, is named once more because the zero
morphisms and the sums of the centre rest on it: the centre is taken with the additive and
`k`-linear structure inherited from `C`, in which morphisms of the centre are added and
multiplied by scalars as morphisms of `C`, and there is exactly one such structure.

Convention: separability is taken in the equivalent form of Corollary 2.5.9, semisimplicity of the Drinfeld centre (objects with half-braidings), over a perfect field as in the source; over a field that is not perfect, outside the source's setting, no category is separable.

See more: dsps-dualizable-tensor-categories p.57 -/
def IsSeparable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  PerfectField k ∧ IsMultifusion k C ∧
    ∃ (_ : MonoidalPreadditive C) (_ : Preadditive (DrinfeldCenter C))
      (_ : Linear k (DrinfeldCenter C)),
      DrinfeldCenter.IsInherited k C ∧ IsSemisimple (DrinfeldCenter C)

end TensorCat
