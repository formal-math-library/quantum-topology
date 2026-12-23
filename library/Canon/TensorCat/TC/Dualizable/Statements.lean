/-
Dualizability of finite tensor categories: separable ones are fully dualizable,
non-semisimple ones are 2-dualizable and not fully dualizable.
-/
import Canon.TensorCat.Separable
import Canon.TensorCat.TC.Dualizable
import Mathlib.Algebra.CharZero.Defs
import Mathlib.FieldTheory.Perfect

/-!
# Which finite tensor categories are fully dualizable

Statements about dualizability in the symmetric monoidal 3-category of finite tensor
categories over a field `k`, finite bimodule categories, right exact bimodule functors and
bimodule transformations. An object is 2-dualizable, or fully dualizable, when it has a
structure `TensorCat.FinTensorCat.TwoDualizability`, or
`TensorCat.FinTensorCat.FullDualizability`.

* `TensorCat.FinTensorCat.nonempty_fullDualizability_of_isSeparable`: over a perfect field,
  separable tensor categories are fully dualizable (Douglas, Schommer-Pries and Snyder).
* `TensorCat.FinTensorCat.isEmpty_fullDualizability_and_nonempty_twoDualizability`: over a
  perfect field, a finite tensor category that is not semisimple is not fully dualizable,
  but is 2-dualizable.
* `TensorCat.FinTensorCat.nonempty_fullDualizability_iff_isMultifusion`: in characteristic
  zero the fully dualizable finite tensor categories are the multifusion categories.
-/

namespace TensorCat

open CategoryTheory

universe w

namespace FinTensorCat

/-- Separable tensor categories are fully dualizable: over a perfect field `k`, a separable
tensor category `C` is a fully dualizable, that is 3-dualizable, object of the symmetric
monoidal 3-category of finite tensor categories over `k`: it has a dual whose evaluation
and coevaluation are part of infinite chains of adjunctions, the units and the counits of
which are part of infinite chains of adjunctions.

Catalogue: qt-cor-separable-tensor-categories-are-fully-dualizable-objects
First proved or stated (we believe): Douglas, Schommer-Pries, Snyder (2013), Dualizable tensor categories. -/
theorem nonempty_fullDualizability_of_isSeparable (k : Type w) [Field k] [PerfectField k]
    (C : FinTensorCat.{w, w, w + 1} k) (hC : IsSeparable k C.carrier) :
    Nonempty C.FullDualizability :=
  sorry

/-- Over a perfect field `k`, a finite tensor category `C` whose underlying category is not
semisimple is not a fully dualizable, that is 3-dualizable, object of the symmetric
monoidal 3-category of finite tensor categories over `k`: it has no full dualizability
structure. It is nevertheless a 2-dualizable object: it has a dual whose evaluation and
coevaluation are part of infinite chains of adjunctions.

Catalogue: qt-prop-a-non-semisimple-finite-tensor-category-is-never-fully-duali
First proved or stated (we believe): Douglas, Schommer-Pries, Snyder (2013), Dualizable tensor categories. -/
theorem isEmpty_fullDualizability_and_nonempty_twoDualizability (k : Type w) [Field k]
    [PerfectField k] (C : FinTensorCat.{w, w, w + 1} k) (hC : ¬ IsSemisimple C.carrier) :
    IsEmpty C.FullDualizability ∧ Nonempty C.TwoDualizability :=
  sorry

/-- Over a field `k` of characteristic zero, a finite tensor category `C` is a fully
dualizable object of the symmetric monoidal 3-category of finite tensor categories over
`k`, that is, it has a full dualizability structure, if and only if it is a multifusion
category, that is, its underlying category is semisimple; the unit object is not required
to be simple.

Catalogue: qt-lem-multifusion-categories-are-the-fully-dualizable-objects-amon
First proved or stated (we believe): Douglas, Schommer-Pries, Snyder (2013), Dualizable tensor categories. -/
theorem nonempty_fullDualizability_iff_isMultifusion (k : Type w) [Field k] [CharZero k]
    (C : FinTensorCat.{w, w, w + 1} k) :
    Nonempty C.FullDualizability ↔ IsMultifusion k C.carrier :=
  sorry

end FinTensorCat

end TensorCat
