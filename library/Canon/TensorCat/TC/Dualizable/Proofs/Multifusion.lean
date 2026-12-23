/-
Fully dualizable finite tensor categories in characteristic zero are the multifusion
categories: the proof.
-/
import Canon.Lemmas.DrinfeldCenter.CharZeroSeparable
import Canon.Lemmas.TensorCat.Dual.FullyDualizableSemisimple
import Canon.TensorCat.TC.Dualizable.Proofs
import Canon.TensorCat.TC.Dualizable.Statements

/-!
# Fully dualizable finite tensor categories are the multifusion categories: proof

Let `C` be a finite tensor category over a field `k` of characteristic zero.

* If `C` is fully dualizable, its underlying category is semisimple
  (`TensorCat.FinTensorCat.FullDualizability.isSemisimple`), and a finite tensor category
  with a semisimple underlying category is a multifusion category.
* If `C` is a multifusion category, it is separable: its Drinfeld centre is semisimple
  (`TensorCat.IsMultifusion.isSeparable_of_charZero`). Separable tensor categories are fully
  dualizable (`TensorCat.FinTensorCat.nonempty_fullDualizability_of_isSeparable_proved`).

The field need not be algebraically closed and the unit object need not be simple.
-/

namespace TensorCat

open CategoryTheory

universe w

namespace FinTensorCat

/-- **Fully dualizable finite tensor categories are the multifusion categories** (Douglas and
Reutter, §1.4.3, quoting Douglas, Schommer-Pries and Snyder): over a field of characteristic
zero, a finite tensor category is a fully dualizable object of the 3-category of finite tensor
categories if and only if it is a multifusion category.

Route: the source gives no argument: it quotes Douglas, Schommer-Pries and Snyder, *Dualizable
tensor categories*, where the statement is the conjunction of Corollary 3.4.4 (separable tensor
categories are fully dualizable), Theorem 3.4.10 (fully dualizable finite tensor categories are
separable, in particular semisimple) and Corollary 2.6.8 (every finite semisimple tensor category
over a field of characteristic zero is separable). Fully dualizable implies multifusion:
`TensorCat.FinTensorCat.FullDualizability.isSemisimple`; the other fields of
`TensorCat.IsMultifusion` are those of a finite tensor category. Multifusion implies fully
dualizable: `TensorCat.IsMultifusion.isSeparable_of_charZero` (Corollary 2.6.8), then
`TensorCat.FinTensorCat.nonempty_fullDualizability_of_isSeparable_proved` (Corollary 3.4.4).
Departures: (1) Theorem 3.4.10 shows that the Drinfeld centre is semisimple, through its full
dualizability among finite-dimensional algebras, and deduces the semisimplicity of the category from
that of the centre by exact module categories; only the semisimplicity of the category is needed
here, and it is proved directly (`TensorCat.FinTensorCat.isSemisimple_of_zigzag`): the units of the
adjunctions `evᴸ ⊣ ev` and `coev ⊣ coevᴿ` have right adjoints, which are right exact and so take the
unit object of the category of vector spaces to projective objects; hence the evaluation and the
coevaluation are semisimple, and through the first zigzag equivalence every object of the category
is a retract of a projective object. (2) Corollary 2.6.8 is deduced in the source from the theorems
of Etingof, Nikshych and Ostrik on the global dimension over an algebraically closed field of
characteristic zero, the compatibility of the Drinfeld centre with base change, and descent of
semisimplicity; here separability is the semisimplicity of the Drinfeld centre (Corollary 2.5.9 of
that source, the form of `TensorCat.IsSeparable`), proved through von Neumann regularity of the
morphisms of the centre: for an algebraic closure `K` of `k` the Karoubi envelope of the extension
of scalars `TensorCat.ScalarExt k K C` is a multifusion category over `K`
(`TensorCat.ScalarExt.isMultifusion_karoubi`), the morphisms of its centre are regular by averaging
over the simple objects, with weights for which the averaged identity is invertible because the
global dimensions of the diagonal components are not zero (`TensorCat.Ocneanu.exists_averagingData`,
`TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_isMultifusion`), and regularity descends to the
centre of `C` through the envelope and through a `k`-linear retraction of `K` onto `k`
(`TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_karoubi`,
`TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_scalarExt`). -/
theorem nonempty_fullDualizability_iff_isMultifusion_proved (k : Type w) [Field k] [CharZero k]
    (C : FinTensorCat.{w, w, w + 1} k) :
    Nonempty C.FullDualizability ↔ IsMultifusion k C.carrier :=
  ⟨fun ⟨t⟩ =>
    { C.isFiniteAbelian, t.isSemisimple with
      rigid := C.rigid
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance },
    fun _ => nonempty_fullDualizability_of_isSeparable_proved k C
      (IsMultifusion.isSeparable_of_charZero k C.carrier)⟩

end FinTensorCat

end TensorCat
