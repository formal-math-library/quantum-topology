import Canon.CategoryTheory.Monoidal.Tensor.Classical
import Mathlib.Data.Complex.Basic

open CategoryTheory MonoidalCategory

namespace RT.Witnesses.CategoryTheory.Monoidal.Tensor.Classical

/-- `Vect`, the finite-dimensional complex vector spaces with the standard tensor product over
`ℂ` and the flip `v ⊗ w ↦ w ⊗ v` as commutativity constraint, is a tensor category in the sense
of Saavedra Rivano and Deligne–Milne: `⊗` is `ℂ`-bilinear on linear maps.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety II, §9, unnumbered (opening paragraph), p. 48.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §1.3, unnumbered,
p. 9.
-/
theorem vect : LinearSymmetricCategory ℂ (FGModuleCat.{0} ℂ) where

end RT.Witnesses.CategoryTheory.Monoidal.Tensor.Classical

