/-
Tests for the bracket of a Lie superalgebra as a map from its tensor square.
-/
import Canon.Lemmas.Links2.LieSuper.Leibniz
import Canon.Lemmas.Links2.LieSuper.OspOneTwo
import Canon.Published2.LieSuper.BracketHom
import Canon.Published2.LieSuper.OfLieAlgebra
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Tests for the bracket as a map from the tensor square

The map commutes with the even part. Two values are computed for `osp(1|2)`. For a Lie algebra it is
Mathlib's map.
-/

namespace Published2.LieSuper.BracketHomSanity

open TensorProduct

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- **Property.** The map commutes with the actions of an even element `x` on `g ⊗ g` and on `g`. -/
theorem bracketHom_equivariant (g : LieSuperalgebraB R L) {x : L} (hx : x ∈ g.part 0)
    (t : L ⊗[R] L) : bracketHom g ((g.bracket x).rTensor L t + (g.bracket x).lTensor L t) =
      g.bracket x (bracketHom g t) := by
  induction t with
  | zero => simp
  | add t u ht hu =>
    rw [map_add (bracketHom g) t u, map_add (g.bracket x), ← ht, ← hu]
    simp only [map_add]
    abel
  | tmul y z => exact (bracket_leibniz_of_even g hx y z).symm

/-- **Value.** In `osp(1|2)` the map sends `h ⊗ e` to `2e` and `q₁ ⊗ q₂` to `h`. -/
theorem bracketHom_osp :
    bracketHom (ospOneTwo ℚ) (![1, 0, 0, 0, 0] ⊗ₜ ![0, 1, 0, 0, 0]) = ![0, 2, 0, 0, 0] ∧
      bracketHom (ospOneTwo ℚ) (![0, 0, 0, 1, 0] ⊗ₜ ![0, 0, 0, 0, 1]) = ![1, 0, 0, 0, 0] := by
  constructor <;> ext k <;> fin_cases k <;> simp [bracketHom, ospOneTwo_bracket]

/-- **Link.** For a Lie algebra the map is the one that Mathlib has for its adjoint module. -/
theorem bracketHom_ofLieAlgebra {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (t : L ⊗[R] L) :
    bracketHom (ofLieAlgebra R L) t = LieModule.toModuleHom R L L t := by
  induction t with
  | zero => simp
  | add t u ht hu => rw [map_add, map_add, ht, hu]
  | tmul y z => rfl

end Published2.LieSuper.BracketHomSanity
