/-
The twist of a quasitriangular Lie bialgebra that comes from the fibre functor.
-/
import Canon.Published.LieBialgebra.FibreFunctor
import Canon.Published.LieBialgebra.Quasitriangular

/-!
# The twist of a quasitriangular Lie bialgebra

For a quasitriangular Lie bialgebra `L` every module of the Lie algebra is a Drinfeld–Yetter module.
On these modules the tensor structure of the fibre functor is the multiplication by a series `F` in
`ħ` with coefficients in `U(L) ⊗ U(L)`, its value at `1 ⊗ 1`. This is the twist of Etingof and
Kazhdan: with the comultiplication `x ↦ F Δ(x) F⁻¹` the algebra `U(L)[[ħ]]` is a quantization of `L`.

## Main definitions

* `Published.LieBialgebra.fibreTwist`: the twist.
-/

noncomputable section

open TensorProduct

namespace Published.LieBialgebra

attribute [local instance] envelopingLieRingModule envelopingLieModule

variable {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] {B : LieBialgebra R L}
  {r : L ⊗[R] L}

/-- The **twist of a quasitriangular Lie bialgebra** `L`, for an associator `Φ`. It is the series `F`
in `ħ` with coefficients in `U(L) ⊗ U(L)` that is the value at `1 ⊗ 1` of the tensor structure of the
fibre functor. Here `U(L)`, with the left multiplication as action, is a Drinfeld–Yetter module by
means of `r`.

See more: standard notion (P. Ševera, Quantization of Lie bialgebras revisited) -/
def fibreTwist (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)))
    (h : B.IsQuasitriangular r) :
    PowerSeries (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :=
  PowerSeries.mk fun n =>
    (DrinfeldYetterModule.ofQuasitriangular h (UniversalEnvelopingAlgebra R L)).fibreTensor Φ
      (DrinfeldYetterModule.ofQuasitriangular h (UniversalEnvelopingAlgebra R L)) n (1 ⊗ₜ 1)

end Published.LieBialgebra
