/-
The quantization of a Lie bialgebra by a Drinfeld associator, after P. Ševera.
-/
import Canon.Algebra.Lie.Bialgebra.Quantization
import Canon.Published.LieBialgebra.FibreFunctor

/-!
# The quantization of a Lie bialgebra by coinvariants

Let `L` be a Lie bialgebra and `M` its enveloping algebra `U(L)` as a Drinfeld–Yetter module. In the
Drinfeld category of an associator, `M` is a cocommutative coalgebra, and the functor `F` of
coinvariants has natural maps `F(V ⊗ W) → F(V) ⊗ F(W)`. These data turn `F(M ⊗ M)`, which is
`U(L)[[ħ]]`, into a Hopf algebra, a quantization of `L`.

## Main definitions

* `Published.LieBialgebra.coinvariantComul`: the comultiplication of the quantization.
* `Published.LieBialgebra.coinvariantSplit`: the isomorphism that determines its multiplication.
* `Published.LieBialgebra.IsCoinvariantQuantization`: a quantized enveloping algebra is the
  quantization of a Lie bialgebra by an associator.
-/

noncomputable section

open FormalHom TensorProduct

namespace Published.LieBialgebra

open DrinfeldYetterModule

attribute [local instance] envelopingLieRingModule envelopingLieModule

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))) (B : LieBialgebra R L)

/-- The comultiplication of the quantization. It is the map
`F(M ⊗ M) → F((M ⊗ M) ⊗ (M ⊗ M)) → F(M ⊗ M) ⊗ F(M ⊗ M)` that doubles both factors and exchanges the
two middle ones, for `F(M ⊗ M) = U(L)`: the comultiplication of `U(L)` followed by the tensor
structure of the fibre functor. -/
def coinvariantComul [Algebra ℚ R] : ℕ → (UniversalEnvelopingAlgebra R L →ₗ[R]
    UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :=
  comp (fibreTensor Φ (envelopingModule B) (envelopingModule B)) (const Coalgebra.comul)

/-- The map `F(M ⊗ (M ⊗ M)) → F((M ⊗ M) ⊗ (M ⊗ M)) → F(M ⊗ M) ⊗ F(M ⊗ M)` that doubles the middle
factor, for `F(M ⊗ (M ⊗ M)) = U(L) ⊗ U(L)` and `F(M ⊗ M) = U(L)`. -/
def coinvariantSplit : ℕ → (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L →ₗ[R]
    UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :=
  let M := envelopingModule B
  comp (const (TensorProduct.map (coinvariantMap R L _) (coinvariantMap R L _)))
    (comp (assocInv Φ M M (M.tensor M)) (comp (lTensor _ (assocHom Φ M M M))
      (const (TensorProduct.mk R _ _ 1 ∘ₗ Coalgebra.comul.rTensor _))))

/-- The quantized enveloping algebra `A` is the **quantization of the Lie bialgebra** `L` by the
Drinfeld associator `Φ`. Let `M` be the coalgebra `U(L)` in the Drinfeld category of `Φ`, and let
`F` be the functor of coinvariants. The map `u ⊗ v ↦ S u · v` identifies `F(M ⊗ M)` with `U(L)`, and
the structure maps are

* the multiplication `F(M ⊗ M) ⊗ F(M ⊗ M) ← F(M ⊗ (M ⊗ M)) → F(M ⊗ M)`, where the isomorphism to the
  left doubles the middle factor and the map to the right applies the counit to it;
* the comultiplication `F(M ⊗ M) → F((M ⊗ M) ⊗ (M ⊗ M)) → F(M ⊗ M) ⊗ F(M ⊗ M)`, which doubles both
  factors and exchanges the two middle ones.

They determine the unit, the counit and the antipode.

See more: standard notion (P. Ševera, Quantization of Lie bialgebras revisited)
Convention: the middle factors are exchanged by the inverse of the braiding, so that the cobracket of `A` is that of `L` and not its negative. -/
structure IsCoinvariantQuantization [Algebra ℚ R] (A : QUEAlgebra R L) : Prop where
  mul : comp A.mul (coinvariantSplit Φ B) =
    const ((TensorProduct.lid R _).toLinearMap ∘ₗ Coalgebra.counit.rTensor _)
  comul : A.comul = coinvariantComul Φ B

end Published.LieBialgebra
