/-
The fibre functor on the Drinfeld–Yetter modules over a Lie bialgebra.
-/
import Canon.Published.LieBialgebra.Constraints
import Canon.Published.LieBialgebra.EnvelopingModule
import Canon.Published.LieBialgebra.TensorProduct
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic

/-!
# The fibre functor on Drinfeld–Yetter modules

Let `L` be a Lie bialgebra. The enveloping algebra `U(L)` is a cocommutative coalgebra in the
Drinfeld category of the Drinfeld–Yetter modules over `L`. The fibre functor sends a Drinfeld–Yetter
module `V` to the coinvariants of `U(L) ⊗ V`, the quotient by the image of the action of `L`. This
quotient is `V` again, but the comultiplication of `U(L)` and the braiding give the functor a tensor
structure that is not the trivial one. The bialgebra that acts on the values of the fibre functor is
the quantization of `L`.

## Main definitions

* `Published.LieBialgebra.coinvariantMap`: the map `U(L) ⊗ V → V` that identifies the coinvariants
  with `V`.
* `Published.LieBialgebra.DrinfeldYetterModule.interchange`: the exchange of the two middle factors
  of a tensor product of four modules in the Drinfeld category.
* `Published.LieBialgebra.DrinfeldYetterModule.fibreTensor`: the tensor structure of the fibre
  functor.
-/

noncomputable section

open FormalHom TensorProduct

namespace Published.LieBialgebra

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] envelopingLieRingModule envelopingLieModule

variable {R L V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
  [LieRingModule L V] [LieModule R L V] [AddCommGroup W] [Module R W] [LieRingModule L W]
  [LieModule R L W] {B : LieBialgebra R L}

variable (R L V) in
/-- The linear map `U(L) ⊗ V → V` that sends `u ⊗ v` to `S u · v`, with `S` the antipode. It
identifies the coinvariants of the module `U(L) ⊗ V` of the Lie algebra `L` with `V`. -/
def coinvariantMap : UniversalEnvelopingAlgebra R L ⊗[R] V →ₗ[R] V :=
  TensorProduct.lift ((UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L V)).toLinearMap ∘ₗ
    HopfAlgebra.antipode R)

namespace DrinfeldYetterModule

variable [Algebra ℚ R] (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)))

/-- The exchange `(V ⊗ W) ⊗ (X ⊗ Y) → (V ⊗ X) ⊗ (W ⊗ Y)` of the two middle factors in the Drinfeld
category of an associator `Φ`. The factors are exchanged by the inverse `W ⊗ X → X ⊗ W` of the
braiding. -/
def interchange {X Y : Type*} [AddCommGroup X] [Module R X] [LieRingModule L X] [LieModule R L X]
    [AddCommGroup Y] [Module R Y] [LieRingModule L Y] [LieModule R L Y]
    (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) (P : DrinfeldYetterModule B X)
    (Q : DrinfeldYetterModule B Y) :
    ℕ → ((V ⊗[R] W) ⊗[R] (X ⊗[R] Y) →ₗ[R] (V ⊗[R] X) ⊗[R] (W ⊗[R] Y)) :=
  comp (assocInv Φ M P (N.tensor Q)) (comp (lTensor V (comp (assocHom Φ P N Q)
    (comp (rTensor Y (braidInv P N)) (assocInv Φ N P Q)))) (assocHom Φ M N (P.tensor Q)))

/-- The **tensor structure of the fibre functor** on the Drinfeld–Yetter modules over a Lie bialgebra
`L`, for an associator `Φ`. The fibre functor sends `V` to the coinvariants of `U(L) ⊗ V`, which the
map `u ⊗ v ↦ S u · v` identifies with `V`. Its tensor structure is the series of linear maps
`V ⊗ W → V ⊗ W` that is induced by the morphism
`U(L) ⊗ (V ⊗ W) → (U(L) ⊗ U(L)) ⊗ (V ⊗ W) → (U(L) ⊗ V) ⊗ (U(L) ⊗ W)` of the Drinfeld category, the
comultiplication of `U(L)` followed by the exchange of the two middle factors. The coinvariant that
is identified with a tensor `t` in `V ⊗ W` is represented by `1 ⊗ t`.

See more: standard notion (P. Ševera, Quantization of Lie bialgebras revisited)
Convention: the middle factors are exchanged by the inverse of the braiding, as Etingof and Kazhdan do for their fibre functor. -/
def fibreTensor (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W) :
    ℕ → (V ⊗[R] W →ₗ[R] V ⊗[R] W) :=
  comp (const (TensorProduct.map (coinvariantMap R L V) (coinvariantMap R L W)))
    (comp (interchange Φ (envelopingModule B) (envelopingModule B) M N)
      (const (TensorProduct.mk R _ (V ⊗[R] W) (1 ⊗ₜ 1))))

end DrinfeldYetterModule

end Published.LieBialgebra
