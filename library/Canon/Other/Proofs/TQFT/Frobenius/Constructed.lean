import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.TQFT.Basic
import Canon.Other.Proofs.TQFT.Morse.Operator

/-!
# The theory constructed from a commutative Frobenius algebra

A commutative Frobenius algebra `C` gives a closed one-manifold the labelled tensors over its
components and a bordism the operator of any adapted Morse function.

## Main definitions

* `Canon.TQFT.IsLabelledModel F C ψ`: `ψ` identifies `F` on manifolds with labelled tensors.
* `Canon.TQFT.HasMorseMaps F C ψ`: moreover bordisms act by Morse operators.
* `Canon.TQFT.IsConstructedFrom F C ψ`: `F` is built from `C` by decomposing each bordism.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct Manifold ContDiff

namespace Canon.TQFT

universe u

variable {k : Type u} [CommRing k]

/-- The isomorphisms `ψ` identify the theory `F` on manifolds with the labelled tensors of `C`: the
space of a closed one-manifold with the families of tensors over the numberings of its components,
the structure map of a disjoint union, followed by the map of any diffeomorphism out of it, with
juxtaposition followed by transport of the numberings.

-/
def IsLabelledModel (F : TQFT k 1) (C : CommFrobeniusAlgebra k)
    (ψ : ∀ X, F.toFunctor.obj X ≃ₗ[k] labelledTensor k C.obj.X X.manifold.carrier) : Prop :=
  ∀ (X Y Z : Bord 1) (φ : (X ⊗ Y).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Z.manifold.carrier)
    (hφ : IsOrientationPreserving (X ⊗ Y).manifold.orientation Z.manifold.orientation φ)
    (a : F.toFunctor.obj X) (b : F.toFunctor.obj Y),
    ψ Z (F.toFunctor.map (Bord.ofDiffeomorph φ hφ)
        (Functor.LaxMonoidal.μ F.toFunctor X Y (a ⊗ₜ b))) =
      labelledTensor.mapHomeomorph φ.toHomeomorph
        (labelledTensor.sumEquiv k C.obj.X X.manifold.carrier Y.manifold.carrier
          (ψ X a ⊗ₜ ψ Y b))

/-- The theory `F` has the Morse operators of `C` as its maps: `ψ` identifies it on manifolds with
the labelled tensors of `C`, and the map of a bordism with the operator that `C` gives to any
adapted Morse function on it. -/
def HasMorseMaps (F : TQFT k 1) (C : CommFrobeniusAlgebra k)
    (ψ : ∀ X, F.toFunctor.obj X ≃ₗ[k] labelledTensor k C.obj.X X.manifold.carrier) : Prop :=
  IsLabelledModel F C ψ ∧
    ∀ (X Y : Bord 1) (W : Bordism X.manifold Y.manifold) (f : W.carrier → ℝ)
      (U : labelledTensor k C.obj.X X.manifold.carrier →ₗ[k]
        labelledTensor k C.obj.X Y.manifold.carrier),
      IsMorseOperator C W f U → ∀ a, ψ Y (F.toFunctor.map (Bord.homMk W) a) = U (ψ X a)

/-- The theory `F` is constructed from the commutative Frobenius algebra `C` by means of `ψ`: its
spaces are the labelled tensors, and the map of a bordism is defined by decomposing it into
elementary pieces and composing their operators (product, coproduct, unit or counit on the piece
that changes), the result being the same for every decomposition.

-/
def IsConstructedFrom (F : TQFT k 1) (C : CommFrobeniusAlgebra k)
    (ψ : ∀ X, F.toFunctor.obj X ≃ₗ[k] labelledTensor k C.obj.X X.manifold.carrier) : Prop :=
  HasMorseMaps F C ψ ∧
    ∀ (X Y : Bord 1) (W : Bordism X.manifold Y.manifold), ∃ f U, IsMorseOperator C W f U ∧
      ∀ a, ψ Y (F.toFunctor.map (Bord.homMk W) a) = U (ψ X a)

end Canon.TQFT
