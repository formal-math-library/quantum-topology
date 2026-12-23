import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.TensorCat.VecG.Untwisted

/-!
# Pushforward of graded vector spaces

A homomorphism of groups `f : H →* K` turns a vector space graded by `H` into one graded by `K`.

## Main definitions

* `Published2.GradedVect.pushforward k f`: the monoidal functor from `Vec_H` to `Vec_K`.
-/

namespace Published2.GradedVect

open CategoryTheory TensorCat

universe u v₁ v₂

variable (k : Type u) [CommRing k] {H : Type v₁} [Group H] {K : Type v₂} [Group K]

/-- The functor from `H`-graded to `K`-graded vector spaces of a group homomorphism `f : H →* K`. It
leaves the vector spaces and the linear maps as they are, and gives the degree `f h` to a vector of
degree `h`.

See more: egno-tensor-categories p.49 -/
def pushforward (f : H →* K) : UntwistedVecG k H ⥤ UntwistedVecG k K :=
  VecG.pushforward ⟨f, fun _ _ _ => rfl⟩

/-- The pushforward of graded vector spaces along a group homomorphism `f` is a monoidal functor:
the spaces `f_* V ⊗ f_* W` and `f_* (V ⊗ W)` are the same.

See more: egno-tensor-categories p.49 -/
instance monoidal (f : H →* K) : (pushforward k f).Monoidal :=
  VecG.pushforward_monoidal _

end Published2.GradedVect
