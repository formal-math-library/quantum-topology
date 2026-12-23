import Canon.HigherCat.Gamma

/-!
# The Segal maps of Γ-objects

The Segal morphisms `⟨m⟩ ⟶ ⟨1⟩` compare the value of a functor out of `Γ` at `⟨m⟩` with the `m`-fold
power of its value at `⟨1⟩`.
-/

universe v w

open CategoryTheory Limits HigherCat

namespace Published2.GammaSpace

/-- The Segal map `A⟨m⟩ ⟶ A⟨1⟩ × ⋯ × A⟨1⟩` of a functor `A` from `Γ` to a category `C`, whose
components are the images of the `m` Segal morphisms `⟨m⟩ ⟶ ⟨1⟩`. It is natural in `A`: a natural
transformation from the evaluation at `⟨m⟩` to the `m`-fold power of the evaluation at `⟨1⟩`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22 -/
noncomputable def segalMap (C : Type w) [Category.{v} C] [HasFiniteProducts C] (m : ℕ) :
    (evaluation SegalGamma C).obj m ⟶ ∏ᶜ fun _ : Fin m ↦ (evaluation SegalGamma C).obj (1 : ℕ) :=
  Pi.lift fun β ↦ (evaluation SegalGamma C).map (SegalGamma.segalMorphism m β)

end Published2.GammaSpace
