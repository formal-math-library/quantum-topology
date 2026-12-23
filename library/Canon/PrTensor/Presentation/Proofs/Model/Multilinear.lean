import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Bifunctor

/-!
# Transformations with a parameter out of a relative Deligne–Kelly product

Transformations between families of cocontinuous linear functors out of a relative Deligne–Kelly
product are determined on pure tensors, and a family there that is natural in the parameter and
respects the balancing extends to one, with the parameter on either side.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensModel

open Canon

universe w v u u₁ u₂ u₃

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{v} L]
  {B : BalancedFunctor k C M N P} (hB : B.IsBalancedDeligneKellyProduct)

namespace BalancedFunctor.IsBalancedDeligneKellyProduct

variable {Q : Type u} [Category.{v} Q]

include hB

/-- Transformations of functors of the product and of a parameter agree when they agree on pure
tensors at every parameter. -/
theorem bifunctorTrans_ext {Φ Ψ : P ⥤ Q ⥤ L} (hΦ : ∀ q, IsCocontinuousLinear k (Φ.flip.obj q))
    (hΨ : ∀ q, IsCocontinuousLinear k (Ψ.flip.obj q)) {α β : Φ ⟶ Ψ}
    (h : ∀ m n q, (α.app ((B.toFunctor.obj m).obj n)).app q =
      (β.app ((B.toFunctor.obj m).obj n)).app q) : α = β :=
  hB.natTrans_ext₂ hΦ hΨ fun m n ↦ NatTrans.ext (funext (h m n))

/-- A family on pure tensors and a parameter, natural in all three variables and commuting with
the balancing, extends to a transformation of functors of two variables. -/
theorem exists_bifunctorTrans {Φ Ψ : P ⥤ Q ⥤ L} (hΦ : ∀ q, IsCocontinuousLinear k (Φ.flip.obj q))
    (hΨ : ∀ q, IsCocontinuousLinear k (Ψ.flip.obj q))
    (φ : ∀ m n q, (Φ.obj ((B.toFunctor.obj m).obj n)).obj q ⟶
      (Ψ.obj ((B.toFunctor.obj m).obj n)).obj q)
    (h₀ : ∀ m n {q q' : Q} (u : q ⟶ q'), (Φ.obj _).map u ≫ φ m n q' = φ m n q ≫ (Ψ.obj _).map u)
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N) q,
      (Φ.map ((B.toFunctor.map f).app n)).app q ≫ φ m' n q =
        φ m n q ≫ (Ψ.map ((B.toFunctor.map f).app n)).app q)
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n') q,
      (Φ.map ((B.toFunctor.obj m).map g)).app q ≫ φ m n' q =
        φ m n q ≫ (Ψ.map ((B.toFunctor.obj m).map g)).app q)
    (h₃ : ∀ m c n q, (Φ.map (B.balance m c n).hom).app q ≫ φ m (c ⊙ₗ n) q =
      φ (m ⊙ᵣ c) n q ≫ (Ψ.map (B.balance m c n).hom).app q) :
    ∃ α : Φ ⟶ Ψ, ∀ m n q, (α.app ((B.toFunctor.obj m).obj n)).app q = φ m n q := by
  obtain ⟨α, hα⟩ := hB.exists_natTrans₂ hΦ hΨ
    (fun m n ↦ { app := φ m n, naturality := fun _ _ u ↦ h₀ m n u })
    (fun f n ↦ NatTrans.ext (funext (h₁ f n))) (fun m _ _ g ↦ NatTrans.ext (funext (h₂ m g)))
    (fun m c n ↦ NatTrans.ext (funext (h₃ m c n)))
  exact ⟨α, fun m n q ↦ congr_app (hα m n) q⟩

end BalancedFunctor.IsBalancedDeligneKellyProduct

end BraidedDualizability.TensModel
