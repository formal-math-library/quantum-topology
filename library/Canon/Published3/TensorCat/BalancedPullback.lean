/-
The pullback of a balanced functor along module functors in its two variables.
-/
import Canon.Lemmas.TensorCat.RelativeDeligneUnit

/-!
# Pullbacks of balanced functors

Let a monoidal category `C` act on `M` and `M'` from the right and on `N` and `N'` from the left.  A
`C`-balanced functor `M' × N' → L` can be restricted along module functors `M ⥤ M'` and `N ⥤ N'`.
This makes the relative Deligne tensor product a functor of the two module categories.

## Main definition

* `Published3.balancedPullback B F hF G hG`: the balanced functor `(m, n) ↦ B (F m, G n)`.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

universe w v u

/-- The **pullback** of a `C`-balanced functor `B : M' × N' → L` along right exact `k`-linear
functors `F : M ⥤ M'` of right `C`-module categories and `G : N ⥤ N'` of left `C`-module categories:
the `C`-balanced functor `(m, n) ↦ B (F m, G n)`, whose balancing is
`B (F (m ⊙ᵣ c), G n) ≅ B (F m ⊙ᵣ c, G n) ≅ B (F m, c ⊙ₗ G n) ≅ B (F m, G (c ⊙ₗ n))`.

See more: standard notion (C. Douglas, C. Schommer-Pries, N. Snyder, The balanced tensor product of module
categories) -/
noncomputable def balancedPullback {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {M M' : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] [Category.{v} M'] [Preadditive M'] [Linear k M']
    [MonoidalRightAction C M'] {N N' : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] [Category.{v} N'] [Preadditive N'] [Linear k N']
    [MonoidalLeftAction C N'] {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    (B : BalancedFunctor k C M' N' L) (F : M ⥤ M') [F.RightLinear C] (hF : IsRightExactLinear k F)
    (G : N ⥤ N') [G.LeftLinear C] (hG : IsRightExactLinear k G) : BalancedFunctor k C M N L where
  functor := F ⋙ B.functor ⋙ (Functor.whiskeringLeft N N' L).obj G
  isRightExactBilinear :=
    ⟨fun m => hG.comp (B.isRightExactBilinear.1 (F.obj m)),
      fun n => hF.comp (B.isRightExactBilinear.2 (G.obj n))⟩
  balancing := B.restrictBalancing F G
  balancing_naturality := B.restrictBalancing_naturality F G
  pentagon := B.restrictBalancing_pentagon F G
  triangle := B.restrictBalancing_triangle F G

end Published3
