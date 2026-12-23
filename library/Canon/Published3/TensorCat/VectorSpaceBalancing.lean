/-
The canonical balancing over vector spaces of a cocontinuous functor of two variables.
-/
import Canon.Lemmas.BraidedDualizability.BilinearBalancing

/-!
# Balancings over vector spaces

Let vector spaces act on `M` from the right and on `N` from the left, linearly and cocontinuously.
A vector space is a direct sum of lines, so that `m ⊙ᵣ V` is a direct sum of copies of `m`.  A
functor of two variables that is linear and cocontinuous in each of them preserves these sums, and
therefore carries a balancing over vector spaces.  No other balancing exists: over vector spaces,
balanced functors are the same as functors of two variables.

## Main definition

* `Published3.vectorSpaceBalancing`: this balancing `F (m ⊙ᵣ V, n) ≅ F (m, V ⊙ₗ n)`.
-/

namespace Published3

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (ModuleCat.{u} k) M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (ModuleCat.{u} k) N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- The **canonical balancing** over vector spaces of a functor `F : M × N → L` that is linear and
cocontinuous in each variable: the isomorphism `F (m ⊙ᵣ V, n) ≅ F (m, V ⊙ₗ n)` that is natural in
the vector space `V` and for the line `V = k` comes from the unitors `m ⊙ᵣ k ≅ m` and `k ⊙ₗ n ≅ n`
of the two actions.  The actions are linear and cocontinuous in the vector space, as `hM` and `hN`
say.

See more: standard textbooks
Convention: the functor of two variables is given in curried form `M ⥤ N ⥤ L`. -/
noncomputable def vectorSpaceBalancing
    (hM : ∀ m : M, IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj m))
    (hN : ∀ n : N, IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj n))
    {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F) (m : M) (V : ModuleCat.{u} k) (n : N) :
    (F.obj (m ⊙ᵣ V)).obj n ≅ (F.obj m).obj (V ⊙ₗ n) :=
  (exists_iso_app_tensorUnit ((hM m).comp k (hF.2 n)) ((hN n).comp k (hF.1 m))
    ((F.mapIso (ρᵣ m)).app n ≪≫ (F.obj m).mapIso (λₗ n).symm)).choose.app V

end Published3
