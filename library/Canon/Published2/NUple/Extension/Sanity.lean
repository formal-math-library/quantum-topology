/-
Tests for the extension to a higher dimension.
-/
import Canon.HigherCat.Extension.Sanity
import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.OneFold
import Canon.Published2.NUple.Extension

/-!
# Tests for the extension to a higher dimension

* Adding one index is the extension of the library, and adding `k + 1` indices is adding `k` and
  then one more.
* The truncation of the extension is the original space, and the extension of a complete n-fold
  Segal space is a complete (n+k)-fold one.
* The number of simplices in some levels of the extension of an interval.
-/

namespace Published2.NUpleExtensionSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace NUple

/-- Adding no index changes nothing. -/
theorem extension_zero (n : ℕ) : extension.{u} n 0 = 𝟭 _ := rfl

/-- Adding one index is the extension functor of the library. -/
theorem extension_one (n : ℕ) : extension.{u} n 1 = extensionFunctor n := rfl

/-- Adding `k + 1` indices is adding `k` indices and then one more. -/
theorem extension_succ (n k : ℕ) :
    extension.{u} n (k + 1) = extension n k ⋙ extensionFunctor (n + k) := rfl

/-- The truncation of the extension is the original space. -/
theorem extension_comp_truncation (n k : ℕ) : extension.{u} n k ⋙ truncation n k = 𝟭 _ := by
  have h : appendZeroFunctor n k ⋙ Functor.pi' (fun j =>
      Pi.eval (fun _ : Fin (n + k) => SimplexCategory) (j.castAdd k)) = 𝟭 _ :=
    Functor.pi_ext _ _ (appendZeroFunctor_comp_eval_castAdd n k)
  exact congrArg (fun F : (Fin n → SimplexCategory) ⥤ (Fin n → SimplexCategory) =>
    (Functor.whiskeringLeft _ _ SSet.{u}).obj F.op) h

/-- The extension of a complete n-fold Segal space is a complete (n+k)-fold Segal space. -/
theorem isCompleteNFoldSegal_extension {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) (k : ℕ) : IsCompleteNFoldSegal ((extension n k).obj X) := by
  induction k with
  | zero => exact hX
  | succ k ih => exact isCompleteNFoldSegal_extensionFunctor_obj ih

/-- The extension of an interval in the first of two directions has three arrows in this direction
and two, both identities, in the other. -/
theorem card_extension_interval :
    Nat.card ((((extension.{0} 1 1).obj (ofSimplicial.obj (Δ[1] ⋙ discrete))).obj
      (op ![⦋1⦌, ⦋0⦌])) _⦋0⦌) = 3 ∧
    Nat.card ((((extension.{0} 1 1).obj (ofSimplicial.obj (Δ[1] ⋙ discrete))).obj
      (op ![⦋0⦌, ⦋1⦌])) _⦋0⦌) = 2 :=
  card_extensionFunctor_obj_intervalInDirection_zero

end Published2.NUpleExtensionSanity
