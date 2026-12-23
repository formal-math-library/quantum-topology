/-
Tests for the morphisms of the highest dimension.
-/
import Canon.HigherCat.NUple.Sanity
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.OneFold
import Canon.Published2.NUple.TopArrows
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the morphisms of the highest dimension

* An identity has the given morphism as its source and as its target.
* For a simplicial space these are the faces and the degeneracy between its first two spaces.
* The number of morphisms of an interval.
-/

namespace Published2.NUpleTopArrowsSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace NUple

/-- The source of an identity. -/
theorem identity_comp_source (n : ℕ) : identity.{u} n ≫ source n = 𝟙 _ := by
  have h : (eqToHom (snoc_zero n).symm ≫ (snoc n).map (SimplexCategory.δ (1 : Fin 2))) ≫
      (snoc n).map (SimplexCategory.σ 0) ≫ eqToHom (snoc_zero n) = 𝟙 _ := by
    rw [Category.assoc, ← Functor.map_comp_assoc,
      show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ 0 = 𝟙 _ from Subsingleton.elim _ _]
    simp
  exact ((Functor.map_comp _ _ _).symm.trans
    (congrArg (fun f => (Functor.whiskeringLeft _ _ SSet.{u}).map (NatTrans.op f)) h)).trans
      (CategoryTheory.Functor.map_id _ _)

/-- The target of an identity. -/
theorem identity_comp_target (n : ℕ) : identity.{u} n ≫ target n = 𝟙 _ := by
  have h : (eqToHom (snoc_zero n).symm ≫ (snoc n).map (SimplexCategory.δ (0 : Fin 2))) ≫
      (snoc n).map (SimplexCategory.σ 0) ≫ eqToHom (snoc_zero n) = 𝟙 _ := by
    rw [Category.assoc, ← Functor.map_comp_assoc,
      show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ 0 = 𝟙 _ from Subsingleton.elim _ _]
    simp
  exact ((Functor.map_comp _ _ _).symm.trans
    (congrArg (fun f => (Functor.whiskeringLeft _ _ SSet.{u}).map (NatTrans.op f)) h)).trans
      (CategoryTheory.Functor.map_id _ _)

variable (Y : SimplicialObject SSet.{u}) (K : (Fin 0 → SimplexCategory)ᵒᵖ)

/-- For a simplicial space the source is the face opposite to the vertex `1`. -/
theorem source_ofSimplicial : ((source 0).app (ofSimplicial.obj Y)).app K = Y.δ 1 :=
  congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => Y.map f.op)
    ((congrArg (· ≫ SimplexCategory.δ 1) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (Category.id_comp _))

/-- For a simplicial space the target is the face opposite to the vertex `0`. -/
theorem target_ofSimplicial : ((target 0).app (ofSimplicial.obj Y)).app K = Y.δ 0 :=
  congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => Y.map f.op)
    ((congrArg (· ≫ SimplexCategory.δ 0) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (Category.id_comp _))

/-- For a simplicial space the identities are the degeneracy. -/
theorem identity_ofSimplicial : ((identity 0).app (ofSimplicial.obj Y)).app K = Y.σ 0 :=
  congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => Y.map f.op) (Subsingleton.elim _ _)

/-- An interval in the second of two directions has three morphisms in this direction, two
identities and one more. -/
theorem card_topArrows_interval :
    Nat.card ((((topArrows.{0} 1).obj (((Functor.whiskeringLeft _ _ _).obj
      (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op).obj (Δ[1] ⋙ discrete))).obj
        (op fun _ => ⦋0⦌)) _⦋0⦌) = 3 :=
  card_interval_edges

/-- An interval in the first of two directions has only identities in the second direction. -/
theorem card_topArrows_interval_first :
    Nat.card ((((topArrows.{0} 1).obj (((Functor.whiskeringLeft _ _ _).obj
      (Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op).obj (Δ[1] ⋙ discrete))).obj
        (op fun _ => ⦋0⦌)) _⦋0⦌) = 2 := by
  change Nat.card ((Δ[1] : SSet.{0}) _⦋0⦌) = 2
  rw [Nat.card_congr SSet.stdSimplex.obj₀Equiv, Nat.card_fin]

end Published2.NUpleTopArrowsSanity
