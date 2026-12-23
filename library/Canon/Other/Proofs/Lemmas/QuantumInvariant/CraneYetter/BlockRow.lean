import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Word

/-!
# The row of blocks closed by functionals

Closed by one functional on each side, the blocks of a list of 4-simplices have the product of
the values of the single closed blocks.

## Main results

* `Canon.CraneYetter.endScalar_blocks_closeRow`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.CraneYetter

open SlicedTangle
open ChainMail (closeEnds closeRow closeRow_append eqToHom_comp_self comp_eqToHom_eqToHom_comp
  eval_tensor_closeEnds)

universe v u w w' z t

variable {k : Type z} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]
  {κ : Type w} (F : κ → C) {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))
  {V : Type t} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  (ec : W.Simplex 2 → κ) (φ : ∀ x, endsObject F (sideEnds W ec x) ⟶ 𝟙_ C)

/-- The blocks of a list of 4-simplices closed side by side have the product of the values of the
closed blocks. -/
theorem endScalar_blocks_closeRow (a : W.Simplex 4 → k)
    (h : ∀ ξ, endScalar k (X := 𝟙_ C) ((block W ec ξ).eval F G ≫
      closeRow F (sideEnds W ec) φ (blockSides W ξ)) = a ξ) :
    ∀ xs : List (W.Simplex 4), endScalar k (X := 𝟙_ C) ((blocks W ec xs).eval F G ≫
      closeRow F (sideEnds W ec) φ (xs.flatMap (blockSides W))) = (xs.map a).prod
  | [] => by
    refine (congrArg (endScalar k) (Category.id_comp _)).trans ?_
    exact endScalar_id
  | ξ :: xs => by
    have e : closeRow F (sideEnds W ec) φ ((ξ :: xs).flatMap (blockSides W)) =
      eqToHom (congrArg (endsObject F) List.flatMap_append) ≫
        closeEnds F (closeRow F (sideEnds W ec) φ (blockSides W ξ))
          (closeRow F (sideEnds W ec) φ (xs.flatMap (blockSides W))) := by
      rw [closeRow_append, eqToHom_trans_assoc]
      exact (eqToHom_comp_self _ _).symm
    rw [blocks, eval_copy, e]
    simp only [eqToHom_refl, Category.id_comp]
    rw [List.map_cons, List.prod_cons, ← h ξ, ← endScalar_blocks_closeRow a h xs,
      ← endScalar_comp]
    refine congrArg (endScalar k) ?_
    refine (comp_eqToHom_eqToHom_comp _ _ _ _).trans ?_
    exact eval_tensor_closeEnds F G _ _ _ _

end Canon.CraneYetter
