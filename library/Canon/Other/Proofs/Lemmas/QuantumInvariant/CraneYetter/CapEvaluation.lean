import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.RowMultilinear
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.BundleEvaluation

/-!
# The caps of the Crane–Yetter word

The closed bundles of the tetrahedra are one closed row of functionals, one for the pair of
bundles of each tetrahedron: the loop in the colour of the meridian round the first, then the caps.

## Main definitions

* `Canon.CraneYetter.capValue`: the functional on the two bundles of a tetrahedron.

## Main results

* `Canon.CraneYetter.eval_caps`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.CraneYetter

open SlicedTangle
open ChainMail (closeEnds closeRow)

universe v u w w' t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))
  {V : Type t} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  (ec : W.Simplex 2 → κ) (dc : W.Simplex 3 → κ)

/-- The two bundles of a tetrahedron on one line. -/
abbrev pairEnds (τ : W.Simplex 3) : List (TangleEnd κ) :=
  sideEnds W ec (τ, true) ++ sideEnds W ec (τ, false)

/-- The functional of the two bundles of a tetrahedron closed round its meridian. -/
def capValue (τ : W.Simplex 3) : endsObject F (pairEnds W ec τ) ⟶ 𝟙_ C :=
  padRight F (rightPartialTrace (F (dc τ))
      ((β_ (endsObject F (sideEnds W ec (τ, true))) (F (dc τ))).hom ≫
        (β_ (F (dc τ)) (endsObject F (sideEnds W ec (τ, true)))).hom))
      (sideEnds W ec (τ, false)) ≫
    (bundleCaps (Coupon := Coupon) (ec (τ.triangle 0 1 3 (by decide)))
      (ec (τ.triangle 1 2 3 (by decide))) (ec (τ.triangle 0 2 3 (by decide)))
      (ec (τ.triangle 0 1 2 (by decide)))).eval F G

/-- The ends of a row of pairs of bundles are those of the sides of the tetrahedra. -/
theorem flatMap_pairEnds (ts : List (W.Simplex 3)) :
    ts.flatMap (pairEnds W ec) = (ts.flatMap (tetrahedronSides W)).flatMap (sideEnds W ec) :=
  ChainMail.flatMap_pairs _ (fun τ => (τ, true)) (fun τ => (τ, false)) ts

/-- The caps evaluate to the functionals of the tetrahedra, side by side. -/
theorem eval_caps : ∀ ts : List (W.Simplex 3),
    (caps W ec dc ts : SlicedTangle κ Coupon _ _).eval F G =
      eqToHom (congrArg (endsObject F) (flatMap_pairEnds W ec ts).symm) ≫
        closeRow F (pairEnds W ec) (capValue F G W ec dc) ts
  | [] => (eval_id F G []).trans (Category.id_comp _).symm
  | τ :: ts => by
    have hs : (tetrahedronSides W τ).flatMap (sideEnds W ec) = pairEnds W ec τ := by
      simp [tetrahedronSides, pairEnds]
    have h : (tetrahedronCaps W ec dc τ : SlicedTangle κ Coupon _ _).eval F G =
        eqToHom (congrArg (endsObject F) hs) ≫ capValue F G W ec dc τ := by
      rw [tetrahedronCaps, eval_copy, eqToHom_refl, Category.comp_id, capValue]
      refine congrArg (eqToHom _ ≫ ·) ((eval_comp F G _ _).trans ?_)
      rw [eval_whiskerRight, ChainMail.eval_meridian]
      rfl
    rw [caps, eval_copy, eqToHom_refl, Category.comp_id, SlicedTangle.tensor, eval_comp,
      eval_whiskerRight, eval_whiskerLeft, h]
    rw [ChainMail.padLeft_nil, eval_caps ts]
    refine (congrArg (eqToHom _ ≫ ·) ((ChainMail.padRight_closeEnds F _ _).trans
      ((ChainMail.closeEnds_eqToHom_left F hs _ _).trans (congrArg (_ ≫ ·)
        (ChainMail.closeEnds_eqToHom F (flatMap_pairEnds W ec ts).symm _ _))))).trans ?_
    rw [eqToHom_trans_assoc, eqToHom_trans_assoc]
    rfl

end Canon.CraneYetter
