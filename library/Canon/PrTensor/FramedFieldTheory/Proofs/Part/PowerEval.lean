/-
Evaluations of powers at vertices.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Family
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Power

/-!
# Evaluations of powers at vertices

A point of `K` evaluates the power by `K` of a bisimplicial space. The evaluation is a left
inverse of the constant families, natural in the space and in `K`, and so is its map of marked
spaces.

## Main definitions and results

* `BraidedDualizability.FFT.powerEval`, `powerConst_comp_powerEval`, `powerRestrict_comp_powerEval`
* `BraidedDualizability.FFT.evalMarkMap`, `constMarkMap`, `markMapComp_const_eval`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {K K' : SSet.{u}} {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The evaluation of a family at a point of `K`. -/
def evalAt (v : K _⦋0⦌) : ihom K ⟶ 𝟭 SSet.{u} where
  app Z := lift (SSet.const v) (𝟙 _) ≫ (ihom.ev K).app Z
  naturality Z Z' f := by
    have h : (ihom K).map f ≫ lift (SSet.const v) (𝟙 _) =
        lift (SSet.const v) (𝟙 _) ≫ K ◁ (ihom K).map f := by
      rw [comp_lift, SSet.comp_const]
      simp
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ihom.ev_naturality K f)).trans
        (Category.assoc _ _ _).symm))

/-- Constant families have constant values. -/
theorem constFamily_evalAt (v : K _⦋0⦌) (Z : SSet.{u}) :
    constFamily K Z ≫ (evalAt v).app Z = 𝟙 Z := by
  have h : constFamily K Z ≫ lift (SSet.const v) (𝟙 _) =
      lift (SSet.const v) (𝟙 Z) ≫ K ◁ constFamily K Z := by
    rw [comp_lift, SSet.comp_const]
    simp
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  rw [Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  exact lift_snd _ _

/-- The value of a restricted family is the value at the image. -/
theorem pre_evalAt (κ : K' ⟶ K) (v : K' _⦋0⦌) (Z : SSet.{u}) :
    (MonoidalClosed.pre κ).app Z ≫ (evalAt v).app Z =
      (evalAt (κ.app (op ⦋0⦌) v)).app Z := by
  have h : (MonoidalClosed.pre κ).app Z ≫ lift (SSet.const v) (𝟙 _) =
      lift (SSet.const v) (𝟙 _) ≫ K' ◁ (MonoidalClosed.pre κ).app Z := by
    rw [comp_lift, SSet.comp_const]
    simp
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  rw [Category.assoc, MonoidalClosed.id_tensor_pre_app_comp_ev, lift_whiskerRight_assoc,
    SSet.const_comp]
  rfl

variable (Y) in
/-- The evaluation of a power at a point of `K`. -/
def powerEval (v : K _⦋0⦌) : powerSpace K Y ⟶ Y where
  app a :=
    { app b := (evalAt v).app ((Y.obj a).obj b)
      naturality _ _ θ := (evalAt v).naturality ((Y.obj a).map θ) }
  naturality _ _ θ := NatTrans.ext (funext fun b => (evalAt v).naturality ((Y.map θ).app b))

/-- The evaluation is a left inverse of the constant families. -/
theorem powerConst_comp_powerEval (v : K _⦋0⦌) : powerConst K Y ≫ powerEval Y v = 𝟙 Y :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => constFamily_evalAt v _))

/-- Restricting and evaluating is evaluating at the image. -/
theorem powerRestrict_comp_powerEval (κ : K' ⟶ K) (v : K' _⦋0⦌) :
    powerRestrict κ Y ≫ powerEval Y v = powerEval Y (κ.app (op ⦋0⦌) v) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => pre_evalAt κ v _))

/-- Evaluations are natural in the space. -/
theorem powerMap_comp_powerEval (φ : Y ⟶ Y') (v : K _⦋0⦌) :
    powerMap K φ ≫ powerEval Y' v = powerEval Y v ≫ φ :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => (evalAt v).naturality _))

/-- The map of powers of a map of spaces and one of parameters, evaluated. -/
theorem spaceMap_comp_powerEval (φ : Y ⟶ Y') (κ : K' ⟶ K) (v : K' _⦋0⦌) :
    SimplexFamily.spaceMap φ κ ≫ powerEval Y' v = powerEval Y (κ.app (op ⦋0⦌) v) ≫ φ := by
  show (powerRestrict κ Y ≫ powerMap K' φ) ≫ powerEval Y' v = _
  rw [Category.assoc, powerMap_comp_powerEval, ← Category.assoc, powerRestrict_comp_powerEval]

section Marks

variable {d : ℕ} (hY : ∀ a, IsSegalSpace (Y.obj a))
  (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- The map of marked spaces of the evaluation at a vertex. -/
def evalMarkMap (v : (Δ[d] : SSet.{u}) _⦋0⦌) :
    MarkMap (isMarked_pinned_powerSpace hY hc d) (isMarked_pinned hY hc) :=
  pinnedMarkMap (powerEval Y v) (isSegalSpace_powerSpace_row hY d)
    (isSegalSpace_powerSpace_column hY hc d) hY hc

/-- The map of marked spaces of the constant families. -/
def constMarkMap (d : ℕ) :
    MarkMap (isMarked_pinned hY hc) (isMarked_pinned_powerSpace hY hc d) :=
  pinnedMarkMap (powerConst Δ[d] Y) hY hc (isSegalSpace_powerSpace_row hY d)
    (isSegalSpace_powerSpace_column hY hc d)

/-- The evaluation of constant families is the identity of marked spaces. -/
theorem markMapComp_const_eval (v : (Δ[d] : SSet.{u}) _⦋0⦌) :
    markMapComp (constMarkMap hY hc d) (evalMarkMap hY hc v) = markMapId _ := by
  refine FamilyObj.markMap_ext ?_ (funext fun x => ?_)
  · exact (Bridge.pinnedMap_comp _ _).trans ((congrArg pinnedMap
      (powerConst_comp_powerEval v)).trans (Bridge.pinnedMap_id _))
  · change mapPoint (powerConst Δ[d] Y ≫ powerEval Y v) x = x
    rw [powerConst_comp_powerEval]
    rfl

end Marks

end BraidedDualizability.FFT
