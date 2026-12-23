import Canon.CategoryTheory.Bicategory.Free.Quiver
import Canon.CategoryTheory.Bicategory.Free.Quiver.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.SingleObj

open CategoryTheory Bicategory MonoidalCategory

namespace QT.Witnesses.CategoryTheory.Bicategory.Free.Quiver

/-- The objects of the walking adjunction. -/
inductive AdjObj : Type
  | a
  | b

/-- The 1-generators of the walking adjunction: `f : a ⟶ b` and `g : b ⟶ a`. -/
inductive AdjEdge : AdjObj → AdjObj → Type 1
  | f : AdjEdge .a .b
  | g : AdjEdge .b .a

instance adjQuiver : Quiver.{1} AdjObj := ⟨AdjEdge⟩

/-- The path `f g : a ⟶ a`. -/
def pathFG : Quiver.Path AdjObj.a AdjObj.a :=
  (Quiver.Path.nil.cons (AdjEdge.f : AdjObj.a ⟶ AdjObj.b)).cons (AdjEdge.g : AdjObj.b ⟶ AdjObj.a)

/-- The path `g f : b ⟶ b`. -/
def pathGF : Quiver.Path AdjObj.b AdjObj.b :=
  (Quiver.Path.nil.cons (AdjEdge.g : AdjObj.b ⟶ AdjObj.a)).cons (AdjEdge.f : AdjObj.a ⟶ AdjObj.b)

/-- The 2-generators of the walking adjunction: the unit `𝟙_a ⇒ f g` and the counit
`g f ⇒ 𝟙_b`. -/
inductive AdjCell : ∀ {x y : AdjObj}, Quiver.Path x y → Quiver.Path x y → Type
  | unit : AdjCell Quiver.Path.nil pathFG
  | counit : AdjCell pathGF Quiver.Path.nil

/-- The computad presenting the walking adjunction `f ⊣ g`: objects `a, b`, edges `f, g`,
2-generators `η : 𝟙 ⇒ f g` and `ε : g f ⇒ 𝟙`. -/
def walkingAdjunction : Computad.{0, 0, 0} where
  Obj := AdjObj
  quiver := adjQuiver
  Cell := AdjCell

/-- The line diagram of the word `f g` in the walking-adjunction computad: two lines at heights
`1/3` and `2/3`. -/
noncomputable def lineDiagramFG :
    Computad.LineDiagram (K := walkingAdjunction) AdjObj.a AdjObj.a where
  word := pathFG
  height := fun i => ((i : ℕ) + 1 : ℝ) / 3
  strictMono := fun i j hij => by
    have h : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (by linarith) (by norm_num)
  mem_Ioo := fun i => by
    have h : (i : ℕ) < 2 := lt_of_lt_of_eq i.2 rfl
    have h' : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 h
    exact ⟨by positivity, (div_lt_one (by norm_num)).2 (by linarith)⟩

/-- The free pre-2-category `F^p K` on the walking-adjunction computad (CMS §3.1.1): no
interchange law. -/
@[instance_reducible]
def freePreTwoWalkingAdjunction : PreTwoCategory walkingAdjunction.FreePreTwoCategory :=
  inferInstance

/-- Right duals (`X† ⊣ X`) of the one-object bicategory of a monoidal category with left duals:
`X† = ᘁX`, `coev_X` and `ev_X` the coevaluation and evaluation of the exact pairing. -/
def rightDualsOfHasLeftDual {C : Type*} [Category C] [MonoidalCategory C]
    (h : ∀ X : C, HasLeftDual X) : RightDuals (MonoidalSingleObj C) where
  dual {_ _} X := (ᘁX : C)
  adj {_ _} X :=
    { unit := η_ (ᘁX : C) X
      counit := ε_ (ᘁX : C) X
      left_triangle := by
        refine Eq.trans ?_ (ExactPairing.evaluation_coevaluation (ᘁX : C) X)
        simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso]
        simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom,
          Bicategory.id_whiskerRight, Category.comp_id]
        rfl
      right_triangle := by
        refine Eq.trans ?_ (ExactPairing.coevaluation_evaluation (ᘁX : C) X)
        simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso]
        simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom,
          Bicategory.id_whiskerRight, Category.id_comp]
        rfl }

/-- Finite-dimensional `ℚ`-vector spaces as a one-object bicategory, with right duals
`V† = V*` (the linear dual, via the symmetry). -/
noncomputable def fdVectRightDuals : RightDuals (MonoidalSingleObj (FGModuleCat.{0} ℚ)) :=
  rightDualsOfHasLeftDual fun X => BraidedCategory.hasLeftDualOfHasRightDual (X := X)

/-- The symmetric group `S₃` (non-abelian) as a one-object locally discrete 2-category is
strictly pivotal with `σ† = σ⁻¹`. -/
theorem strictPivotal_perm_three :
    Nonempty (StrictPivotal (LocallyDiscrete (SingleObj (Equiv.Perm (Fin 3))))) :=
  strictPivotal_locallyDiscrete_groupoid _

end QT.Witnesses.CategoryTheory.Bicategory.Free.Quiver
