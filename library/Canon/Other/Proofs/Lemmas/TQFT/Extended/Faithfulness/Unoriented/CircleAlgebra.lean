import Canon.Other.Proofs.Lemmas.Category.Frobenius.Cocommutative
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.DualEvaluation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Crosscap

/-!
# The algebra of the circle of the unoriented presentation

In the bicategory presented by the unoriented generators and relations the two elbows are adjoint
on both sides, so the circle is a commutative Frobenius object of the endomorphisms of the unit.
The symmetry cells give an involution of the circle.

## Main definitions

* `Bord2.Unoriented.circle`, `Bord2.Unoriented.circleMonObj`, `Bord2.Unoriented.circleComonObj`.
* `Bord2.Unoriented.circleTwist`: the involution made of symmetry cells.

## Main results

* `Bord2.Unoriented.isFrobeniusObj_circle`, `Bord2.Unoriented.isCommMonObj_circle`.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory

/-- The circle made of the two elbows. -/
abbrev circle : (unit : presentation.Free) ⟶ unit := coevHom ≫ evHom

/-- The coevaluation is left adjoint to the evaluation. -/
def presentedCoevAdjunction : coevHom ⊣ evHom where
  unit := genCell .cup
  counit := (genCell .saddle : evHom ≫ coevHom ⟶ 𝟙 pair)
  left_triangle := by
    have h : presentedCells.cupSaddle = 𝟙 coevHom := presented_eq (.morse .cupSaddle)
    calc _ = (λ_ coevHom).hom ≫ presentedCells.cupSaddle ≫ (ρ_ coevHom).inv := by
          dsimp [leftZigzag]; bicategory
      _ = _ := by rw [h, Category.id_comp]
  right_triangle := by
    have h : presentedCells.cupSaddleEv = 𝟙 evHom := presented_eq (.morse .cupSaddleEv)
    calc _ = (ρ_ evHom).hom ≫ presentedCells.cupSaddleEv ≫ (λ_ evHom).inv := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [h, Category.id_comp]

/-- The evaluation is left adjoint to the coevaluation. -/
def presentedEvAdjunction : evHom ⊣ coevHom where
  unit := (genCell .saddle' : 𝟙 pair ⟶ evHom ≫ coevHom)
  counit := genCell .cap
  left_triangle := by
    have h : presentedCells.saddleCapEv = 𝟙 evHom := presented_eq (.morse .saddleCapEv)
    calc _ = (λ_ evHom).hom ≫ presentedCells.saddleCapEv ≫ (ρ_ evHom).inv := by
          dsimp [leftZigzag]; bicategory
      _ = _ := by rw [h, Category.id_comp]
  right_triangle := by
    have h : presentedCells.saddleCap = 𝟙 coevHom := presented_eq (.morse .saddleCap)
    calc _ = (ρ_ coevHom).hom ≫ presentedCells.saddleCap ≫ (λ_ coevHom).inv := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [h, Category.id_comp]

/-- The reflected zigzag of the point is the point, up to pastings. -/
theorem classOf_zigzagSnd :
    classOf twists (zigzagSnd evHom coevHom) = classOf twists (𝟙 point) := by
  have h := isZigzag_classes.snd
  rw [turn_classes.2] at h
  exact h

/-- The point is its own dual. -/
noncomputable def pointDualData : DualData point where
  dual := point
  ev := evHom
  coev := coevHom
  zigzag := ⟨⟨genCell .cuspDeath, genCell .cuspBirth, presented_eq .cuspInversion,
    presented_eq .cuspInversion'⟩⟩
  zigzag' := ⟨Classical.choose (exists_isPastingIso_of_cls classOf_zigzagSnd)⟩

/-- Pairs of pants and births of circles make the circle a monoid. -/
noncomputable abbrev circleMonObj : MonObj circle :=
  presentedCoevAdjunction.monObj

/-- Pairs of pants and deaths of circles make the circle a comonoid. -/
noncomputable abbrev circleComonObj : ComonObj circle :=
  presentedEvAdjunction.comonObj_o

/-- The circle is a Frobenius object. -/
theorem isFrobeniusObj_circle :
    @IsFrobeniusObj _ _ _ circle circleMonObj circleComonObj :=
  presentedCoevAdjunction.isFrobeniusObj presentedEvAdjunction

/-- The multiplication of the circle is commutative. -/
theorem isCommMonObj_circle :
    @IsCommMonObj ((unit : presentation.Free) ⟶ unit) _ _ _ circle circleMonObj :=
  pointDualData.isCommMonObj presentedCoevAdjunction

/-- The comultiplication of the circle is cocommutative. -/
theorem isCommComonObj_circle :
    @IsCommComonObj ((unit : presentation.Free) ⟶ unit) _ _ _ circle circleComonObj := by
  let := circleMonObj
  let := circleComonObj
  have := isFrobeniusObj_circle
  have := isCommMonObj_circle
  exact IsFrobeniusObj.isCommComonObj circle

/-- Two pairs of twists of the legs of a loop cancel when each squares to the same 2-cell. -/
theorem twist_twist {B : Type*} [Bicategory B] {x y : B} {c : x ⟶ y} {e : y ⟶ x} {b : y ⟶ y}
    {S : 𝟙 y ⟶ b ≫ b} (T : e ⟶ b ≫ e) {U : c ≫ b ⟶ c} {U' : c ⟶ c ≫ b} (hU : U' ≫ U = 𝟙 c)
    (hT : T ≫ b ◁ T = (λ_ e).inv ≫ S ▷ e ≫ (α_ b b e).hom)
    (hS : U' ≫ U' ▷ b = (ρ_ c).inv ≫ c ◁ S ≫ (α_ c b b).inv) :
    (c ◁ T ≫ (α_ c b e).inv ≫ U ▷ e) ≫ c ◁ T ≫ (α_ c b e).inv ≫ U ▷ e = 𝟙 (c ≫ e) := by
  have h : ((ρ_ c).inv ≫ c ◁ S ≫ (α_ c b b).inv) ≫ U ▷ b ≫ U = 𝟙 c := by
    rw [← hS, Category.assoc, ← comp_whiskerRight_assoc, hU]
    simp [hU]
  calc _ = 𝟙 _ ⊗≫ c ◁ T ⊗≫ (U ▷ e ≫ c ◁ T) ⊗≫ U ▷ e := by bicategory
    _ = 𝟙 _ ⊗≫ c ◁ (T ≫ b ◁ T) ⊗≫ (U ▷ b ≫ U) ▷ e := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (((ρ_ c).inv ≫ c ◁ S ≫ (α_ c b b).inv) ≫ U ▷ b ≫ U) ▷ e := by
        rw [hT]; bicategory
    _ = 𝟙 _ := by rw [h]; bicategory

/-- The two symmetry cells on the circle. -/
def circleTwist : circle ⟶ circle :=
  coevHom ◁ (genCell .evTwist : evHom ⟶ braiding point point ≫ evHom) ≫ (α_ _ _ _).inv ≫
    (genCell .coevUntwist : coevHom ≫ braiding point point ⟶ coevHom) ▷ evHom

/-- The involution squares to the identity. -/
theorem circleTwist_circleTwist : circleTwist ≫ circleTwist = 𝟙 circle :=
  twist_twist (genCell .evTwist : evHom ⟶ braiding point point ≫ evHom)
    (S := (syllepsis point point).hom)
    (U' := (genCell .coevTwist : coevHom ⟶ coevHom ≫ braiding point point))
    (presented_eq .coevTwistUntwist) (presented_eq .evTwistTwice)
    (presented_eq .coevTwistTwice)

end Canon.Bord2.Unoriented
