import Canon.PrTensor.Presentation.Proofs.Model.CanonicalPairing
import Canon.PrTensor.Presentation.Proofs.Model.CanonicalUnits

/-!
# Tuplings with copower units

A tupling with trivial spans at the empty colours and copower pairings along the splittings with
an empty part restricts to one colour as the canonical diagram of that colour's collage. The
statement avoids the diagram of strings of levels, which the model of planes does not import.

## Main definitions

* `BraidedDualizability.TensModel.Tupling.HasCopowerUnits`: such tuplings.

## Main results

* `BraidedDualizability.TensModel.Tupling.HasCopowerUnits.pullback_level`.
-/

noncomputable section

open Canon CategoryTheory MonoidalCategory

namespace BraidedDualizability.TensModel

open UnitVect UnitVect.Copower CollageSpan

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}

/-- The trivial point is the unit of every empty colour. -/
theorem UnitVect.heq_trivialPoint_colourOne (A : Collage k P) :
    ∀ {e : Bool} (he : e = false), HEq (trivialPoint k P) (colourOne A he)
  | false, _ => HEq.rfl

namespace Tupling

/-- Trivial spans at the empty colours and copowers for the pairings with an empty part. -/
structure HasCopowerUnits (M : Tupling B) : Prop where
  /-- The spans at the empty colours are trivial. -/
  span_empty : ∀ S (hS : IsColourEmpty S), M.span S = CollageSpan.trivial B hS
  /-- A pairing with empty first part is a copower. -/
  heq_left : ∀ {T U W} (d : IsColourSum T U W) (hT : IsColourEmpty T),
    HEq (M.pairing d) (emptyLeftPairing hT (M.span U)
      (fun i j h ↦ copower ((M.span U).collage.hom i j h)) (hT.sum U))
  /-- A pairing with only the second part empty is a copower. -/
  heq_right : ∀ {T U W} (d : IsColourSum T U W), ¬ IsColourEmpty T → ∀ hU : IsColourEmpty U,
    HEq (M.pairing d) (emptyRightPairing hU (M.span T)
      (fun i j h ↦ rightCopower ((M.span T).collage.hom i j h)) (hU.sum T).symm)

namespace HasCopowerUnits

variable {M : Tupling B} (hM : M.HasCopowerUnits) {E T U W : Fin m → Bool} {i j : P}
include hM

theorem heq_prod_empty (hE : IsColourEmpty E) (d : IsColourSum E E E) :
    HEq (M.product d) (colourProd (trivialCollage k P) (.left false)) :=
  (heq_leftProduct (hM.span_empty E hE) (hM.heq_left d hE)).trans
    (heq_leftProduct_trivial (hM.span_empty E hE))

theorem heq_σ_empty (hE : IsColourEmpty E) (d₁ d₂ : IsColourSum E E E) (h : i ≤ j) :
    HEq (M.σ d₁ d₂ h) (colourσ (trivialCollage k P) (.left false) (.left false) h) :=
  heq_braiding (hM.span_empty E hE)
    ((hM.heq_left d₁ hE).trans (heq_emptyLeftPairing_trivial (hM.span_empty E hE)))
    ((hM.heq_left d₂ hE).trans (heq_emptyLeftPairing_trivial (hM.span_empty E hE)))
    (M.σ d₁ d₂ h) (by intro _ _ f _ _ g; exact M.σ_naturality d₁ d₂ h f g) (M.σ_pure d₁ d₂ h)

theorem heq_υ_empty (hE : IsColourEmpty E) (d : IsColourSum E E E) (h : i ≤ j) :
    HEq (M.υ hE d h) (colourυ (trivialCollage k P) (e := false) rfl (.left false) h) :=
  (heq_unitIso (hM.span_empty E hE) (hM.heq_left d hE) (M.υ hE d h)
    (fun g ↦ M.υ_naturality hE d h g) (M.υ_pure hE d h)).trans
      (heq_unitIso_trivial (hM.span_empty E hE))

theorem isMoritaLevel : M.level.IsMoritaLevel :=
  M.isMoritaLevel_level hM.span_empty

/-- The level diagram of a canonical tupling has canonical unit data. -/
theorem pullback_level (φ : ColourMap 1 m) :
    M.level.pullback φ OrderHom.id =
      LevelData.ofCollage (M.level.collage (φ.toFun fun _ ↦ true)) := by
  have hU : (M.level.pullback φ OrderHom.id).IsUnitCollage :=
    (hM.isMoritaLevel.pullback φ OrderHom.id).isUnitCollage
  have hone : ∀ {R : Fin m → Bool} (hR : IsColourEmpty R) (A : Collage k P) {e : Bool}
      (he : e = false), HEq (M.point hR) (colourOne A he) := fun hR A _ he ↦
    (heq_point (hM.span_empty _ hR)).trans (heq_trivialPoint_colourOne A he)
  by_cases hS : IsColourEmpty (φ.toFun fun _ ↦ true)
  · have hall : ∀ R, IsColourEmpty (φ.toFun R) := fun R ↦ by
      rcases IsColourEmpty.or_eq_const R with hR | rfl
      exacts [φ.map_empty hR, hS]
    have hc : M.level.collage (φ.toFun fun _ ↦ true) = trivialCollage k P :=
      congrArg CollageSpan.collage (hM.span_empty _ hS)
    rw [hc]
    refine LevelData.ext_of_heq_one hU (fun R ↦ ?_) (fun {T U W} s ↦ ?_)
      (fun hR ↦ hone (φ.map_empty hR) _ _) (fun {T U W} h₁ h₂ i j h ↦ ?_)
      (fun {F R} hF h₁ i j h ↦ ?_)
    · exact (congrArg CollageSpan.collage (hM.span_empty _ (hall R))).trans
        (colourCollage_trivial (R 0)).symm
    · change HEq (M.product (φ.map_sum s)) _
      refine HEq.trans ?_ (colourProd_trivial (trivialCollage k P) OrderHom.id (.ofSum (s 0)))
      generalize φ.map_sum s = d
      have hT := hall T
      obtain e : φ.toFun U = φ.toFun T := funext fun x ↦ (hall U x).trans (hT x).symm
      obtain e' : φ.toFun W = φ.toFun T := funext fun x ↦ (hall W x).trans (hT x).symm
      revert d
      rw [e, e']
      exact fun d ↦ hM.heq_prod_empty hT d
    · change HEq (M.σ (φ.map_sum h₁) (φ.map_sum h₂) h) _
      refine HEq.trans ?_
        (colourσ_trivial (trivialCollage k P) OrderHom.id (.ofSum (h₁ 0)) (.ofSum (h₂ 0)) h)
      generalize φ.map_sum h₁ = d₁, φ.map_sum h₂ = d₂
      have hT := hall T
      obtain e : φ.toFun U = φ.toFun T := funext fun x ↦ (hall U x).trans (hT x).symm
      obtain e' : φ.toFun W = φ.toFun T := funext fun x ↦ (hall W x).trans (hT x).symm
      revert d₁ d₂
      rw [e, e']
      exact fun d₁ d₂ ↦ hM.heq_σ_empty hT d₁ d₂ h
    · change HEq (M.υ (φ.map_empty hF) (φ.map_sum h₁) h) _
      refine HEq.trans ?_
        (colourυ_trivial (trivialCollage k P) OrderHom.id (hF 0) (.ofSum (h₁ 0)) h)
      generalize φ.map_sum h₁ = d
      have hT := φ.map_empty hF
      obtain e : φ.toFun R = φ.toFun F := funext fun x ↦ (hall R x).trans (hT x).symm
      revert d
      rw [e]
      exact fun d ↦ hM.heq_υ_empty hT d h
  · have hone' : ∀ R : Fin 1 → Bool, R = (fun _ ↦ false) ∨ R = fun _ ↦ true := fun R ↦
      (IsColourEmpty.or_eq_const R).imp_left fun hR ↦ funext hR
    have he : IsColourEmpty (φ.toFun fun _ ↦ false) := φ.map_empty fun _ ↦ rfl
    have hX := hM.span_empty _ he
    refine LevelData.ext_of_heq_one hU (fun R ↦ ?_) (fun {T U W} s ↦ ?_)
      (fun hR ↦ hone (φ.map_empty hR) _ _) (fun {T U W} h₁ h₂ i j h ↦ ?_)
      (fun {F R} hF h₁ i j h ↦ ?_)
    · rcases hone' R with rfl | rfl
      exacts [congrArg CollageSpan.collage hX, rfl]
    · change HEq (M.product (φ.map_sum s)) _
      rcases hone' T with rfl | rfl <;> rcases hone' U with rfl | rfl
      · obtain rfl : W = fun _ ↦ false := funext fun x ↦ (s x).2
        exact hM.heq_prod_empty he _
      · obtain rfl : W = fun _ ↦ true := funext fun x ↦ (s x).2
        exact heq_leftProduct hX (hM.heq_left _ he)
      · obtain rfl : W = fun _ ↦ true := funext fun x ↦ (s x).2
        exact heq_rightProduct hX (hM.heq_right _ hS he)
      · exact absurd (s 0).1 (by simp)
    · change HEq (M.σ (φ.map_sum h₁) (φ.map_sum h₂) h) _
      rcases hone' T with rfl | rfl <;> rcases hone' U with rfl | rfl
      · obtain rfl : W = fun _ ↦ false := funext fun x ↦ (h₁ x).2
        exact hM.heq_σ_empty he _ _ h
      · obtain rfl : W = fun _ ↦ true := funext fun x ↦ (h₁ x).2
        exact heq_compareIso hX (hM.heq_left _ he) (hM.heq_right _ hS he)
          (M.σ (φ.map_sum h₁) (φ.map_sum h₂) h)
          (by intro _ _ f _ _ g; exact M.σ_naturality _ _ h f g) (M.σ_pure _ _ h)
      · obtain rfl : W = fun _ ↦ true := funext fun x ↦ (h₁ x).2
        exact heq_compareIso_symm hX (hM.heq_right _ hS he) (hM.heq_left _ he)
          (M.σ (φ.map_sum h₁) (φ.map_sum h₂) h)
          (by intro _ _ f _ _ g; exact M.σ_naturality _ _ h f g) (M.σ_pure _ _ h)
      · exact absurd (h₁ 0).1 (by simp)
    · change HEq (M.υ (φ.map_empty hF) (φ.map_sum h₁) h) _
      obtain rfl : F = fun _ ↦ false := funext hF
      rcases hone' R with rfl | rfl
      · exact hM.heq_υ_empty he _ h
      · exact heq_unitIso hX (hM.heq_left _ he) (M.υ he (φ.map_sum h₁) h)
          (fun g ↦ M.υ_naturality he _ h g) (M.υ_pure he _ h)

end HasCopowerUnits

end Tupling

end BraidedDualizability.TensModel

end
