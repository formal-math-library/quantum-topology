/-
Tests for the unitors of the tricategory of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.ConformalNets.FusionClasses
import Canon.Lemmas.StatementNotions.Dicategory.Brackets
import Canon.StatementNotions.Dicategory.Composition.Sanity
import Canon.StatementNotions.Dicategory.Tricategory.Unitors
import Canon.StatementNotions.PseudonaturalEquivalence.Sanity

/-!
# Tests for the unitors of the tricategory of a dicategory object

The unitors consist of the identity cells of the dicategory object and are natural by its passes.
They agree on identities, and their inverses depend on no choice up to a unique isomorphism. For
conformal nets they are the identity sectors of defects. Among bracketed expressions they remove an
identity on the left or on the right. Over a braided monoidal category they are the unit, and their
naturality is the canonical isomorphism.
-/

noncomputable section

namespace StatementNotions.TricategoryUnitorsSanity

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory HomBicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-! ### The structure of the dicategory object -/

section General

universe u v

variable {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K) {a b : ZeroCell C}
  {D D' : HomBicategory C a b}

/-- **The left unitor of a 1-morphism is its left identity cell.** -/
theorem left_val (D : HomBicategory C a b) :
    ((HomBicategory.leftUnitor C a b).hom.app D).1 = C.leftIdCell D.1 := rfl

/-- **The right unitor of a 1-morphism is its right identity cell.** -/
theorem right_val (D : HomBicategory C a b) :
    ((HomBicategory.rightUnitor C a b).hom.app D).1 = C.rightIdCell D.1 := rfl

/-- **The left unitor is natural by the left passes of the dicategory object.** -/
theorem left_naturality_eq_iff (h : D ⟶ D')
    (n : beside (𝟙 (idOne C a)) h ≫ leftOne D' ≅ leftOne D ≫ h) :
    (HomBicategory.leftUnitor C a b).hom.naturality h = n ↔
      IsEqUpTo ((idBeside (idOne C a) h).inv ▷ leftOne D' ≫ n.hom).1 (C.passL h.1).hom := by
  refine ⟨?_, fun e => Iso.ext ?_⟩
  · rintro rfl
    refine .trans (isEqUpTo_of_eq (congrArg Subtype.val ?_)) (isEqUpTo_passLeft h rfl)
    exact inv_hom_whiskerRight_assoc _ _ _
  · have := TwoCell.hom_ext (e.trans (isEqUpTo_passLeft h rfl).symm)
    exact (congrArg ((idBeside _ h).hom ▷ leftOne D' ≫ ·) this.symm).trans
      (hom_inv_whiskerRight_assoc _ _ _)

/-- **The right unitor is natural by the right passes of the dicategory object.** -/
theorem right_naturality_eq_iff (h : D ⟶ D')
    (n : beside h (𝟙 (idOne C b)) ≫ rightOne D' ≅ rightOne D ≫ h) :
    (HomBicategory.rightUnitor C a b).hom.naturality h = n ↔
      IsEqUpTo ((besideId h (idOne C b)).inv ▷ rightOne D' ≫ n.hom).1 (C.passR h.1).hom := by
  refine ⟨?_, fun e => Iso.ext ?_⟩
  · rintro rfl
    refine .trans (isEqUpTo_of_eq (congrArg Subtype.val ?_)) (isEqUpTo_passRight h rfl)
    exact inv_hom_whiskerRight_assoc _ _ _
  · have := TwoCell.hom_ext (e.trans (isEqUpTo_passRight h rfl).symm)
    exact (congrArg ((besideId h _).hom ▷ rightOne D' ≫ ·) this.symm).trans
      (hom_inv_whiskerRight_assoc _ _ _)

/-- **The two unitors agree on identities.** -/
theorem nonempty_app_idOne_iso : Nonempty ((HomBicategory.leftUnitor C a a).hom.app (idOne C a) ≅
    (HomBicategory.rightUnitor C a a).hom.app (idOne C a)) :=
  nonempty_iso_iff.2 ⟨C.swap a, C.swap_source a, C.swap_target a⟩

/-- **The inverse of the left unitor is isomorphic to every other one**, by one isomorphism that is
compatible with the counits. -/
theorem existsUnique_left_inv_iso {θ : Pseudofunctor.id (HomBicategory C a b) ⟶
      AlgebraicTricategory.idComp (composition C) (identity C) a b}
    (c : θ ≫ (HomBicategory.leftUnitor C a b).hom ≅ 𝟙 _) :
    ∃! i : θ ≅ (HomBicategory.leftUnitor C a b).inv,
      i.hom ▷ (HomBicategory.leftUnitor C a b).hom ≫ (HomBicategory.leftUnitor C a b).counit.hom =
        c.hom :=
  PseudonaturalEquivalenceSanity.existsUnique_iso _ c

/-- **The inverse of the right unitor is isomorphic to every other one**, by one isomorphism that is
compatible with the counits. -/
theorem existsUnique_right_inv_iso {θ : Pseudofunctor.id (HomBicategory C a b) ⟶
      AlgebraicTricategory.compId (composition C) (identity C) a b}
    (c : θ ≫ (HomBicategory.rightUnitor C a b).hom ≅ 𝟙 _) :
    ∃! i : θ ≅ (HomBicategory.rightUnitor C a b).inv,
      i.hom ▷ (HomBicategory.rightUnitor C a b).hom ≫
        (HomBicategory.rightUnitor C a b).counit.hom = c.hom :=
  PseudonaturalEquivalenceSanity.existsUnique_iso _ c

end General

/-! ### Conformal nets -/

section Nets

open StatementNotions.ConformalNets FieldTheoryResults.ConformalNets

variable {C : Dicategory ConcreteTwoCategory.smc.{1, 0}}
  {O : FieldTheoryResults.ConformalNets.Operations} (h : IsNetsDicategory O C.toTransformations)
  {A B : FiniteNet} (D : Defect A B) {a b : ZeroCell C} {d : HomBicategory C a b}

/-- **The left unitor of a defect is its left identity sector.** -/
theorem left_defect (hd : d.1 = defectOf h D) :
    ((HomBicategory.leftUnitor C a b).hom.app d).1 = sectorOf h (O.leftUnit D) :=
  (congrArg C.leftIdCell hd).trans (leftIdCell_defectCell h.operations D)

/-- **The right unitor of a defect is its right identity sector.** -/
theorem right_defect (hd : d.1 = defectOf h D) :
    ((HomBicategory.rightUnitor C a b).hom.app d).1 = sectorOf h (O.rightUnit D) :=
  (congrArg C.rightIdCell hd).trans (rightIdCell_defectCell h.operations D)

end Nets

/-! ### Bracketed expressions -/

section Brackets

open Brackets

variable (a b : ZeroCell Brackets.dicategory) (x : Expression)

/-- **The left unitor removes an identity on the left of an expression.** -/
theorem ends_left :
    ends ((HomBicategory.leftUnitor Brackets.dicategory a b).hom.app (ofExpression a b x)) =
      (.comp .identity x, x) := ends_eq _

/-- **The right unitor removes an identity on the right of an expression.** -/
theorem ends_right :
    ends ((HomBicategory.rightUnitor Brackets.dicategory a b).hom.app (ofExpression a b x)) =
      (.comp x .identity, x) := ends_eq _

end Brackets

/-! ### Braided monoidal categories -/

section Braided

open MonoidalCategory FieldTheoryResults.Dicategory.Sanity CompositionSanity

variable (M : Type) [Category.{0} M] [MonoidalCategory M] [BraidedCategory M]

/-- The left unitor of a braided monoidal category. -/
abbrev left := HomBicategory.leftUnitor (braidedDicategory M) (point M) (point M)

/-- The right unitor of a braided monoidal category. -/
abbrev right := HomBicategory.rightUnitor (braidedDicategory M) (point M) (point M)

/-- **The left unitor is the unit.** -/
theorem left_app : (left M).hom.app (loop M) = ofObj (𝟙_ M) := rfl

/-- **The right unitor is the unit.** -/
theorem right_app : (right M).hom.app (loop M) = ofObj (𝟙_ M) := rfl

variable {M}

/-- **The left unitor is natural by the canonical isomorphism.** -/
theorem left_naturality (h : M) :
    ((left M).hom.naturality (ofObj h)).hom = ofHom (ρ_ (𝟙_ M ⊗ h)).hom := by
  refine Subtype.ext ?_
  change ((((𝟙 (𝟙_ M) ≫ 𝟙 _ ≫ 𝟙 _) ⊗ₘ 𝟙 h) ≫ (𝟙 _ ≫ (λ_ h).hom ≫ 𝟙 _)) ⊗ₘ 𝟙 (𝟙_ M)) ≫
    (𝟙 _ ≫ ((ρ_ h).hom ≫ (λ_ h).inv) ≫ 𝟙 _) = (ρ_ (𝟙_ M ⊗ h)).hom
  simp

/-- **The right unitor is natural by the canonical isomorphism.** -/
theorem right_naturality (h : M) :
    ((right M).hom.naturality (ofObj h)).hom =
      ofHom ((ρ_ (h ⊗ 𝟙_ M)).hom ≫ (ρ_ h).hom ≫ (λ_ h).inv) := by
  refine Subtype.ext ?_
  change (((𝟙 h ⊗ₘ (𝟙 (𝟙_ M) ≫ 𝟙 _ ≫ 𝟙 _)) ≫ (𝟙 _ ≫ (ρ_ h).hom ≫ 𝟙 _)) ⊗ₘ 𝟙 (𝟙_ M)) ≫
    (𝟙 _ ≫ ((ρ_ h).hom ≫ (λ_ h).inv) ≫ 𝟙 _) = (ρ_ (h ⊗ 𝟙_ M)).hom ≫ (ρ_ h).hom ≫ (λ_ h).inv
  simp

end Braided

end StatementNotions.TricategoryUnitorsSanity

end
