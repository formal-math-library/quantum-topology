/-
Horizontal composition with 1-morphisms in a dicategory object.
-/
import Canon.StatementNotions.Dicategory.HomBicategory

/-!
# Whiskers in a dicategory object

Composition of 1-morphisms of a dicategory object, and of 2- and 3-morphisms with a 1-morphism on
one side, between cells with given ends, with their structure isomorphisms.

## Main definitions

* `StatementNotions.HomBicategory.hcomp`: the composite of two 1-morphisms.
* `StatementNotions.HomBicategory.whiskerR`, `StatementNotions.HomBicategory.whiskerL`: a 2-morphism
  with a 1-morphism on its right or left.
* `StatementNotions.HomBicategory.switch`: the interchange of two 2-morphisms side by side.
* `StatementNotions.HomBicategory.beside`: two 2-morphisms side by side, the left one above.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

attribute [local instance] TwoCell.category

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : ZeroCell C}

/-- The composite of two 1-morphisms. -/
def hcomp (D : HomBicategory C a b) (F : HomBicategory C b c) : HomBicategory C a c :=
  ⟨C.compH D.1 F.1 (D.2.2.trans F.2.1.symm), (C.src₀_compH ..).trans D.2.1,
    (C.tgt₀_compH ..).trans F.2.2⟩

variable {D D' D'' : HomBicategory C a b} {F F' F'' : HomBicategory C b c}

/-- A 2-morphism ends where a 1-morphism on its right starts. -/
theorem composableR (h : D ⟶ D') (F : HomBicategory C b c) : C.tgt₀ (C.src₁ h.1) = C.src₀ F.1 :=
  (congrArg C.tgt₀ h.2.1).trans (D.2.2.trans F.2.1.symm)

/-- A 2-morphism starts where a 1-morphism on its left ends. -/
theorem composableL (D : HomBicategory C a b) (k : F ⟶ F') : C.tgt₀ D.1 = C.src₀ (C.src₁ k.1) :=
  D.2.2.trans (F.2.1.symm.trans (congrArg C.src₀ k.2.1.symm))

/-- A 2-morphism with a 1-morphism on its right. -/
def whiskerR (h : D ⟶ D') (F : HomBicategory C b c) : hcomp D F ⟶ hcomp D' F :=
  ⟨C.whR h.1 F.1 (composableR h F), (C.src₁_whR ..).trans (by simp [hcomp, h.2.1]),
    (C.tgt₁_whR ..).trans (by simp [hcomp, h.2.2])⟩

/-- A 2-morphism with a 1-morphism on its left. -/
def whiskerL (D : HomBicategory C a b) (k : F ⟶ F') : hcomp D F ⟶ hcomp D F' :=
  ⟨C.whL D.1 k.1 (composableL D k), (C.src₁_whL ..).trans (by simp [hcomp, k.2.1]),
    (C.tgt₁_whL ..).trans (by simp [hcomp, k.2.2])⟩

/-- A 3-morphism with a 1-morphism on its right. -/
def whiskerRMap {h k : D ⟶ D'} (f : h ⟶ k) (F : HomBicategory C b c) :
    whiskerR h F ⟶ whiskerR k F :=
  ⟨C.whiskerR.toFunctor.map
      { fst := f.1
        snd := 𝟙 F.1
        w := comp_eqToHom_of_isEqToHom (f.2.2.map C.t₀.toFunctor)
          ((IsEqToHom.refl F.1).map C.s₀.toFunctor) _ _ },
    (isEqUpTo_map (congrArg Hom.toFunctor C.whiskerR_source) _).isEqToHom
      (IsEqToHom.map C.hcomp.toFunctor
        (h := StrictPullback.isEqToHom_of_components f.2.1 (IsEqToHom.refl F.1))),
    (isEqUpTo_map (congrArg Hom.toFunctor C.whiskerR_target) _).isEqToHom
      (IsEqToHom.map C.hcomp.toFunctor
        (h := StrictPullback.isEqToHom_of_components f.2.2 (IsEqToHom.refl F.1)))⟩

/-- A 3-morphism with a 1-morphism on its left. -/
def whiskerLMap (D : HomBicategory C a b) {h k : F ⟶ F'} (f : h ⟶ k) :
    whiskerL D h ⟶ whiskerL D k :=
  ⟨C.whiskerL.toFunctor.map
      { fst := 𝟙 D.1
        snd := f.1
        w := comp_eqToHom_of_isEqToHom ((IsEqToHom.refl D.1).map C.t₀.toFunctor)
          (f.2.1.map C.s₀.toFunctor) _ _ },
    (isEqUpTo_map (congrArg Hom.toFunctor C.whiskerL_source) _).isEqToHom
      (IsEqToHom.map C.hcomp.toFunctor
        (h := StrictPullback.isEqToHom_of_components (IsEqToHom.refl D.1) f.2.1)),
    (isEqUpTo_map (congrArg Hom.toFunctor C.whiskerL_target) _).isEqToHom
      (IsEqToHom.map C.hcomp.toFunctor
        (h := StrictPullback.isEqToHom_of_components (IsEqToHom.refl D.1) f.2.2))⟩

/-- An identity with a 1-morphism on its right is an identity. -/
def expandR (D : HomBicategory C a b) (F : HomBicategory C b c) :
    whiskerR (𝟙 D) F ≅ 𝟙 (hcomp D F) :=
  TwoCell.isoMk (C.expandR D.1 F.1 (D.2.2.trans F.2.1.symm)) rfl rfl (C.expandR_source ..)
    (C.expandR_target ..)

/-- An identity with a 1-morphism on its left is an identity. -/
def expandL (D : HomBicategory C a b) (F : HomBicategory C b c) :
    whiskerL D (𝟙 F) ≅ 𝟙 (hcomp D F) :=
  TwoCell.isoMk (C.expandL D.1 F.1 (D.2.2.trans F.2.1.symm)) rfl rfl (C.expandL_source ..)
    (C.expandL_target ..)

/-- A composite with a 1-morphism on its right is a composite. -/
def dewhiskerR (h : D ⟶ D') (k : D' ⟶ D'') (F : HomBicategory C b c) :
    whiskerR (h ≫ k) F ≅ whiskerR h F ≫ whiskerR k F :=
  TwoCell.isoMk (C.dewhiskerR h.1 k.1 F.1 (h.2.2.trans k.2.1.symm) (composableR h F)) rfl rfl
    (C.dewhiskerR_source ..) (C.dewhiskerR_target ..)

/-- A composite with a 1-morphism on its left is a composite. -/
def dewhiskerL (D : HomBicategory C a b) (h : F ⟶ F') (k : F' ⟶ F'') :
    whiskerL D (h ≫ k) ≅ whiskerL D h ≫ whiskerL D k :=
  TwoCell.isoMk (C.dewhiskerL D.1 h.1 k.1 (h.2.2.trans k.2.1.symm) (composableL D h)) rfl rfl
    (C.dewhiskerL_source ..) (C.dewhiskerL_target ..)

/-- Two 2-morphisms side by side, the left one above. -/
theorem compV_left_above {h k : C.C₂.carrier} {D' F : C.C₁.carrier} (hD : C.tgt₁ h = D')
    (hF : C.src₁ k = F) (e₁ e₂ e₃ w) : C.compV (C.whR h F e₁) (C.whL D' k e₂) e₃ =
      C.compV (C.whR h (C.src₁ k) w) (C.whL (C.tgt₁ h) k (Operations.tgt_left w))
        (Operations.switch_left_above w) := by
  subst hD hF
  rfl

/-- Two 2-morphisms side by side, the right one above. -/
theorem compV_right_above {h k : C.C₂.carrier} {D F' : C.C₁.carrier} (hD : C.src₁ h = D)
    (hF : C.tgt₁ k = F') (e₁ e₂ e₃ w) :
    C.compV (C.whL (C.src₁ h) k w) (C.whR h (C.tgt₁ k) (Operations.tgt_right w))
        (Operations.switch_right_above w) = C.compV (C.whL D k e₁) (C.whR h F' e₂) e₃ := by
  subst hD hF
  rfl

/-- The interchange of two 2-morphisms side by side: either may come first. -/
def switch (h : D ⟶ D') (k : F ⟶ F') :
    whiskerR h F ≫ whiskerL D' k ≅ whiskerL D k ≫ whiskerR h F' :=
  TwoCell.isoMk (C.switch h.1 k.1 ((composableR h F).trans (congrArg C.src₀ k.2.1.symm)))
    (compV_left_above h.2.2 k.2.1 (composableR h F) (composableL D' k) _ _)
    (compV_right_above h.2.1 k.2.2 (composableL D k) (composableR h F') _ _) (C.switch_source ..)
    (C.switch_target ..)

/-- Two 2-morphisms side by side, the left one above. -/
abbrev beside (h : D ⟶ D') (k : F ⟶ F') : hcomp D F ⟶ hcomp D' F' :=
  whiskerR h F ≫ whiskerL D' k

/-- Two 3-morphisms side by side. -/
abbrev besideMap {h h' : D ⟶ D'} {k k' : F ⟶ F'} (f : h ⟶ h') (g : k ⟶ k') :
    beside h k ⟶ beside h' k' :=
  whiskerRMap f F ▷ whiskerL D' k ≫ whiskerR h' F ◁ whiskerLMap D' g

end StatementNotions.HomBicategory
