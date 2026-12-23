/-
Adjunctions of centred bimodule categories give split pairs of labelled 2-morphisms.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.StandardAdjunctions
import Canon.BraidedDualizability.RigidBrTens.Proofs.TwoAdjunctions
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.NaturalZigzag
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.StandardConstraints

/-!
# Standard adjunctions of rigid labelled 2-morphisms

An adjunction of centred bimodule categories, read in the bicategory of labelled 2-morphisms at
the chosen composites, has the zigzag identities for the standard constraints. So in a space
presented as a sub-4-category full on 3-morphisms that contains the 2-morphisms of `RigidBrTens`,
each of these is both members of adjunctions for them.

* `BraidedDualizability.RigidField.standard_left_zigzag_eq`, `standard_right_zigzag_eq`.
* `BraidedDualizability.RigidField.exists_isStandard`: the adjunctions.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat PrTensor

namespace BraidedDualizability.RigidField

open Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A) {X Y : S.Obj}
  {B : Type u'} [Bicategory.{w, w'} B] (C₀ : Comparison (isComplete_oneHom P X Y) B)

variable {i j : (twoLabels P X Y).Bicat C₀}

variable (hfull : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : M.1 ⟶ N.1), S.three f)
  {R : SubBrTens k} {f : i ⟶ j} {g : j ⟶ i} {hX : R.obj X.1} {hY : R.obj Y.1}
  {hi : R.one i.val.1} {hj : R.one j.val.1} {hf : R.two (twoOf P C₀ f).1}
  {hg : R.two (twoOf P C₀ g).1}
  (adj : BimoduleAdjunction R (X := ⟨X.1, hX⟩) (Y := ⟨Y.1, hY⟩) (C := ⟨i.val.1, hi⟩)
    (D := ⟨j.val.1, hj⟩) ⟨(twoOf P C₀ f).1, hf⟩ ⟨(twoOf P C₀ g).1, hg⟩)
  {e : Bicategory.Equivalence adj.MN.1 (twoOf P C₀ (f ≫ g)).1}
  {d : Bicategory.Equivalence adj.NM.1 (twoOf P C₀ (g ≫ f)).1}
  {η : S.Three (twoOf P C₀ (𝟙 i)) (twoOf P C₀ (f ≫ g))}
  {ε : S.Three (twoOf P C₀ (g ≫ f)) (twoOf P C₀ (𝟙 j))}

/-- The zigzag at the left member of an adjunction of centred bimodule categories, read at chosen
composites, is an identity for the standard constraints. -/
theorem standard_left_zigzag_eq
    (he : CenteredBimod.IsInducedFunctor adj.compMN (chosen P C₀ f g) (𝟙 _) (𝟙 _) e.hom)
    (hd : CenteredBimod.IsInducedFunctor adj.compNM (chosen P C₀ g f) (𝟙 _) (𝟙 _) d.hom)
    (hη : η.1 = adj.unit.1 ≫ e.hom) (hε : ε.1 = d.inv ≫ adj.counit.1) :
    threeMor P C₀ η ▷ f ≫ ((RigidField.standardConstraints P C₀ hfull).associator f g f).hom ≫
        f ◁ threeMor P C₀ ε =
      ((RigidField.standardConstraints P C₀ hfull).leftUnitor f).hom ≫
        ((RigidField.standardConstraints P C₀ hfull).rightUnitor f).inv := by
  obtain ⟨H₁, eH₁, hH₁⟩ := TwoCells.exists_whiskerRight η f
  obtain ⟨H₂, eH₂, hH₂⟩ := TwoCells.exists_whiskerLeft f ε
  simp only [RigidField.standardConstraints, RigidField.threeIso]
  rw [← eH₁, ← eH₂]
  simp only [TwoCells.threeMor_comp]
  apply (TwoCells.threeMor_eq_iff _ _).2
  obtain ⟨l, r, R, Q, cR, cQ, h₁, a, h₂, hl, hr, hh₁, ha, -, -, hh₂, ⟨z⟩⟩ := adj.left_zigzag
  obtain ⟨t, ht⟩ := PrTensorLemmas.exists_isInducedFunctor cR (chosen P C₀ (f ≫ g) f)
    e.hom (𝟙 _)
  obtain ⟨t', ht'⟩ := PrTensorLemmas.exists_isInducedFunctor cQ (chosen P C₀ f (g ≫ f))
    (𝟙 _) d.hom
  obtain ⟨i₂⟩ := TwoCells.nonempty_iso_associator_naturality _ _ _ _ _ _ _ _ ha
    (isAssociator_associatorEquivalence P C₀ f g f) he ht hd ht'
  have hc₁ :
      CenteredBimod.IsInducedFunctor (chosen P C₀ (𝟙 i) f) (chosen P C₀ (f ≫ g) f)
        (𝟙 (twoOf P C₀ (𝟙 i)).1 ≫ 𝟙 (twoOf P C₀ (𝟙 i)).1 ≫ adj.unit.1 ≫ e.hom)
        (𝟙 (twoOf P C₀ f).1 ≫ 𝟙 (twoOf P C₀ f).1 ≫ 𝟙 (twoOf P C₀ f).1 ≫ 𝟙 (twoOf P C₀ f).1)
        ((leftUnitEquivalence P C₀ f).hom ≫ 𝟙 (twoOf P C₀ f).1 ≫ h₁.1 ≫ t) :=
    isInducedFunctor_comp_bimod (isInducedFunctor_leftUnitEquivalence P C₀ f).1
      (isInducedFunctor_comp_bimod
        (isInducedFunctor_of_isLeftUnit (isLeftUnitBimodComposite_ofLeftAction _) hl (𝟙 _))
        (isInducedFunctor_comp_bimod hh₁ ht))
  obtain ⟨i₁⟩ := nonempty_iso_of_isInducedFunctor_of_iso hH₁ hc₁
    (eqToIso hη ≪≫ (λ_ _).symm ≪≫ (λ_ _).symm)
    ((λ_ _).symm ≪≫ (λ_ _).symm ≪≫ (λ_ _).symm)
  have hc₃ :
      CenteredBimod.IsInducedFunctor cQ (chosen P C₀ f (𝟙 j))
        (𝟙 (twoOf P C₀ f).1 ≫ 𝟙 (twoOf P C₀ f).1 ≫ 𝟙 (twoOf P C₀ f).1)
        (adj.counit.1 ≫ 𝟙 (twoOf P C₀ (𝟙 j)).1 ≫ 𝟙 (twoOf P C₀ (𝟙 j)).1)
        (h₂.1 ≫ 𝟙 (twoOf P C₀ f).1 ≫ (rightUnitEquivalence P C₀ f).inv) :=
    isInducedFunctor_comp_bimod hh₂
      (isInducedFunctor_comp_bimod
        (isInducedFunctor_of_isRightUnit hr (isRightUnitBimodComposite_ofRightAction _) (𝟙 _))
        (isInducedFunctor_rightUnitEquivalence P C₀ f).2)
  obtain ⟨i₃⟩ := nonempty_iso_of_isInducedFunctor_of_iso
    (isInducedFunctor_comp_centered ht' hH₂) hc₃
    (whiskerLeftIso _ (λ_ _).symm)
    (whiskerLeftIso _ (eqToIso hε) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso d.unit.symm _ ≪≫
      λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (λ_ _).symm)
  exact nonempty_zigzag_transport (i₁ ≪≫ whiskerLeftIso _ (λ_ _)) i₂
    (i₃ ≪≫ whiskerLeftIso _ (λ_ _)) z

/-- The zigzag at the right member of an adjunction of centred bimodule categories, read at chosen
composites, is an identity for the standard constraints. -/
theorem standard_right_zigzag_eq
    (he : CenteredBimod.IsInducedFunctor adj.compMN (chosen P C₀ f g) (𝟙 _) (𝟙 _) e.hom)
    (hd : CenteredBimod.IsInducedFunctor adj.compNM (chosen P C₀ g f) (𝟙 _) (𝟙 _) d.hom)
    (hη : η.1 = adj.unit.1 ≫ e.hom) (hε : ε.1 = d.inv ≫ adj.counit.1) :
    g ◁ threeMor P C₀ η ≫ ((RigidField.standardConstraints P C₀ hfull).associator g f g).inv ≫
        threeMor P C₀ ε ▷ g =
      ((RigidField.standardConstraints P C₀ hfull).rightUnitor g).hom ≫
        ((RigidField.standardConstraints P C₀ hfull).leftUnitor g).inv := by
  obtain ⟨H₁, eH₁, hH₁⟩ := TwoCells.exists_whiskerLeft g η
  obtain ⟨H₂, eH₂, hH₂⟩ := TwoCells.exists_whiskerRight ε g
  simp only [RigidField.standardConstraints, RigidField.threeIso]
  rw [← eH₁, ← eH₂]
  simp only [TwoCells.threeMor_comp]
  apply (TwoCells.threeMor_eq_iff _ _).2
  obtain ⟨r, l, R, Q, cR, cQ, h₁, a, h₂, hr, hl, hh₁, ha, -, -, hh₂, ⟨z⟩⟩ := adj.right_zigzag
  obtain ⟨t, ht⟩ := PrTensorLemmas.exists_isInducedFunctor cR (chosen P C₀ g (f ≫ g))
    (𝟙 _) e.hom
  obtain ⟨t', ht'⟩ := PrTensorLemmas.exists_isInducedFunctor cQ (chosen P C₀ (g ≫ f) g)
    d.hom (𝟙 _)
  obtain ⟨i₂⟩ := TwoCells.nonempty_iso_associator_naturality _ _ _ _ _ _ _ _ ha
    (isAssociator_associatorEquivalence P C₀ g f g) hd ht' he ht
  have hc₁ :
      CenteredBimod.IsInducedFunctor (chosen P C₀ g (𝟙 i)) (chosen P C₀ g (f ≫ g))
        (𝟙 (twoOf P C₀ g).1 ≫ 𝟙 (twoOf P C₀ g).1 ≫ 𝟙 (twoOf P C₀ g).1 ≫ 𝟙 (twoOf P C₀ g).1)
        (𝟙 (twoOf P C₀ (𝟙 i)).1 ≫ 𝟙 (twoOf P C₀ (𝟙 i)).1 ≫ adj.unit.1 ≫ e.hom)
        ((rightUnitEquivalence P C₀ g).hom ≫ 𝟙 (twoOf P C₀ g).1 ≫ h₁.1 ≫ t) :=
    isInducedFunctor_comp_bimod (isInducedFunctor_rightUnitEquivalence P C₀ g).1
      (isInducedFunctor_comp_bimod
        (isInducedFunctor_of_isRightUnit (isRightUnitBimodComposite_ofRightAction _) hr (𝟙 _))
        (isInducedFunctor_comp_bimod hh₁ ht))
  obtain ⟨i₁⟩ := nonempty_iso_of_isInducedFunctor_of_iso hH₁ hc₁
    ((λ_ _).symm ≪≫ (λ_ _).symm ≪≫ (λ_ _).symm)
    (eqToIso hη ≪≫ (λ_ _).symm ≪≫ (λ_ _).symm)
  have hc₃ :
      CenteredBimod.IsInducedFunctor cQ (chosen P C₀ (𝟙 j) g)
        (adj.counit.1 ≫ 𝟙 (twoOf P C₀ (𝟙 j)).1 ≫ 𝟙 (twoOf P C₀ (𝟙 j)).1)
        (𝟙 (twoOf P C₀ g).1 ≫ 𝟙 (twoOf P C₀ g).1 ≫ 𝟙 (twoOf P C₀ g).1)
        (h₂.1 ≫ 𝟙 (twoOf P C₀ g).1 ≫ (leftUnitEquivalence P C₀ g).inv) :=
    isInducedFunctor_comp_bimod hh₂
      (isInducedFunctor_comp_bimod
        (isInducedFunctor_of_isLeftUnit hl (isLeftUnitBimodComposite_ofLeftAction _) (𝟙 _))
        (isInducedFunctor_leftUnitEquivalence P C₀ g).2)
  obtain ⟨i₃⟩ := nonempty_iso_of_isInducedFunctor_of_iso
    (isInducedFunctor_comp_centered ht' hH₂) hc₃
    (whiskerLeftIso _ (eqToIso hε) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso d.unit.symm _ ≪≫
      λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (λ_ _).symm)
    (whiskerLeftIso _ (λ_ _).symm)
  exact nonempty_zigzag_transport (i₁ ≪≫ whiskerLeftIso _ (λ_ _))
    (inverseSquare a (associatorEquivalence P C₀ g f g) i₂)
    (i₃ ≪≫ whiskerLeftIso _ (λ_ _)) z

include adj in
/-- An adjunction of centred bimodule categories is an adjunction for the standard constraints. -/
theorem exists_isStandard_of_bimoduleAdjunction :
    ∃ (η : 𝟙 i ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 j),
      IsStandard (RigidField.standardConstraints P C₀ hfull) η ε := by
  obtain ⟨e, he, -⟩ := exists_equivalence_of_composites adj.compMN (chosen P C₀ f g)
  obtain ⟨d, hd, -⟩ := exists_equivalence_of_composites adj.compNM (chosen P C₀ g f)
  let η : S.Three (twoOf P C₀ (𝟙 i)) (twoOf P C₀ (f ≫ g)) :=
    ⟨adj.unit.1 ≫ e.hom, hfull _⟩
  let ε : S.Three (twoOf P C₀ (g ≫ f)) (twoOf P C₀ (𝟙 j)) :=
    ⟨d.inv ≫ adj.counit.1, hfull _⟩
  exact ⟨threeMor P C₀ η, threeMor P C₀ ε,
    standard_left_zigzag_eq P C₀ hfull adj he hd (η := η) (ε := ε) rfl rfl,
    standard_right_zigzag_eq P C₀ hfull adj he hd (η := η) (ε := ε) rfl rfl⟩

include hfull in
/-- A labelled 2-morphism with enough compact projectives between cp-rigid labels is both members
of adjunctions for the standard constraints, the other members being of the same kind. -/
theorem exists_isStandard (hR : R.IsRigidBrTens)
    (hle : ∀ {X' Y' : BrTensCat k} {C D : CentralAlg X' Y'} (M : CenteredBimod C D),
      R.two M → S.two M)
    (f : i ⟶ j) (hf : R.two (twoOf P C₀ f).1) :
    (∃ g : j ⟶ i, R.two (twoOf P C₀ g).1 ∧ ∃ (η : 𝟙 i ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 j),
      IsStandard (RigidField.standardConstraints P C₀ hfull) η ε) ∧
      ∃ g : j ⟶ i, R.two (twoOf P C₀ g).1 ∧ ∃ (η : 𝟙 j ⟶ g ≫ f) (ε : f ≫ g ⟶ 𝟙 i),
        IsStandard (RigidField.standardConstraints P C₀ hfull) η ε := by
  obtain ⟨⟨L, hL, ⟨adjL⟩⟩, N, hN, ⟨adjR⟩⟩ :=
    exists_bimoduleAdjunctions hR (twoOf P C₀ f).1 hf
  exact ⟨⟨(⟨N, hle N hN⟩ : S.Two j.val i.val), hN,
      exists_isStandard_of_bimoduleAdjunction P C₀ hfull (f := f)
        (g := (⟨N, hle N hN⟩ : S.Two j.val i.val)) adjR⟩,
    (⟨L, hle L hL⟩ : S.Two j.val i.val), hL,
    exists_isStandard_of_bimoduleAdjunction P C₀ hfull
      (f := (⟨L, hle L hL⟩ : S.Two j.val i.val)) (g := f) adjL⟩

end BraidedDualizability.RigidField

end
