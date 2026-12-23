import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.TangleGeneral.Glued.Proofs.Sections
import Canon.TangleGeneral.Glued.Proofs.SectionsPullback

/-!
# Pairs of maps and a section, evaluated at a vertex

Two maps to a Kan complex from the two pieces of a simplicial set, with a section over the common
part having the prescribed values, form a fibre product.  It is the space of glued sections, so
its value at a vertex with anodyne inclusion is a weak equivalence.

## Main results

* `TangleGeneral.Glued.isWeakEquivalence_pullback_evalAt`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Glued

variable {P W E : SSet.{0}} {L R T : P.Subcomplex}

/-- The constant family at the identity is the identity point. -/
theorem toUnit_idPoint (A K : SSet.{0}) :
    toUnit A ≫ idPoint K = SSet.const (SSet.diagramVertex (𝟙 K)) := by
  refine uncurry_injective ?_
  rw [idPoint, uncurry_natural_left, uncurry_curry, whiskerLeft_fst,
    ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from A), uncurry_natural_left,
    ← SSet.yonedaEquiv_symm_zero, SSet.diagramVertex, Equiv.symm_apply_apply, uncurry_curry,
    Category.comp_id, whiskerLeft_fst]

/-- A section lies over the identity. -/
theorem sectionSpaceι_map {S : SSet.{0}} (π : W ⟶ S) :
    sectionSpaceι π ≫ (ihom S).map π = SSet.const (SSet.diagramVertex (𝟙 S)) := by
  rw [← toUnit_idPoint]
  exact pullback.condition.trans (congrArg (· ≫ idPoint S) (Subsingleton.elim _ _))

/-- The values of a pair of maps on the common part. -/
abbrev pairValues (hTL : T ≤ L) (hTR : T ≤ R) :
    (ihom (L : SSet.{0})).obj E ⊗ (ihom (R : SSet.{0})).obj E ⟶
      (ihom (T : SSet.{0})).obj E ⊗ (ihom (T : SSet.{0})).obj E :=
  (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hTL)).app E ⊗ₘ
    (MonoidalClosed.pre (SSet.Subcomplex.homOfLE hTR)).app E

/-- The values of a section under two maps. -/
abbrev sectionValues {S : SSet.{0}} (π : W ⟶ S) (p q : W ⟶ E) :
    sectionSpace π ⟶ (ihom S).obj E ⊗ (ihom S).obj E :=
  sectionSpaceι π ≫ lift ((ihom S).map p) ((ihom S).map q)

/-- **Evaluation of pairs with a section.** Let `L` and `R` cover `P` with common part `T`, let
`(π, p)` and `(π, q)` be trivial fibrations and let the inclusion of the vertex `x` of `L` into
`P` be anodyne.  Then maps from `L` and `R` to `E` with a section of `π` over their values on `T`
are weakly equivalent to `E` by the value at `x`. -/
theorem isWeakEquivalence_pullback_evalAt [SSet.KanComplex E] (hTL : T ≤ L) (hTR : T ≤ R)
    (hcover : L ⊔ R = ⊤) (hinf : L ⊓ R ≤ T) (π : W ⟶ (T : SSet.{0})) (p q : W ⟶ E)
    (hp : (MorphismProperty.monomorphisms SSet.{0}).rlp (lift π p))
    (hq : (MorphismProperty.monomorphisms SSet.{0}).rlp (lift π q)) (x : (L : SSet.{0}) _⦋0⦌)
    (hx : SSet.anodyneExtensions (SSet.Subcomplex.ofSimplex x.1).ι) :
    Canon.IsWeakEquivalence (pullback.fst (pairValues hTL hTR) (sectionValues π p q) ≫
      fst _ _ ≫ SSet.evalAt E x) := by
  let Γ := gluedSections hTL hTR π p q
  -- a pair with a section is a point of the glued sections
  let u : pullback (pairValues (E := E) hTL hTR) (sectionValues π p q) ⟶ gluedAmbient L R T W E :=
    lift (pullback.fst _ _ ≫ fst _ _)
      (lift (pullback.fst _ _ ≫ snd _ _) (pullback.snd _ _ ≫ sectionSpaceι π))
  have hu := pullback.condition (f := pairValues (E := E) hTL hTR) (g := sectionValues π p q)
  let inv : pullback (pairValues (E := E) hTL hTR) (sectionValues π p q) ⟶ (Γ : SSet.{0}) :=
    SSet.Subcomplex.lift u (range_le_gluedSections
      (by
        simp [u, sectionSpaceι_map, SSet.comp_const])
      (by simpa [u, pairValues, sectionValues] using (hu =≫ fst _ _).symm)
      (by simpa [u, pairValues, sectionValues] using (hu =≫ snd _ _).symm))
  -- and a glued section is a pair with a section
  let s : (Γ : SSet.{0}) ⟶ sectionSpace π :=
    pullback.lift (Γ.ι ≫ snd _ _ ≫ snd _ _) (toUnit _) (by
      rw [toUnit_idPoint]
      simpa [SSet.comp_const] using comp_gluedSections_eq (𝟙 (Γ : SSet.{0})) fun l z hz => hz.1)
  let hom : (Γ : SSet.{0}) ⟶ pullback (pairValues (E := E) hTL hTR) (sectionValues π p q) :=
    pullback.lift (Γ.ι ≫ lift (fst _ _) (snd _ _ ≫ fst _ _)) s (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simpa [s, sectionSpaceι, pairValues, sectionValues, pullback.lift_fst_assoc] using
          (comp_gluedSections_eq (𝟙 (Γ : SSet.{0})) fun l z hz => hz.2.1).symm
      · simpa [s, sectionSpaceι, pairValues, sectionValues, pullback.lift_fst_assoc] using
          (comp_gluedSections_eq (𝟙 (Γ : SSet.{0})) fun l z hz => hz.2.2).symm)
  have hinv : inv ≫ Γ.ι = u := SSet.Subcomplex.lift_ι ..
  have e₁ : inv ≫ hom = 𝟙 _ := by
    refine pullback.hom_ext ?_ (pullback.hom_ext ?_ (Subsingleton.elim _ _))
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hinv]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [u]
    · rw [Category.assoc, Category.assoc, Category.id_comp, pullback.lift_snd_assoc]
      rw [pullback.lift_fst, ← Category.assoc, hinv]
      simp [u, sectionSpaceι]
  have e₂ : hom ≫ inv = 𝟙 _ := by
    refine (cancel_mono Γ.ι).1 ?_
    rw [Category.assoc, hinv, Category.id_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [u, hom, pullback.lift_fst_assoc]
    · simp [u, hom, pullback.lift_fst_assoc]
    · simp [u, hom, s, sectionSpaceι, pullback.lift_snd_assoc, pullback.lift_fst]
  have : IsIso inv := ⟨hom, e₁, e₂⟩
  have h := (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_evalLeft (π := π) (p := p) (q := q) (hTL := hTL) (hTR := hTR)
      hcover hinf hp hq x hx)
  have e : inv ≫ evalLeft hTL hTR π p q x =
      pullback.fst (pairValues hTL hTR) (sectionValues π p q) ≫ fst _ _ ≫ SSet.evalAt E x := by
    rw [evalLeft, ← Category.assoc, hinv]
    simp [u]
  exact e ▸ (Canon.IsWeakEquivalence.of_isIso inv).comp h

end TangleGeneral.Glued
