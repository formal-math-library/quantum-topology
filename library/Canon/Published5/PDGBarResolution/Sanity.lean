/-
Tests for the bar resolution of p-DG modules.
-/
import Canon.Algebra.PDG.Induction.Sanity
import Canon.Lemmas.Checks.PDG.DerivedIsomorphisms
import Canon.Lemmas.Checks.PDG.DerivedTensor
import Canon.Lemmas.Checks.PDG.InductionClass
import Canon.Published5.PDGBarResolution
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Tests for the bar resolution of p-DG modules

The bar resolution of a module maps to it by a quasi-isomorphism, and any resolution by a cofibrant
module represents it.  The free module is its own bar resolution.  The free module over `𝔽₃[x]`
twisted by `x` is not.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

namespace BarResolutionSanity

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {B : Alg k p δ}

/-- Law. The bar resolution is the only left adjoint of the localization functor. -/
theorem nonempty_iso_barResolution_iff (F : DerivedCategory B ⥤ HomotopyCategory B) :
    Nonempty (F ≅ barResolution B) ↔ Nonempty (F ⊣ derivedQ B) :=
  ⟨fun ⟨e⟩ => ⟨(barResolutionAdjunction B).ofNatIsoLeft e.symm⟩,
    fun ⟨adj⟩ => ⟨adj.leftAdjointUniq (barResolutionAdjunction B)⟩⟩

/-- Property. The bar resolution does not see quasi-isomorphisms. -/
theorem leftOrthogonal_barResolution (M : DerivedCategory B) :
    (quasiIso B).LeftOrthogonal ((barResolution B).obj M) :=
  (barResolutionAdjunction B).leftOrthogonal_obj_of_isLocalization (quasiIso B) M

/-- Property. The bar resolution of a module maps to it by a quasi-isomorphism. -/
theorem exists_isQuasiIso (M : Mod B) :
    ∃ f : ((barResolution B).obj (toDerived M)).as ⟶ M, IsQuasiIso f := by
  obtain ⟨f, hf⟩ := (toHomotopy B).map_surjective
    ((barResolutionAdjunction B).counit.app ((toHomotopy B).obj M))
  have h := (barResolutionAdjunction B).isIso_map_counit (quasiIso B) ((toHomotopy B).obj M)
  rw [← hf] at h
  exact ⟨f, (Checks.PDGDerived.isIso_toDerivedMap_iff f).1 h⟩

/-- Law. Quasi-isomorphisms from modules that do not see quasi-isomorphisms compute it. -/
theorem nonempty_iso_of_leftOrthogonal {P M : Mod B} {f : P ⟶ M} (hf : IsQuasiIso f)
    (hP : (quasiIso B).LeftOrthogonal ((toHomotopy B).obj P)) :
    Nonempty ((barResolution B).obj (toDerived M) ≅ (toHomotopy B).obj P) := by
  have h₁ := (barResolutionAdjunction B).isIso_map_counit (quasiIso B) ((toHomotopy B).obj P)
  have h₂ := MorphismProperty.isIso_of_leftOrthogonal (derivedQ B)
    (leftOrthogonal_barResolution _) hP
      ((barResolutionAdjunction B).counit.app ((toHomotopy B).obj P))
  have h₃ := (Checks.PDGDerived.isIso_toDerivedMap_iff f).2 hf
  exact ⟨(barResolution B).mapIso (asIso (toDerivedMap f)).symm ≪≫ @asIso _ _ _ _ _ h₂⟩

/-- Law. On the page modules are resolved by cofibrant ones. -/
theorem nonempty_iso_of_isCofibrant {P M : Mod B} {f : P ⟶ M} (hf : IsQuasiIso f)
    (hP : Checks.PDGDerivedTensor.IsCofibrant P) :
    Nonempty ((barResolution B).obj (toDerived M) ≅ (toHomotopy B).obj P) :=
  nonempty_iso_of_leftOrthogonal hf hP.leftOrthogonal

/-- Example. Every module has a surjective quasi-isomorphism from its bar resolution. -/
theorem exists_surjective (M : Mod B) : ∃ (P : Mod B) (f : P ⟶ M),
    Function.Surjective f.toLinearMap ∧ IsQuasiIso f ∧
      Nonempty ((barResolution B).obj (toDerived M) ≅ (toHomotopy B).obj P) := by
  obtain ⟨P, f, hf, hf', hP⟩ := Checks.PDGResolution.exists_resolution M
  exact ⟨P, f, hf, hf', nonempty_iso_of_leftOrthogonal hf' hP⟩

/-- Value. The free module is its own bar resolution. -/
theorem barResolution_regular : Nonempty
    ((barResolution B).obj (toDerived (Mod.regular B)) ≅ (toHomotopy B).obj (Mod.regular B)) :=
  nonempty_iso_of_leftOrthogonal (isQuasiIso_id _)
    (Checks.PDGDerivedTensor.leftOrthogonal_of_retract
      (Checks.PDGResolution.leftOrthogonal_regular B 0)
        ((toHomotopy B).mapIso (Mod.shiftZeroIso (Mod.regular B))).inv_hom_id)

/-- Give-back. On the page the target is a full subcategory `S` of the homotopy category, which
contains the bar resolutions and whose objects do not see quasi-isomorphisms. The localization
functor is an equivalence on it, and the bar resolution its left adjoint. -/
theorem barResolution_subcategory {S : ObjectProperty (HomotopyCategory B)}
    (hS : ∀ P, S P → (quasiIso B).LeftOrthogonal P) (h : ∀ M, S ((barResolution B).obj M)) :
    (S.ι ⋙ derivedQ B).IsEquivalence ∧
      Nonempty (S.lift (barResolution B) h ⊣ S.ι ⋙ derivedQ B) := by
  have hQ (P N : S.FullSubcategory) := MorphismProperty.bijective_map_of_leftOrthogonal (derivedQ B)
    (hS P.obj P.property) N.obj
  have := Localization.essSurj (derivedQ B) (quasiIso B)
  refine ⟨⟨⟨fun {P N} f g hfg => ObjectProperty.hom_ext _ ((hQ P N).1 hfg)⟩, ⟨fun {P N} f => ?_⟩,
    ⟨fun M => ⟨⟨_, h M⟩, ⟨?_⟩⟩⟩⟩, ⟨(barResolutionAdjunction B).restrictFullyFaithful (.id _)
      S.fullyFaithfulι (Iso.refl _) (Iso.refl _)⟩⟩
  · obtain ⟨g, hg⟩ := (hQ P N).2 f
    exact ⟨⟨g⟩, hg⟩
  · let N := (derivedQ B).objPreimage M
    let e := (derivedQ B).objObjPreimageIso M
    have := (barResolutionAdjunction B).isIso_map_counit (quasiIso B) N
    exact (derivedQ B).mapIso ((barResolution B).mapIso e.symm) ≪≫
      asIso ((derivedQ B).map ((barResolutionAdjunction B).counit.app N)) ≪≫ e

/-- Left adjoint functors take zero objects to zero objects. -/
theorem isZero_obj {C D : Type*} [Category* C] [Category* D] [Limits.HasZeroMorphisms D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {Z : C} (hZ : Limits.IsZero Z) : Limits.IsZero (F.obj Z) :=
  (Limits.IsZero.iff_id_eq_zero _).2 ((adj.homEquiv _ _).injective (hZ.eq_of_src _ _))

open InductionSanity in
/-- Non-example. The bar resolution of a module need not be homotopy equivalent to it: that of the
free module over `𝔽₃[x]` twisted by `x` is zero. -/
theorem not_nonempty_iso : ¬ Nonempty
    ((barResolution _).obj (toDerived twistedFree) ≅ (toHomotopy _).obj twistedFree) := fun ⟨e⟩ =>
  twistedFree_spec.2 ((derivedQ _).map_isZero
    (isZero_obj (AlgHom.inductionHomotopyAdjunction evalHom)
      ((isZero_obj (barResolutionAdjunction _) twistedFree_spec.1).of_iso e.symm)))

end BarResolutionSanity

end Published5.PDG

end
