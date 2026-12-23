import Canon.Algebra.Homology.DerivedCategory.SheafCohomology.Sanity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.AffineLine
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenSections
import Canon.StatementNotions.WebsterWilliamson.Adic.Extension

/-!
# Tests of the two extensions from an open substack

* The extension by zero is left adjoint to the restriction, and the derived direct image is right
  adjoint to it. Both extensions of a complex restrict to the complex, so they are full and
  faithful.
* The cohomology sheaves of an extension by zero have no stalks outside the open substack, and there
  they have the stalks of the complex inside it.
* The derived direct image of a sheaf has in degree zero the direct image. Its sections are those on
  the open part of a scheme.
* The affine line has the complement of the origin as an open part. The constant sheaf on the affine
  line has no nonzero maps to the extension by zero from there, but it has one to the direct image.
-/

namespace WebsterWilliamson.Adic.Extension.Sanity

open CategoryTheory Limits DerivedCategory QuotientStack
open StatementNotions.WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U : OpenPart S)

/-- The extension by zero is left adjoint to the restriction. -/
theorem nonempty_extensionByZero_adjunction :
    Nonempty (extensionByZero F E U ⊣ (restriction F E U).mapDerivedPlus) :=
  ⟨(Adjunction.ofIsRightAdjoint (restriction F E U)).derivedPlus.ofNatIsoRight
    (rightDerivedExactIso _)⟩

/-- The derived direct image is right adjoint to the restriction. -/
theorem nonempty_directImage_adjunction :
    Nonempty ((restriction F E U).mapDerivedPlus ⊣ directImage F E U) :=
  ⟨(Adjunction.ofIsLeftAdjoint (restriction F E U)).derivedPlus⟩

/-- The restriction of an extension by zero is the given complex. -/
theorem nonempty_extensionByZero_restriction_iso :
    Nonempty (extensionByZero F E U ⋙ (restriction F E U).mapDerivedPlus ≅ 𝟭 _) := by
  let L := restriction F E U
  have : IsIso (Adjunction.ofIsRightAdjoint L).unit :=
    (Adjunction.Triple.mk (.ofIsRightAdjoint L)
      (.ofIsLeftAdjoint L)).isIso_unit_iff_isIso_counit.2 inferInstance
  exact ⟨(L.leftAdjoint.mapDerivedPlusComp L).symm ≪≫
    NatIso.mapDerivedPlus (asIso (Adjunction.ofIsRightAdjoint L).unit).symm ≪≫
      Functor.mapDerivedPlusId _⟩

/-- The restriction of a derived direct image is the given complex. -/
theorem nonempty_directImage_restriction_iso :
    Nonempty (directImage F E U ⋙ (restriction F E U).mapDerivedPlus ≅ 𝟭 _) := by
  obtain ⟨e⟩ := nonempty_extensionByZero_restriction_iso F E U
  obtain ⟨a⟩ := nonempty_extensionByZero_adjunction F E U
  obtain ⟨a'⟩ := nonempty_directImage_adjunction F E U
  exact ⟨((a.comp a').ofNatIsoLeft e).rightAdjointUniq .id⟩

/-- The extension by zero is full and faithful. -/
theorem nonempty_fullyFaithful_extensionByZero :
    Nonempty (extensionByZero F E U).FullyFaithful := by
  obtain ⟨e⟩ := nonempty_extensionByZero_restriction_iso F E U
  obtain ⟨a⟩ := nonempty_extensionByZero_adjunction F E U
  exact ⟨a.fullyFaithfulLOfCompIsoId e⟩

/-- The derived direct image is full and faithful. -/
theorem nonempty_fullyFaithful_directImage : Nonempty (directImage F E U).FullyFaithful := by
  obtain ⟨e⟩ := nonempty_directImage_restriction_iso F E U
  obtain ⟨a⟩ := nonempty_directImage_adjunction F E U
  exact ⟨a.fullyFaithfulROfCompIsoId e⟩

/-- The cohomology sheaves of an extension by zero are the extensions by zero of the cohomology
sheaves. -/
theorem nonempty_homology_extensionByZero_iso (K : Plus (ModuleSystem (Weil.openSubstack U) F E))
    (n : ℤ) : Nonempty ((Plus.homologyFunctor _ n).obj ((extensionByZero F E U).obj K) ≅
      (restriction F E U).leftAdjoint.obj ((Plus.homologyFunctor _ n).obj K)) :=
  ⟨((restriction F E U).leftAdjoint.mapDerivedPlusHomologyIso n).app K⟩

/-- The derived direct image of a sheaf has in degree zero the direct image of the sheaf. -/
theorem nonempty_homology_directImage_iso (V : ModuleSystem (Weil.openSubstack U) F E) :
    Nonempty ((Plus.homologyFunctor _ 0).obj ((directImage F E U).obj
      ((Plus.singleFunctor _ 0).obj V)) ≅ (restriction F E U).rightAdjoint.obj V) := by
  have := (Adjunction.ofIsLeftAdjoint (restriction F E U)).rightAdjoint_preservesLimits
  exact (restriction F E
    U).rightAdjoint.nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso V

/-- The direct image of a sheaf has in degree zero the sections of the sheaf on the open part of a
scheme where a function is invertible. -/
theorem nonempty_sections_directImage_iso (c : SemiInvariant S) (V : ModuleSystem S F E)
    (p : LisseEtale S F) (m : ℕ) :
    Nonempty ((Weil.sections p m).obj ((Plus.homologyFunctor _ 0).obj
      ((directImage F E c.openPart).obj ((Plus.singleFunctor _ 0).obj
        ((restriction F E c.openPart).obj V)))).obj ≅ (Weil.sections (p.away c) m).obj V.obj) := by
  obtain ⟨e⟩ := nonempty_homology_directImage_iso F E c.openPart ((restriction F E _).obj V)
  obtain ⟨e'⟩ := Weil.nonempty_sections_directImage_iso c V.obj p m
  exact ⟨(Weil.sections p m).mapIso ((IsModule ℓ).ι.mapIso e ≪≫
    (rightAdjointRestrictionIso F E c.openPart).app _) ≪≫ e'⟩

section Stalks

variable {F U} {P : GeometricPoint S F} (n : ℤ) (m : ℕᵒᵖ)

/-- The extension by zero has no stalks outside the open substack. -/
theorem isZero_stalk_extensionByZero (hP : P.point ∉ U.1 F)
    (K : Plus (ModuleSystem (Weil.openSubstack U) F E)) :
    IsZero ((adicStalk F E P.toPoint m).obj
      ((Plus.homologyFunctor _ n).obj ((extensionByZero F E U).obj K))) := by
  obtain ⟨e⟩ := nonempty_homology_extensionByZero_iso F E U K n
  exact (isZero_adicStalk_leftAdjoint hP _ m).of_iso ((adicStalk F E P.toPoint m).mapIso e)

theorem nonempty_stalk_iso (hP : P.point ∈ U.1 F) {K L : Plus (ModuleSystem S F E)}
    (e : (restriction F E U).mapDerivedPlus.obj K ≅ (restriction F E U).mapDerivedPlus.obj L) :
    Nonempty ((adicStalk F E P.toPoint m).obj ((Plus.homologyFunctor _ n).obj K) ≅
      (adicStalk F E P.toPoint m).obj ((Plus.homologyFunctor _ n).obj L)) :=
  let i := (restriction F E U).mapDerivedPlusHomologyIso n
  nonempty_adicStalk_iso hP (i.symm.app K ≪≫ (Plus.homologyFunctor _ n).mapIso e ≪≫ i.app L) m

/-- At the points of the open substack, the extension by zero has the stalks of the complex. -/
theorem nonempty_stalk_extensionByZero_iso (hP : P.point ∈ U.1 F) (K : Plus (ModuleSystem S F E)) :
    Nonempty ((adicStalk F E P.toPoint m).obj ((Plus.homologyFunctor _ n).obj
      ((extensionByZero F E U).obj ((restriction F E U).mapDerivedPlus.obj K))) ≅
        (adicStalk F E P.toPoint m).obj ((Plus.homologyFunctor _ n).obj K)) :=
  (nonempty_extensionByZero_restriction_iso F E U).elim fun e ↦
    nonempty_stalk_iso E n m hP (e.app ((restriction F E U).mapDerivedPlus.obj K))

/-- At the points of the open substack, the derived direct image has the stalks of the complex. -/
theorem nonempty_stalk_directImage_iso (hP : P.point ∈ U.1 F) (K : Plus (ModuleSystem S F E)) :
    Nonempty ((adicStalk F E P.toPoint m).obj ((Plus.homologyFunctor _ n).obj
      ((directImage F E U).obj ((restriction F E U).mapDerivedPlus.obj K))) ≅
        (adicStalk F E P.toPoint m).obj ((Plus.homologyFunctor _ n).obj K)) :=
  (nonempty_directImage_restriction_iso F E U).elim fun e ↦
    nonempty_stalk_iso E n m hP (e.app ((restriction F E U).mapDerivedPlus.obj K))

end Stalks

section Line

variable (k)

theorem eq_zero_of_hom (f : constantSheaf (baseLine k) F E ⟶
    (restriction F E (baseLine.punctured k)).leftAdjoint.obj
      ((restriction F E (baseLine.punctured k)).obj (constantSheaf (baseLine k) F E))) : f = 0 :=
  eq_zero_of_hom_leftAdjoint (baseLine.nonempty_hom_scheme k F) (baseLine.geometricPoint_notMem k) f

/-- The constant sheaf on the affine line has no maps to its extension by zero from the complement
of the origin. -/
theorem subsingleton_hom_extensionByZero :
    Subsingleton ((Plus.singleFunctor _ 0).obj (constantSheaf (baseLine k) F E) ⟶
      (extensionByZero F E (baseLine.punctured k)).obj ((Plus.singleFunctor _ 0).obj
        ((restriction F E (baseLine.punctured k)).obj (constantSheaf (baseLine k) F E)))) :=
  subsingleton_hom_single (eq_zero_of_hom k F E)

theorem not_isZero_restriction_line [FiniteDimensional ℚ_[ℓ] E] : ¬ IsZero
    ((restriction F E (baseLine.punctured k)).obj (constantSheaf (baseLine k) F E)) :=
  not_isZero_restriction (baseLine.geometricPoint_mem k)

/-- The constant sheaf on the affine line has a nonzero map to its direct image from the complement
of the origin. -/
theorem exists_hom_directImage_ne_zero [FiniteDimensional ℚ_[ℓ] E] :
    ∃ f : (Plus.singleFunctor _ 0).obj (constantSheaf (baseLine k) F E) ⟶
      (directImage F E (baseLine.punctured k)).obj ((Plus.singleFunctor _ 0).obj
        ((restriction F E (baseLine.punctured k)).obj (constantSheaf (baseLine k) F E))),
      f ≠ 0 := by
  obtain ⟨a⟩ := nonempty_directImage_adjunction F E (baseLine.punctured k)
  exact exists_hom_single_ne_zero (not_isZero_restriction_line k F E) a

end Line

end

end WebsterWilliamson.Adic.Extension.Sanity

namespace Supplements.WebsterWilliamson.Adic.Extension

open CategoryTheory DerivedCategory _root_.WebsterWilliamson QuotientStack
open _root_.WebsterWilliamson.Adic Extension.Sanity

variable (k : Type) [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

/-- The affine line, for the trivial group, has the complement `U` of the origin as an open part.
The constant sheaf `O` has no nonzero map to its extension by zero from `U`, but it has one to the
direct image. -/
theorem exists_affineLine : ∃ (S : QuotientStack k) (e : S.space ≅ forget (CommAlgCat.{0} k))
    (U : OpenPart S) (O : ModuleSystem S F E), (∀ A, Subsingleton (S.group.obj A)) ∧
      (∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
        x ∈ U.1 A ↔ IsUnit (e.hom.app (.of k A) x : A)) ∧
      O.obj = Weil.constantSystem S F (1 : Aut (localCohomology.ringModIdeals
        (localCohomology.idealPowersDiagram (.span {(ℓ : IntegerRing E)})))) ∧
      Subsingleton ((Plus.singleFunctor _ 0).obj O ⟶
        (extensionByZero F E U).obj ((Plus.singleFunctor _ 0).obj ((restriction F E U).obj O))) ∧
      Nontrivial ((Plus.singleFunctor _ 0).obj O ⟶
        (directImage F E U).obj ((Plus.singleFunctor _ 0).obj ((restriction F E U).obj O))) := by
  obtain ⟨f, hf⟩ := exists_hom_directImage_ne_zero k F E
  exact ⟨baseLine k, Iso.refl _, baseLine.punctured k, constantSheaf _ F E,
    fun _ ↦ inferInstanceAs (Subsingleton PUnit), fun _ _ _ _ ↦ Iff.rfl, rfl,
    subsingleton_hom_extensionByZero k F E, f, 0, hf⟩

end Supplements.WebsterWilliamson.Adic.Extension
