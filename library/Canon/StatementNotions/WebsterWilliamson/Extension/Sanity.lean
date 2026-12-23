import Canon.Algebra.Homology.DerivedCategory.SheafCohomology.Sanity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Extension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenLine
import Canon.StatementNotions.WebsterWilliamson.Restriction.Sanity

/-!
# Tests of the extensions from an open substack

* The extension by zero is left adjoint to the restriction, and the derived direct image is right
  adjoint to it. Both extensions of a complex restrict to the complex, so they are full and
  faithful. Both are equivalences if the open substack is everything. A complex that vanishes on the
  open substack has no maps from an extension by zero, and none to a derived direct image.
* The extension by zero of a sheaf is a sheaf. The sections of the direct image are those on the
  open part.
* The affine line has the multiplicative group as the open substack where the coordinate is
  invertible. The extension by zero of a constant sheaf on it has no sections on the affine line,
  but its direct image has some.
-/

namespace WebsterWilliamson.Weil.Extension.Sanity

open CategoryTheory Limits DerivedCategory QuotientStack Restriction.Sanity
open StatementNotions.WebsterWilliamson

noncomputable section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (U : OpenPart S)

/-- The extension by zero is left adjoint to the restriction. -/
theorem nonempty_adjunction_false :
    Nonempty (extension F R U false ⊣ (restriction F U R).mapDerivedPlus) :=
  ⟨(Adjunction.ofIsRightAdjoint (restriction F U R)).derivedPlus.ofNatIsoRight
    (rightDerivedExactIso _)⟩

/-- The derived direct image is right adjoint to the restriction. -/
theorem nonempty_adjunction_true :
    Nonempty ((restriction F U R).mapDerivedPlus ⊣ extension F R U true) :=
  ⟨(Adjunction.ofIsLeftAdjoint (restriction F U R)).derivedPlus⟩

/-- Both extensions of a complex restrict to the complex. -/
theorem nonempty_comp_restriction_iso (b : Bool) :
    Nonempty (extension F R U b ⋙ (restriction F U R).mapDerivedPlus ≅ 𝟭 _) :=
  nonempty_extension_restriction_iso F R U b

/-- Both extensions are full and faithful. -/
theorem nonempty_fullyFaithful (b : Bool) : Nonempty (extension F R U b).FullyFaithful := by
  obtain ⟨e⟩ := nonempty_comp_restriction_iso F R U b
  obtain ⟨a⟩ := nonempty_adjunction_false F R U
  obtain ⟨a'⟩ := nonempty_adjunction_true F R U
  cases b
  exacts [⟨a.fullyFaithfulLOfCompIsoId e⟩, ⟨a'.fullyFaithfulROfCompIsoId e⟩]

variable {F U} in
/-- If the open substack is everything, then the extensions are equivalences. -/
theorem isEquivalence_extension (hU : ∀ p : LisseEtale S F, p.point ∈ U.1 p.ring) (b : Bool) :
    (extension F R U b).IsEquivalence := by
  have := isEquivalence_restriction (R := R) hU
  obtain ⟨a⟩ := nonempty_adjunction_false F R U
  obtain ⟨a'⟩ := nonempty_adjunction_true F R U
  cases b
  exacts [a.isEquivalence_left_of_isEquivalence_right, a'.isEquivalence_right_of_isEquivalence_left]

/-- The extension by zero of a sheaf is a sheaf. -/
theorem nonempty_extension_false_iso (V : WeilSystem (openSubstack U) F R) :
    Nonempty ((extension F R U false).obj ((Plus.singleFunctor _ 0).obj V) ≅
      (Plus.singleFunctor _ 0).obj ((restriction F U R).leftAdjoint.obj V)) :=
  ⟨(singlePlusIso _).app V⟩

variable {F R U}

/-- If a complex vanishes on the open substack, then it has no maps from an extension by zero, and
none to a derived direct image. -/
theorem eq_zero_of_isZero_restriction {K : Plus (WeilSystem S F R)}
    (hK : IsZero ((restriction F U R).mapDerivedPlus.obj K))
    (L : Plus (WeilSystem (openSubstack U) F R)) :
    (∀ f : (extension F R U false).obj L ⟶ K, f = 0) ∧
      ∀ f : K ⟶ (extension F R U true).obj L, f = 0 := by
  obtain ⟨a⟩ := nonempty_adjunction_false F R U
  obtain ⟨a'⟩ := nonempty_adjunction_true F R U
  exact ⟨fun f ↦ (a.homEquiv _ _).injective (hK.eq_of_tgt _ _),
    fun f ↦ (a'.homEquiv _ _).symm.injective (hK.eq_of_src _ _)⟩

/-- The derived direct image of a sheaf has in degree zero the direct image of the sheaf. -/
theorem nonempty_homology_extension_true_iso (V : WeilSystem (openSubstack U) F R) :
    Nonempty ((Plus.homologyFunctor _ 0).obj ((extension F R U true).obj
      ((Plus.singleFunctor _ 0).obj V)) ≅ (restriction F U R).rightAdjoint.obj V) := by
  have := (Adjunction.ofIsLeftAdjoint (restriction F U R)).rightAdjoint_preservesLimits
  exact (restriction F U
    R).rightAdjoint.nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso V

/-- The direct image of a sheaf has in degree zero the sections of the sheaf on the open part of a
scheme where a function is invertible. -/
theorem nonempty_sections_extension_true_iso (c : SemiInvariant S) (V : WeilSystem S F R)
    (p : LisseEtale S F) (m : ℕ) :
    Nonempty ((sections p m).obj
      ((Plus.homologyFunctor _ 0).obj ((extension F R c.openPart true).obj
      ((Plus.singleFunctor _ 0).obj ((restriction F c.openPart R).obj V)))) ≅
        (sections (p.away c) m).obj V) := by
  obtain ⟨e⟩ := nonempty_homology_extension_true_iso ((restriction F c.openPart R).obj V)
  obtain ⟨e'⟩ := nonempty_sections_directImage_iso c V p m
  exact ⟨(sections p m).mapIso e ≪≫ e'⟩

section Line

variable {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) (m : ℕ)

variable (k) in
/-- The affine line without the origin. -/
abbrev puncturedLine : OpenPart (baseLine k) := (baseLine.coordinate k).openPart

omit [Fintype k] in
/-- The coordinate of the affine line is invertible on the multiplicative group. -/
theorem nonempty_openSubstack_coordinate_equiv (A : Type) [CommRing A] [Algebra k A] :
    Nonempty ((openSubstack (puncturedLine k)).Points A ≃ Aˣ) :=
  ⟨⟨fun x ↦ IsUnit.unit x.2, fun x ↦ ⟨x.1, x.isUnit⟩, fun _ ↦ rfl, fun _ ↦ Units.ext rfl⟩⟩

/-- The extension by zero of a constant sheaf has no sections on the affine line. -/
theorem subsingleton_sections_extension_false : Subsingleton ((sections (OpenLine.line k) m).obj
    ((Plus.homologyFunctor _ 0).obj ((extension k R (puncturedLine k) false).obj
      ((Plus.singleFunctor _ 0).obj (constantSystem _ k θ))))) := by
  let j := restriction k (puncturedLine k) R
  let V := constantSystem (openSubstack (puncturedLine k)) k θ
  obtain ⟨e⟩ := nonempty_constantSystem_iso (F := k) (puncturedLine k) θ
  obtain ⟨e'⟩ :=
    j.leftAdjoint.nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso V
  let i := (Plus.homologyFunctor _ 0).mapIso ((rightDerivedExactIso j.leftAdjoint).symm.app _) ≪≫
    e' ≪≫ j.leftAdjoint.mapIso e.symm
  obtain ⟨f⟩ := OpenLine.nonempty_hom_equiv (m := m) ((Plus.homologyFunctor _ 0).obj
    ((extension k R (puncturedLine k) false).obj ((Plus.singleFunctor _ 0).obj V)))
  have : Subsingleton (OpenLine.freeSystem k R m ⟶
      j.leftAdjoint.obj (j.obj (constantSystem (baseLine k) k θ))) :=
    subsingleton_of_forall_eq 0 OpenLine.eq_zero_of_hom
  exact (f.symm.trans i.homToEquiv).subsingleton

/-- The direct image of a constant sheaf has sections on the affine line. -/
theorem nontrivial_sections_extension_true [Nontrivial (M.obj (.op m))] :
    Nontrivial ((sections (OpenLine.line k) m).obj ((Plus.homologyFunctor _ 0).obj
      ((extension k R (puncturedLine k) true).obj
        ((Plus.singleFunctor _ 0).obj (constantSystem _ k θ))))) := by
  let j := restriction k (puncturedLine k) R
  let V := constantSystem (openSubstack (puncturedLine k)) k θ
  obtain ⟨e⟩ := nonempty_constantSystem_iso (F := k) (puncturedLine k) θ
  obtain ⟨e'⟩ := nonempty_homology_extension_true_iso V
  obtain ⟨f⟩ := OpenLine.nonempty_hom_equiv (m := m) ((Plus.homologyFunctor _ 0).obj
    ((extension k R (puncturedLine k) true).obj ((Plus.singleFunctor _ 0).obj V)))
  have := OpenLine.nontrivial_hom (k := k) (θ := θ) (m := m)
  exact ((f.symm.trans (e' ≪≫ j.rightAdjoint.mapIso e.symm).homToEquiv).trans
    ((Adjunction.ofIsLeftAdjoint j).homEquiv _ _).symm).nontrivial

end Line

end

end WebsterWilliamson.Weil.Extension.Sanity
