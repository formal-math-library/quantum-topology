import Canon.Algebra.Homology.DerivedCategory.SheafCohomology.Sanity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedAdditive
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Purity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumParts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ClosedLine
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenStratum
import Canon.StatementNotions.WebsterWilliamson.ClosedPart

/-!
# Tests of the restrictions to the closed complement

Let `j` be the inclusion of an open substack, and `i` that of its closed complement.

* The functor `i^*` is left adjoint to `i_*`, and `i^!` is right adjoint to it. Both functors take a
  direct image `i_* K` back to `K`. The functor `i^*` kills `j_! j^*`, and `i^!` kills `j_* j^*`.
* A complex is put together from `j_! j^*` and `i_* i^*`, and from `i_* i^!` and `j_* j^*`.
* On the affine line, the restriction `i^*` of a constant sheaf to the origin has sections. No
  section of the constant sheaf has its support in the origin.
* For the open cell of a crossing of a closed braid, the complex `i^!` of the constant sheaf is the
  restriction `i^*` of the constant sheaf, twisted by `-1` and shifted by `-2`.
-/

namespace WebsterWilliamson.Weil.ClosedPart.Sanity

open CategoryTheory Limits DerivedCategory Pretriangulated QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

section Triangle

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y Z W : C} {f : X ⟶ Y} {g : Y ⟶ Z}
  {δ : Z ⟶ X⟦(1 : ℤ)⟧} (h : Triangle.mk f g δ ∈ distTriang C)

include h

theorem exists_triangle_of_iso_left (e : W ≅ X) :
    ∃ (f' : W ⟶ Y) (δ' : _), Triangle.mk f' g δ' ∈ distTriang C := by
  refine ⟨e.hom ≫ f, δ ≫ (shiftFunctor C (1 : ℤ)).map e.inv, isomorphic_distinguished _ h _
    (Triangle.isoMk _ _ e (.refl _) (.refl _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_)⟩
  have : (δ ≫ (shiftFunctor C (1 : ℤ)).map e.inv) ≫ (shiftFunctor C (1 : ℤ)).map e.hom =
      𝟙 Z ≫ δ := by
    simp [← CategoryTheory.Functor.map_comp]
  exact this

theorem exists_triangle_of_iso_right (e : W ≅ Z) :
    ∃ (g' : Y ⟶ W) (δ' : _), Triangle.mk f g' δ' ∈ distTriang C := by
  refine ⟨g ≫ e.inv, e.hom ≫ δ, isomorphic_distinguished _ h _
    (Triangle.isoMk _ _ (.refl _) (.refl _) e ((Category.comp_id _).trans (Category.id_comp _).symm)
      ?_ ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))⟩
  have : (g ≫ e.inv) ≫ e.hom = 𝟙 Y ≫ g := by simp
  exact this

end Triangle

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (U : OpenPart S)

/-- The restriction `i^*` of a sheaf is the quotient by the extension by zero from the open part. -/
def leftAdjointIso : (closedImage F R U).leftAdjoint ⋙ closedImage F R U ≅
    cokernel (Adjunction.ofIsRightAdjoint (restriction F U R)).counit :=
  Functor.isoWhiskerRight ((Adjunction.ofIsRightAdjoint (closedImage F R U)).leftAdjointUniq
    (complementAdjunction (.ofIsRightAdjoint (restriction F U R)))) (closedImage F R U)

/-- The sections `i^!` with support in the closed part are those that vanish on the open part. -/
def rightAdjointIso : (closedImage F R U).rightAdjoint ⋙ closedImage F R U ≅
    kernel (Adjunction.ofIsLeftAdjoint (restriction F U R)).unit :=
  Functor.isoWhiskerRight ((Adjunction.ofIsLeftAdjoint (closedImage F R U)).rightAdjointUniq
    (supportAdjunction (.ofIsLeftAdjoint (restriction F U R)))) (closedImage F R U)

instance : PreservesFiniteLimits (closedImage F R U).leftAdjoint := by
  have := (exact_cokernel_counit (.ofIsRightAdjoint (restriction F U R)) (.ofIsLeftAdjoint _)).1
  have := preservesFiniteLimits_of_natIso (leftAdjointIso F R U).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (closedImage F R U)

instance : PreservesFiniteColimits (closedImage F R U).leftAdjoint :=
  have := (Adjunction.ofIsRightAdjoint (closedImage F R U)).leftAdjoint_preservesColimits
  inferInstance

instance : PreservesFiniteLimits (kernel (Adjunction.ofIsLeftAdjoint (restriction F U R)).unit) :=
  have := (Adjunction.ofIsLeftAdjoint (closedImage F R U)).rightAdjoint_preservesLimits
  preservesFiniteLimits_of_natIso (rightAdjointIso F R U)

/-- The restriction `i^*` is left adjoint to the direct image `i_*`. -/
theorem nonempty_adjunction_false :
    Nonempty (closedPart F R U false ⊣ (closedImage F R U).mapDerivedPlus) :=
  ⟨((Adjunction.ofIsRightAdjoint (closedImage F R U)).derivedPlus.ofNatIsoLeft
    (rightDerivedExactIso _).symm).ofNatIsoRight (rightDerivedExactIso _)⟩

/-- The restriction `i^!` is right adjoint to the direct image `i_*`. -/
theorem nonempty_adjunction_true :
    Nonempty ((closedImage F R U).mapDerivedPlus ⊣ closedPart F R U true) :=
  ⟨(Adjunction.ofIsLeftAdjoint (closedImage F R U)).derivedPlus⟩

/-- Both restrictions of a direct image `i_* K` are `K`. -/
theorem nonempty_comp_iso (b : Bool) :
    Nonempty ((closedImage F R U).mapDerivedPlus ⋙ closedPart F R U b ≅ 𝟭 _) := by
  let ι := closedImage F R U
  let e : ι.mapDerivedPlus ⋙ closedPart F R U false ≅ 𝟭 _ :=
    Functor.isoWhiskerLeft _ (rightDerivedExactIso _) ≪≫ (Functor.mapDerivedPlusComp _ _).symm ≪≫
      NatIso.mapDerivedPlus (asIso (Adjunction.ofIsRightAdjoint ι).counit) ≪≫
        Functor.mapDerivedPlusId _
  cases b
  · exact ⟨e⟩
  · obtain ⟨a⟩ := nonempty_adjunction_false F R U
    obtain ⟨a'⟩ := nonempty_adjunction_true F R U
    exact ⟨((a'.comp a).ofNatIsoLeft e).rightAdjointUniq .id⟩

theorem nonempty_closedPart_false_comp_iso :
    Nonempty (closedPart F R U false ⋙ (closedImage F R U).mapDerivedPlus ≅ (cokernel
      (Adjunction.ofIsRightAdjoint (restriction F U R)).counit).rightDerivedFunctorPlus) := by
  have := (exact_cokernel_counit (.ofIsRightAdjoint (restriction F U R)) (.ofIsLeftAdjoint _)).1
  obtain ⟨e⟩ := nonempty_rightDerived_mapDerivedPlus_iso (T := 𝟭 _)
    (leftAdjointIso F R U ≪≫ (Functor.leftUnitor _).symm) fun _ _ ↦ ‹_›
  exact ⟨e ≪≫ Functor.isoWhiskerRight (Functor.mapDerivedPlusId _) _⟩

theorem nonempty_closedPart_true_comp_iso :
    Nonempty (closedPart F R U true ⋙ (closedImage F R U).mapDerivedPlus ≅
      (kernel (Adjunction.ofIsLeftAdjoint (restriction F U R)).unit).rightDerivedFunctorPlus) := by
  obtain ⟨e⟩ := nonempty_rightDerived_mapDerivedPlus_iso (T := 𝟭 _)
    (rightAdjointIso F R U ≪≫ (Functor.leftUnitor _).symm) fun _ _ ↦ ‹_›
  exact ⟨e ≪≫ Functor.isoWhiskerRight (Functor.mapDerivedPlusId _) _⟩

variable {F R} (K : Plus (WeilSystem S F R))

/-- The triangle of `j_! j^*` and `i_* i^*`. -/
theorem exists_triangle_false :
    ∃ (f : ((restriction F U R).mapDerivedPlus ⋙ extension F R U false).obj K ⟶ K)
      (g : K ⟶ (closedPart F R U false ⋙ (closedImage F R U).mapDerivedPlus).obj K) (δ : _),
        Triangle.mk f g δ ∈ distTriang _ := by
  obtain ⟨e⟩ := nonempty_extension_false_iso F R U
  obtain ⟨e'⟩ := nonempty_closedPart_false_comp_iso F R U
  obtain ⟨δ, hδ⟩ := (isLocalisation_extension (.ofIsRightAdjoint (restriction F U R))
    (.ofIsLeftAdjoint _)).1 K
  obtain ⟨f, _, h⟩ := exists_triangle_of_iso_left hδ (e.app K)
  exact ⟨f, exists_triangle_of_iso_right h (e'.app K)⟩

/-- The triangle of `i_* i^!` and `j_* j^*`. -/
theorem exists_triangle_true :
    ∃ (f : (closedPart F R U true ⋙ (closedImage F R U).mapDerivedPlus).obj K ⟶ K)
      (g : K ⟶ ((restriction F U R).mapDerivedPlus ⋙ extension F R U true).obj K) (δ : _),
        Triangle.mk f g δ ∈ distTriang _ := by
  obtain ⟨e⟩ := nonempty_extension_true_iso F R U
  obtain ⟨e'⟩ := nonempty_closedPart_true_comp_iso F R U
  obtain ⟨δ, hδ⟩ := (isLocalisation_directImage (.ofIsRightAdjoint (restriction F U R))
    (.ofIsLeftAdjoint _)).1 K
  obtain ⟨f, _, h⟩ := exists_triangle_of_iso_left hδ (e'.app K)
  exact ⟨f, exists_triangle_of_iso_right h (e.app K)⟩

/-- The functor `i^*` kills `j_!`, and `i^!` kills `j_*`. -/
theorem isZero_closedPart_extension (b : Bool) (K : Plus (WeilSystem (openSubstack U) F R)) :
    IsZero ((closedPart F R U b).obj ((extension F R U b).obj K)) :=
  Weil.isZero_closedPart_extension U b K

section Line

variable {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) (m : ℕ)

/-- The restriction `i^*` of a constant sheaf on the affine line to the origin has sections. -/
theorem nontrivial_sections_closedPart_false [Nontrivial (M.obj (.op m))] :
    Nontrivial ((sections (OpenLine.line k) m).obj ((Plus.homologyFunctor _ 0).obj
      ((closedPart k R (baseLine.coordinate k).openPart false ⋙
        (closedImage k R _).mapDerivedPlus).obj
        ((Plus.singleFunctor _ 0).obj (constantSystem (baseLine k) k θ))))) := by
  let G := OpenLine.originPart k R
  have := (exact_cokernel_counit (.ofIsRightAdjoint (OpenLine.restriction k R))
    (.ofIsLeftAdjoint _)).1
  obtain ⟨e⟩ := nonempty_closedPart_false_comp_iso k R (baseLine.coordinate k).openPart
  obtain ⟨e'⟩ := G.nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso
    (constantSystem (baseLine k) k θ)
  obtain ⟨e''⟩ := OpenLine.nonempty_hom_equiv (m := m) (G.obj (constantSystem (baseLine k) k θ))
  have := OpenLine.nontrivial_origin_hom k θ m
  exact (((sections (OpenLine.line k) m).mapIso ((Plus.homologyFunctor _ 0).mapIso (e.app _) ≪≫
    e')).toLinearEquiv.toEquiv.trans e''.symm).nontrivial

/-- No section of a constant sheaf on the affine line has its support in the origin. -/
theorem subsingleton_sections_closedPart_true :
    Subsingleton ((sections (OpenLine.line k) m).obj ((Plus.homologyFunctor _ 0).obj
      ((closedPart k R (baseLine.coordinate k).openPart true ⋙
        (closedImage k R _).mapDerivedPlus).obj
        ((Plus.singleFunctor _ 0).obj (constantSystem (baseLine k) k θ))))) := by
  let L := OpenLine.restriction k R
  let G := kernel (Adjunction.ofIsLeftAdjoint L).unit
  obtain ⟨e⟩ := nonempty_closedPart_true_comp_iso k R (baseLine.coordinate k).openPart
  obtain ⟨e'⟩ := G.nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso
    (constantSystem (baseLine k) k θ)
  obtain ⟨e''⟩ := OpenLine.nonempty_hom_equiv (m := m) (G.obj (constantSystem (baseLine k) k θ))
  have := OpenLine.subsingleton_origin_hom k θ m
  exact ((((sections (OpenLine.line k) m).mapIso ((Plus.homologyFunctor _ 0).mapIso (e.app _) ≪≫
    e')).toLinearEquiv.toEquiv.trans e''.symm).trans
      (closedHomEquiv (.ofIsRightAdjoint L) (.ofIsLeftAdjoint L) _ _).symm).subsingleton

end Line

section Purity

variable (F) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]

variable (S) in
/-- The Tate twists of the constant `ℓ`-adic sheaf: the geometric Frobenius automorphism acts by
`q ^ (-b)`. -/
abbrev tateSheaf (b : ℤ) : WeilSystem S F ℤ_[ℓ] :=
  constantSystem S F (scalarAut (localCohomology.ringModIdeals
    (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : ℤ_[ℓ])})))
      ((isUnit_natCard k ℓ).unit ^ (-b)))

variable {F} in
theorem nonempty_closedImage_tateSheaf_iso (b : Bool) (n : ℤ) : Nonempty
    ((closedPart F ℤ_[ℓ] U b ⋙ (closedImage F ℤ_[ℓ] U).mapDerivedPlus).obj
        ((Plus.singleFunctor _ 0).obj (tateSheaf S F ℓ n)) ≅
      (toSystem S F ℤ_[ℓ]).mapDerivedPlus.obj ((Charts.closedPart F ℤ_[ℓ] U b).obj
        ((Plus.singleFunctor _ 0).obj (Charts.constantSheaf F ℓ ∅ n)))) := by
  obtain ⟨e⟩ := nonempty_closedPart_toSystem_iso F ℤ_[ℓ] U b
  exact ⟨(e.app _ ≪≫ (closedPart F ℤ_[ℓ] U b ⋙ (closedImage F ℤ_[ℓ] U).mapDerivedPlus).mapIso
    ((singlePlusIso _).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso (toSystemConstantIso _))).symm⟩

theorem nonempty_constantSheaf_iso [IsAlgClosed F] {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (a : Fin w.length) (b : ℤ) : Nonempty
      ((Charts.closedPart F ℤ_[ℓ] (braidStack.openCell w k a) true).obj
        ((Plus.singleFunctor _ 0).obj (Charts.constantSheaf F ℓ ∅ b)) ≅
      ((Charts.closedPart F ℤ_[ℓ] (braidStack.openCell w k a) false).obj
        ((Plus.singleFunctor _ 0).obj
          (Charts.constantSheaf F ℓ ∅ (b - 1))))⟦(-2 : ℤ)⟧) := by
  have h₀ : braidStack.letter w k '' ((∅ : Finset (Fin w.length)) : Set _) = ∅ := by simp
  have h (p : Chart (braidStack w k) F) :=
    braidStack.isSmoothCoordinate_letter p ∅ (Finset.notMem_empty a)
  rw [h₀] at h
  obtain ⟨e, -⟩ := exists_support_constantSheaf_iso F (braidStack.letter w k a) ℓ b
  exact ⟨e ∅ h ≪≫ (shiftFunctor _ _).mapIso
    (QuotientStack.nonempty_closedPart_iso _ _ _ _).some.symm⟩

/-- For the open cell of a crossing of a closed braid, the complex `i^!` of a constant sheaf is the
restriction `i^*` of the sheaf, twisted by `-1` and shifted by `-2`. -/
theorem nonempty_purity_iso [IsAlgClosed F] {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (a : Fin w.length) (b : ℤ) :
    Nonempty ((closedPart F ℤ_[ℓ] (braidStack.openCell w k a) true).obj
        ((Plus.singleFunctor _ 0).obj (tateSheaf _ F ℓ b)) ≅
      ((closedPart F ℤ_[ℓ] (braidStack.openCell w k a) false).obj
        ((Plus.singleFunctor _ 0).obj (tateSheaf _ F ℓ (b - 1))))⟦(-2 : ℤ)⟧) := by
  let U := braidStack.openCell w k a
  let Φ := (toSystem (braidStack w k) F ℤ_[ℓ]).mapDerivedPlus
  obtain ⟨e₁⟩ := nonempty_closedImage_tateSheaf_iso (F := F) U ℓ true b
  obtain ⟨e₂⟩ := nonempty_closedImage_tateSheaf_iso (F := F) U ℓ false (b - 1)
  obtain ⟨e₃⟩ := nonempty_constantSheaf_iso (k := k) F ℓ w a b
  obtain ⟨e₄⟩ := nonempty_comp_iso F ℤ_[ℓ] U false
  let _ := (closedImage F ℤ_[ℓ] U).leftAdjoint.rightDerivedPlusCommShift
  exact ⟨(e₄.app _).symm ≪≫ (closedPart F ℤ_[ℓ] U false).mapIso (e₁ ≪≫ Φ.mapIso e₃ ≪≫
    (Φ.commShiftIso (-2 : ℤ)).app _ ≪≫ (shiftFunctor _ _).mapIso e₂.symm) ≪≫
      ((closedImage F ℤ_[ℓ] U).leftAdjoint.rightDerivedFunctorPlus.commShiftIso (-2 : ℤ)).app _ ≪≫
        (shiftFunctor _ _).mapIso (e₄.app _)⟩

end Purity

end

end WebsterWilliamson.Weil.ClosedPart.Sanity
