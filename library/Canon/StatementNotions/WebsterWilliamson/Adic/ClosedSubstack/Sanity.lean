import Canon.Algebra.Homology.DerivedCategory.SheafCohomology.Sanity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.AffineLine
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenStalks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Recollement
import Canon.StatementNotions.WebsterWilliamson.Adic.ClosedSubstack
import Canon.StatementNotions.WebsterWilliamson.Adic.Extension
import Canon.StatementNotions.WebsterWilliamson.Adic.Extension.Sanity

/-!
# Tests of the restrictions to a closed substack

Let `j` be the inclusion of an open substack, and `i` that of its closed complement.

* The functor `i^*` is left adjoint to `i_*`, and `i^!` is right adjoint to it. Both functors take a
  direct image `i_* K` back to `K`. The functor `i^*` kills `j_!`, and `i^!` kills `j_*`.
* A complex is put together from `j_! j^*` and `i_* i^*`, and from `i_* i^!` and `j_* j^*`.
* Outside the open substack, `i^*` has the stalks of the complex.
* The affine line has the complement of the origin as an open part. The constant sheaf has a nonzero
  restriction to the origin, which is its own complex of sections with support there. It has no maps
  to the sections of the constant sheaf with support at the origin.
-/

namespace WebsterWilliamson.Adic.ClosedSubstack.Sanity

open CategoryTheory Limits DerivedCategory Pretriangulated QuotientStack
open StatementNotions.WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U : OpenPart S)

/-- The restriction `i^*` is left adjoint to the direct image `i_*`. -/
theorem nonempty_closedRestriction_adjunction :
    Nonempty (closedRestriction F E U ⊣ (closedImage F E U).mapDerivedPlus) :=
  nonempty_kernelι_adjunction (restriction F E U)

/-- The sections `i^!` with support are right adjoint to the direct image `i_*`. -/
theorem nonempty_closedSupport_adjunction :
    Nonempty ((closedImage F E U).mapDerivedPlus ⊣ closedSupport F E U) :=
  nonempty_adjunction_kernelι (restriction F E U)

/-- The restriction `i^*` of a direct image `i_* K` is `K`. -/
theorem nonempty_closedRestriction_iso :
    Nonempty ((closedImage F E U).mapDerivedPlus ⋙ closedRestriction F E U ≅ 𝟭 _) :=
  nonempty_kernelι_leftAdjoint_iso (restriction F E U)

/-- The sections `i^!` of a direct image `i_* K` are `K`. -/
theorem nonempty_closedSupport_iso :
    Nonempty ((closedImage F E U).mapDerivedPlus ⋙ closedSupport F E U ≅ 𝟭 _) :=
  nonempty_kernelι_rightAdjoint_iso (restriction F E U)

variable {E U}

/-- The restriction `i^*` kills the extension by zero `j_!`. -/
theorem isZero_closedRestriction_extensionByZero
    (K : Plus (ModuleSystem (Weil.openSubstack U) F E)) :
    IsZero ((closedRestriction F E U).obj ((extensionByZero F E U).obj K)) :=
  isZero_kernelι_leftAdjoint (restriction F E U)
    ((Adjunction.ofIsRightAdjoint (restriction F E U)).derivedPlus.ofNatIsoRight
      (rightDerivedExactIso _)) K

/-- The sections `i^!` with support kill the derived direct image `j_*`. -/
theorem isZero_closedSupport_directImage (K : Plus (ModuleSystem (Weil.openSubstack U) F E)) :
    IsZero ((closedSupport F E U).obj ((directImage F E U).obj K)) :=
  isZero_kernelι_rightAdjoint (restriction F E U)
    (Adjunction.ofIsLeftAdjoint (restriction F E U)).derivedPlus K

variable {F} (U) (K : Plus (ModuleSystem S F E))

/-- The triangle of `j_! j^*` and `i_* i^*`. -/
theorem exists_triangle_closedRestriction :
    ∃ (f : (extensionByZero F E U).obj ((restriction F E U).mapDerivedPlus.obj K) ⟶ K)
      (g : K ⟶ (closedImage F E U).mapDerivedPlus.obj ((closedRestriction F E U).obj K)) (δ : _),
        Triangle.mk f g δ ∈ distTriang _ :=
  exists_triangle_leftAdjoint (restriction F E U) K

/-- The triangle of `i_* i^!` and `j_* j^*`. -/
theorem exists_triangle_closedSupport :
    ∃ (f : (closedImage F E U).mapDerivedPlus.obj ((closedSupport F E U).obj K) ⟶ K)
      (g : K ⟶ (directImage F E U).obj ((restriction F E U).mapDerivedPlus.obj K)) (δ : _),
        Triangle.mk f g δ ∈ distTriang _ :=
  exists_triangle_rightAdjoint (restriction F E U) K

section Stalks

variable {U} {P : GeometricPoint S F} (n : ℤ) (m : ℕᵒᵖ)

/-- At the points of the open substack, the restriction `i^*` has no stalks. -/
theorem isZero_stalk_closedRestriction (hP : P.point ∈ U.1 F) :
    IsZero ((adicStalk F E P.toPoint m).obj ((Plus.homologyFunctor _ n).obj
      ((closedImage F E U).mapDerivedPlus.obj ((closedRestriction F E U).obj K)))) :=
  (isZero_adicStalk_of_kernel hP (ObjectProperty.FullSubcategory.property _) m).of_iso
    ((adicStalk F E P.toPoint m).mapIso (((closedImage F E U).mapDerivedPlusHomologyIso n).app _))

/-- At the other points, the restriction `i^*` has the stalks of the complex. -/
theorem nonempty_stalk_closedRestriction_iso (hP : P.point ∉ U.1 F) :
    Nonempty ((adicStalk F E P.toPoint m).obj ((Plus.homologyFunctor _ n).obj
      ((closedImage F E U).mapDerivedPlus.obj ((closedRestriction F E U).obj K))) ≅
        (adicStalk F E P.toPoint m).obj ((Plus.homologyFunctor _ n).obj K)) := by
  let adj := Adjunction.ofIsRightAdjoint (restriction F E U)
  have := adj.left_adjoint_additive
  have := isIso_map_cokernel_π adj (adicStalk F E P.toPoint m)
    (isZero_adicStalk_leftAdjoint hP ((restriction F E U).obj ((Plus.homologyFunctor _ n).obj K)) m)
  exact ⟨(adicStalk F E P.toPoint m).mapIso (((closedImage F E U).mapDerivedPlusHomologyIso n).app _
    ≪≫ (closedImage F E U).mapIso (((closedImage F E U).leftAdjoint.mapDerivedPlusHomologyIso
      n).app K ≪≫ ((Adjunction.ofIsRightAdjoint (closedImage F E U)).leftAdjointUniq
        (complementAdjunction adj)).app _)) ≪≫
          (asIso ((adicStalk F E P.toPoint m).map ((cokernel.π adj.counit).app _))).symm⟩

end Stalks

section Line

variable (k F E)

/-- The restriction of the constant sheaf on the affine line to the origin is not zero. -/
theorem not_isZero_closedRestriction_line [FiniteDimensional ℚ_[ℓ] E] :
    ¬ IsZero ((closedRestriction F E (baseLine.punctured k)).obj
      ((Plus.singleFunctor _ 0).obj (constantSheaf (baseLine k) F E))) := fun h ↦
  not_isZero_closedRestriction (baseLine.geometricPoint_notMem k) <| (IsZero.iff_id_eq_zero _).2 <|
    (Plus.singleFunctor _ 0).map_injective
      ((h.of_iso ((singlePlusIso (closedImage F E _).leftAdjoint).app _).symm).eq_of_src _ _)

/-- The restriction of the constant sheaf on the affine line to the origin has nonzero sections with
support at the origin. -/
theorem not_isZero_closedSupport_line [FiniteDimensional ℚ_[ℓ] E] :
    ¬ IsZero ((closedSupport F E (baseLine.punctured k)).obj
      ((closedImage F E (baseLine.punctured k)).mapDerivedPlus.obj
        ((closedRestriction F E (baseLine.punctured k)).obj
          ((Plus.singleFunctor _ 0).obj (constantSheaf (baseLine k) F E))))) := fun h ↦
  (nonempty_closedSupport_iso F E (baseLine.punctured k)).elim fun e ↦
    not_isZero_closedRestriction_line k F E (h.of_iso (e.app _).symm)

/-- There are no maps from the restriction `i^*` of the constant sheaf on the affine line to the
origin to its sections `i^!` with support there. -/
theorem subsingleton_hom_closedSupport_line :
    Subsingleton ((closedRestriction F E (baseLine.punctured k)).obj
        ((Plus.singleFunctor _ 0).obj (constantSheaf (baseLine k) F E)) ⟶
      (closedSupport F E (baseLine.punctured k)).obj
        ((Plus.singleFunctor _ 0).obj (constantSheaf (baseLine k) F E))) := by
  obtain ⟨a⟩ := nonempty_closedSupport_adjunction F E (baseLine.punctured k)
  have := epi_unit_kernelι (L := restriction F E (baseLine.punctured k)) (constantSheaf _ F E)
  have := subsingleton_of_forall_eq 0 <| eq_zero_of_epi_unit
    (fun _ ↦ eq_zero_of_adicStalk (baseLine.nonempty_hom_scheme k F)
      (baseLine.geometricPoint k (1 : F)).toPoint)
    (.ofIsRightAdjoint (closedImage F E (baseLine.punctured k)))
    fun m ↦ isZero_adicStalk_of_kernel (baseLine.geometricPoint_mem k)
      (ObjectProperty.FullSubcategory.property _) m
  exact ((((singlePlusIso (closedImage F E _).leftAdjoint).app _).homFromEquiv.trans
    (a.homEquiv _ _).symm).trans (((singlePlusIso (closedImage F E _)).app _).homFromEquiv.trans
      (Functor.FullyFaithful.ofFullyFaithful (Plus.singleFunctor _ 0)).homEquiv.symm)).subsingleton

end Line

end

end WebsterWilliamson.Adic.ClosedSubstack.Sanity

namespace Supplements.WebsterWilliamson.Adic.ClosedSubstack

open CategoryTheory Limits DerivedCategory Pretriangulated _root_.WebsterWilliamson QuotientStack
open _root_.WebsterWilliamson.Adic ClosedSubstack.Sanity Extension.Sanity
open FurtherNotions.WebsterWilliamson (adicStalk)

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

section

variable {S : QuotientStack k} {U : OpenPart S}

/-- At the points of the closed substack, the restriction `i^* K` has the stalks of `K`. -/
theorem nonempty_stalk_iso {P : GeometricPoint S F} (hP : P.point ∉ U.1 F)
    (K : Plus (ModuleSystem S F E)) (n : ℤ) (m : ℕᵒᵖ) : Nonempty
      (P.toPoint.sheafFiber.obj (((Plus.homologyFunctor _ n).obj ((closedImage F E
        U).mapDerivedPlus.obj ((closedRestriction F E U).obj K))).obj.obj.a.obj m) ≅
          P.toPoint.sheafFiber.obj (((Plus.homologyFunctor _ n).obj K).obj.obj.a.obj m)) := by
  obtain ⟨f, g, δ, hT⟩ := exists_triangle_closedRestriction U K
  let T := adicStalk F E P.toPoint m
  let H := Plus.homologyFunctor (ModuleSystem S F E) n
  have h₀ : IsZero (T.obj (H.obj ((extensionByZero F E U).obj
      ((restriction F E U).mapDerivedPlus.obj K)))) := isZero_stalk_extensionByZero E n m hP _
  have h₁ : IsZero (T.obj (H.obj (((extensionByZero F E U).obj
      ((restriction F E U).mapDerivedPlus.obj K))⟦(1 : ℤ)⟧))) :=
    (isZero_stalk_extensionByZero E (n + 1) m hP _).of_iso (T.mapIso
      (((Plus.homologyFunctor _ 0).shiftIso 1 n (n + 1) (add_comm 1 n)).app _))
  have : Mono (T.map (H.map g)) :=
    ((H.map_distinguished_exact _ hT).map T).mono_g (h₀.eq_of_src _ _)
  have : Epi (T.map (H.map g)) :=
    ((H.map_distinguished_exact _ (rot_of_distTriang _ hT)).map T).epi_f (h₁.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (T.map (H.map g))
  exact ⟨(asIso (T.map (H.map g))).symm⟩

theorem nonempty_extension_iso {K : Plus (ModuleSystem (Weil.openSubstack U) F E)}
    (h : IsZero ((closedRestriction F E U).obj ((directImage F E U).obj K)) ∨
      IsZero ((closedSupport F E U).obj ((extensionByZero F E U).obj K))) :
    Nonempty ((extensionByZero F E U).obj K ≅ (directImage F E U).obj K) := by
  obtain h | h := h
  · obtain ⟨f, g, δ, hT⟩ := exists_triangle_closedRestriction U ((directImage F E U).obj K)
    obtain ⟨e⟩ := nonempty_directImage_restriction_iso F E U
    have := (Triangle.isZero₃_iff_isIso₁ _ hT).1 ((closedImage F E U).mapDerivedPlus.map_isZero h)
    exact ⟨(extensionByZero F E U).mapIso (e.symm.app K) ≪≫ @asIso _ _ _ _ f this⟩
  · obtain ⟨f, g, δ, hT⟩ := exists_triangle_closedSupport U ((extensionByZero F E U).obj K)
    obtain ⟨e⟩ := nonempty_extensionByZero_restriction_iso F E U
    have := (Triangle.isZero₁_iff_isIso₂ _ hT).1 ((closedImage F E U).mapDerivedPlus.map_isZero h)
    exact ⟨@asIso _ _ _ _ g this ≪≫ (directImage F E U).mapIso (e.app K)⟩

theorem isEmpty_iso {C : Type*} [Category* C] [HasZeroMorphisms C] {X Y Z : C}
    [Subsingleton (X ⟶ Y)] {f : X ⟶ Z} (hf : f ≠ 0) : IsEmpty (Y ≅ Z) :=
  ⟨fun i ↦ hf ((cancel_mono i.inv).1 (Subsingleton.elim _ _))⟩

end

variable (k F E) in
/-- Let `i` be the inclusion of the origin of the affine line, and `j` that of the complement. For
the constant sheaf `O`, the complexes `i^* j_* j^* O` and `i^! j_! j^* O` are not zero. -/
theorem exists_affineLine [FiniteDimensional ℚ_[ℓ] E] : ∃ (S : QuotientStack k)
    (e : S.space ≅ forget (CommAlgCat.{0} k)) (U : OpenPart S) (O : ModuleSystem S F E),
      (∀ A, Subsingleton (S.group.obj A)) ∧
      (∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
        x ∈ U.1 A ↔ IsUnit (e.hom.app (.of k A) x : A)) ∧
      O.obj = Weil.constantSystem S F (1 : Aut (localCohomology.ringModIdeals
        (localCohomology.idealPowersDiagram (.span {(ℓ : IntegerRing E)})))) ∧
      ¬ IsZero ((closedRestriction F E U).obj ((directImage F E U).obj
        ((Plus.singleFunctor _ 0).obj ((restriction F E U).obj O)))) ∧
      ¬ IsZero ((closedSupport F E U).obj ((extensionByZero F E U).obj
        ((Plus.singleFunctor _ 0).obj ((restriction F E U).obj O)))) := by
  obtain ⟨f, hf⟩ := exists_hom_directImage_ne_zero k F E
  have := subsingleton_hom_extensionByZero k F E
  exact ⟨baseLine k, Iso.refl _, baseLine.punctured k, constantSheaf _ F E,
    fun _ ↦ inferInstanceAs (Subsingleton PUnit), fun _ _ _ _ ↦ Iff.rfl, rfl,
    fun h ↦ (nonempty_extension_iso (.inl h)).elim (isEmpty_iso hf).false,
    fun h ↦ (nonempty_extension_iso (.inr h)).elim (isEmpty_iso hf).false⟩

end Supplements.WebsterWilliamson.Adic.ClosedSubstack
