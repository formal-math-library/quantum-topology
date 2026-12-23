import Canon.Lemmas.StatementNotions.WebsterWilliamson.FilteredComplexes
import Canon.StatementNotions.WebsterWilliamson.FilteredObject

/-!
# Tests of the spectral sequence of a filtered object

* The first page consists of the values on the graded pieces, and the second page is the homology of
  the values on the chromatographic complex.
* The chromatographic complex consists of the shifted graded pieces and their boundary maps. Every
  map in a derived category is the chromatographic complex of a filtration with two pieces.
* An object with only one graded piece has only one column. A filtered complex of injective objects
  gives the usual spectral sequence.
-/

namespace WebsterWilliamson.FilteredObjectSanity

open CategoryTheory Limits Pretriangulated SpectralObject Supplements.WebsterWilliamson

noncomputable section

section Triangulated

variable {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A]

section Filtration

variable (W : Triangulated.SpectralObject C EInt)
  (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
    ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) (H : C ⥤ A) [H.IsHomological]

/-- **The first page** consists of the values on the graded pieces. -/
theorem nonempty_page_one_iso (p q : ℤ) :
    Nonempty (((filtrationSpectralSequence W hW H).1.page 1).X (p, q) ≅
      H.obj ((W.graded (-p))⟦p + q⟧)) :=
  SpectralObject.nonempty_page_one_iso W H p q

/-- **The chromatographic complex** consists of the shifted graded pieces. -/
theorem nonempty_chromatographicComplex_iso (p : ℤ) :
    Nonempty ((chromatographicComplex W).X p ≅ (W.graded (-p))⟦p⟧) := by
  have h {i : ℤ} (hi : i = -p - 1) (h : (i : EInt) ≤ (-p : ℤ)) :
      Nonempty (W.quotient h ≅ W.graded (-p)) := by
    subst hi
    exact ⟨Iso.refl _⟩
  exact (h (by lia) (antitone_coe_neg (lt_add_one p).le)).map (shiftFunctor C p).mapIso

/-- The differentials of the chromatographic complex are the boundary maps of the triangles
`W (-p - 1) / W (-p - 2) → W (-p) / W (-p - 2) → W (-p) / W (-p - 1) →`. -/
theorem chromatographicComplex_d (p : ℤ) (h : ((-(p + 1 + 1) : ℤ) : EInt) ≤ (-(p + 1) : ℤ))
    (h' : ((-(p + 1) : ℤ) : EInt) ≤ (-p : ℤ)) : (chromatographicComplex W).d p (p + 1) =
      (W.triangle (homOfLE h) (homOfLE h')).mor₃⟦p⟧' ≫
        (shiftFunctorAdd' C 1 p (p + 1) (add_comm 1 p)).inv.app _ := by
  dsimp only [chromatographicComplex, gradedComplex]
  exact CochainComplex.of_d ..

/-- **The second page** is the homology of the values of the functor on the chromatographic
complex. -/
theorem nonempty_page_two_iso (p q : ℤ) :
    Nonempty (((filtrationSpectralSequence W hW H).1.page 2).X (p, q) ≅
      (((shiftFunctor C q ⋙ H).mapHomologicalComplex _).obj
        (chromatographicComplex W)).homology p) :=
  let _ := Functor.ShiftSequence.tautological H ℤ
  ⟨secondPageIso W H p q⟩

/-- **Convergence.** For a finite filtration of `K`, the spectral sequence converges to the
cohomology of `K`. -/
theorem convergesTo {K : C} (e : W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ K) :
    ConvergesTo (filtrationSpectralSequence W hW H).1 fun n ↦ H.obj (K⟦n⟧) :=
  (filtrationSpectralSequence W hW H).2.2.of_iso fun n ↦ ⟨H.mapIso ((shiftFunctor C n).mapIso e)⟩

/-- The spectral sequence of a filtration in the indices of Lurie, *Higher Algebra*, 1.2.2.6. -/
theorem nonempty_page_iso_spectralSequence (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) :
    letI := Functor.ShiftSequence.tautological H ℤ
    Nonempty (((filtrationSpectralSequence W hW H).1.page r).X (p, q) ≅
      (((W.precomp WithBotTop.coe_monotone.functor).spectralSequence H).page r).X (-p, -q)) := by
  let := Functor.ShiftSequence.tautological H ℤ
  let W' := W.precomp WithBotTop.coe_monotone.functor
  obtain ⟨e⟩ := nonempty_E_precomp_iso W WithBotTop.coe_monotone.functor H
    (homOfLE (show -p - r ≤ -p - 1 by lia)) (homOfLE (show -p - 1 ≤ -p by lia))
    (homOfLE (show -p ≤ -p + r - 1 by lia)) (p + q - 1) (p + q) (p + q + 1) (by lia) rfl
  exact ⟨(W.mapHomologicalFunctor H).spectralSequencePageXIso Abelian.SpectralObject.coreE₁ r hr
    (p, q) _ _ _ _ rfl rfl rfl rfl (p + q - 1) (p + q) (p + q + 1) rfl ≪≫ e.symm ≪≫
      ((W'.mapHomologicalFunctor H).spectralSequencePageXIso
        Abelian.SpectralObject.coreE₁Homological r hr (-p, -q) _ _ _ _ rfl rfl rfl rfl (p + q - 1)
          (p + q) (p + q + 1) (by dsimp [Abelian.SpectralObject.coreE₁Homological]; lia)).symm⟩

end Filtration

/-- Every object has a filtration whose spectral sequence has only one column, in a given position.
On all pages the column is the cohomology of the object. -/
theorem exists_page_iso (H : C ⥤ A) [H.IsHomological] (K : C) (p : ℤ) :
    ∃ (W : Triangulated.SpectralObject C EInt) (hW : _),
      Nonempty (W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ K) ∧ ∀ (r : ℤ) (hr : 1 ≤ r),
        (∀ p' ≠ p, ∀ q, IsZero (((filtrationSpectralSequence W hW H).1.page r).X (p', q))) ∧ ∀ q,
        Nonempty (((filtrationSpectralSequence W hW H).1.page r).X (p, q) ≅ H.obj (K⟦p + q⟧)) := by
  obtain ⟨W, hK, hW, ⟨e⟩, h⟩ := exists_single K (-p)
  refine ⟨W, hW, hK, fun r hr ↦ ?_⟩
  have h₁ : ∀ p' ≠ p, ∀ q, IsZero (((filtrationSpectralSequence W hW H).1.page 1).X (p', q)) :=
    fun p' hp' q ↦ (H.map_isZero ((shiftFunctor C (p' + q)).map_isZero (h (-p') (by lia)))).of_iso
      (nonempty_page_one_iso W hW H p' q).some
  obtain ⟨h₂, h₃⟩ := nonempty_page_iso_of_isZero _ h₁ r hr
  exact ⟨h₂, fun q ↦ ⟨(h₃ q).some ≪≫ (nonempty_page_one_iso W hW H p q).some ≪≫
    H.mapIso ((shiftFunctor C (p + q)).mapIso e)⟩⟩

/-- **An example with two columns.** Let `K → X → Y →` be a distinguished triangle in a derived
category. Then `K` has a finite filtration whose chromatographic complex is the map `f : X ⟶ Y`. So
the values `H ^ q f` are the differentials of the first page. -/
theorem exists_chromatographicComplex_iso_double {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] {K X Y : DerivedCategory B} {i : K ⟶ X} {f : X ⟶ Y}
    {δ : Y ⟶ K⟦(1 : ℤ)⟧} (h : Triangle.mk i f δ ∈ distTriang _) :
    ∃ W : Triangulated.SpectralObject (DerivedCategory B) EInt,
      Nonempty (W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ K) ∧
      (∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
        ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) ∧
      Nonempty (chromatographicComplex W ≅
        HomologicalComplex.double f (c := .up ℤ) (i₀ := 0) (i₁ := 1) (zero_add 1)) := by
  have h₀₁ : (ComplexShape.up ℤ).Rel 0 1 := zero_add 1
  let M := HomologicalComplex.double f h₀₁
  let e₀ : M.X 0 ≅ X := HomologicalComplex.doubleXIso₀ f h₀₁
  let e₁ : M.X 1 ≅ Y := HomologicalComplex.doubleXIso₁ f h₀₁ zero_ne_one
  have hd : M.d 0 1 = e₀.hom ≫ f ≫ e₁.inv := HomologicalComplex.double_d f h₀₁ zero_ne_one
  have hT : Triangle.mk (i ≫ e₀.inv) (M.d 0 1) (e₁.hom ≫ δ) ∈ distTriang _ :=
    isomorphic_distinguished _ h _ (Triangle.isoMk _ _ (Iso.refl _) e₀ e₁
      (show (i ≫ e₀.inv) ≫ e₀.hom = 𝟙 K ≫ i by simp)
      (show M.d 0 1 ≫ e₁.hom = e₀.hom ≫ f by simp [hd])
      (show (e₁.hom ≫ δ) ≫ (𝟙 K)⟦(1 : ℤ)⟧' = e₁.hom ≫ δ by simp))
  exact (hasFiltrations_derivedCategory B).exists_spectralObject (isGradedComplex_of_distTriang
    (fun p ↦ HomologicalComplex.isZero_double_X f h₀₁ p) hT)

end Triangulated

section Complexes

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] (T : A ⥤ B) [T.Additive]
  (K : EInt ⥤ CochainComplex A ℤ) (hK : ∀ {i j : EInt} (f : i ⟶ j), Mono (K.map f))
  [∀ i n, Injective ((K.obj i).X n)] {a b : ℤ} (ha : IsZero (K.obj a))
  (hb : IsIso (K.map (homOfLE (le_top : (b : EInt) ≤ ⊤))))

include hK ha hb in
omit [∀ i n, Injective ((K.obj i).X n)] in
/-- A finite filtration of a complex by subcomplexes. -/
theorem isFinite_precomp :
    ∃ a b : ℤ, (∀ i ≤ a, IsZero (((HomotopyCategory.spectralObjectMappingCone A).precomp K).quotient
        (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (((HomotopyCategory.spectralObjectMappingCone A).precomp K).quotient
        (le_top : (i : EInt) ≤ ⊤)) := by
  have h {i j : EInt} (hij : i ≤ j) (_ : IsIso (K.map (homOfLE hij))) :
      IsZero (((HomotopyCategory.spectralObjectMappingCone A).precomp K).quotient hij) :=
    (Triangle.isZero₃_of_isIso₁ _ (HomotopyCategory.mappingCone_triangleh_distinguished
      (K.map (homOfLE hij))) (inferInstanceAs (IsIso ((HomotopyCategory.quotient _ _).map
        (K.map (homOfLE hij)))))).of_iso ((HomotopyCategory.spectralObjectMappingCone A).ω₁.mapIso
          (K.mapComposableArrowsObjMk₁Iso _))
  have h₀ {i : EInt} (hi : i ≤ a) : IsZero (K.obj i) :=
    have := hK (homOfLE hi)
    ha.of_mono (K.map (homOfLE hi))
  refine ⟨a, b, fun i hi ↦ h _ ((h₀ bot_le).isIso (h₀ (WithBotTop.coe_le_coe.2 hi)) _),
    fun i hi ↦ h _ ?_⟩
  have := hK (homOfLE (le_top : (i : EInt) ≤ ⊤))
  have : Epi (K.map (homOfLE (le_top : (i : EInt) ≤ ⊤))) :=
    epi_of_epi_fac (K.map_comp (homOfLE (WithBotTop.coe_le_coe.2 hi)) (homOfLE le_top)).symm
  exact isIso_of_mono_of_epi _

include hK ha hb in
/-- **Filtered complexes.** Let `K` be a complex of injective objects with a finite filtration by
subcomplexes of injective objects, and `T` an additive functor. The first page consists of the
cohomology of the graded pieces after `T`, and the spectral sequence converges to that of `K`. For
bounded below complexes these are the values of the derived functor of `T`. -/
theorem exists_filtrationSpectralSequence :
    ∃ hW, (∀ p q, Nonempty (((filtrationSpectralSequence
        ((HomotopyCategory.spectralObjectMappingCone A).precomp K) hW
        (T.mapHomotopyCategory _ ⋙ HomotopyCategory.homologyFunctor B _ 0)).1.page 1).X (p, q) ≅
      ((T.mapHomologicalComplex _).obj (cokernel (K.map
        (homOfLE (WithBotTop.coe_le_coe.2 (sub_one_lt (-p)).le))))).homology (p + q))) ∧
      ConvergesTo (filtrationSpectralSequence
        ((HomotopyCategory.spectralObjectMappingCone A).precomp K) hW
        (T.mapHomotopyCategory _ ⋙ HomotopyCategory.homologyFunctor B _ 0)).1
          fun n ↦ ((T.mapHomologicalComplex _).obj (K.obj ⊤)).homology n := by
  refine ⟨isFinite_precomp K hK ha hb, fun p q ↦ ?_, ?_⟩
  · obtain ⟨e₁⟩ := nonempty_page_one_iso ((HomotopyCategory.spectralObjectMappingCone A).precomp K)
      (isFinite_precomp K hK ha hb)
      (T.mapHomotopyCategory _ ⋙ HomotopyCategory.homologyFunctor B _ 0) p q
    obtain ⟨e₂⟩ := nonempty_graded_precomp_iso K (-p)
    have := hK (homOfLE (WithBotTop.coe_le_coe.2 (sub_one_lt (-p)).le))
    obtain ⟨e₃⟩ := nonempty_mappingCone_iso T
      (K.map (homOfLE (WithBotTop.coe_le_coe.2 (sub_one_lt (-p)).le))) (p + q)
    exact ⟨e₁ ≪≫ (T.mapHomotopyCategory _ ⋙ HomotopyCategory.homologyFunctor B _ 0).mapIso
      ((shiftFunctor _ (p + q)).mapIso e₂) ≪≫ e₃⟩
  · refine (filtrationSpectralSequence _ (isFinite_precomp K hK ha hb) _).2.2.of_iso fun n ↦ ?_
    have h₀ : K.map (homOfLE (bot_le : ⊥ ≤ (⊤ : EInt))) = 0 :=
      have := hK (homOfLE (bot_le : ⊥ ≤ (a : EInt)))
      (ha.of_mono (K.map (homOfLE (bot_le : ⊥ ≤ (a : EInt))))).eq_of_src _ _
    have := hK (homOfLE (bot_le : ⊥ ≤ (⊤ : EInt)))
    obtain ⟨e⟩ := nonempty_mappingCone_iso T (K.map (homOfLE (bot_le : ⊥ ≤ (⊤ : EInt)))) n
    exact ⟨(T.mapHomotopyCategory _ ⋙ HomotopyCategory.homologyFunctor B _ 0).mapIso
      ((shiftFunctor _ n).mapIso ((HomotopyCategory.spectralObjectMappingCone A).ω₁.mapIso
        (K.mapComposableArrowsObjMk₁Iso _))) ≪≫ e ≪≫ HomologicalComplex.homologyMapIso
          ((T.mapHomologicalComplex _).mapIso (cokernelIsoOfEq h₀ ≪≫ cokernelZeroIsoTarget)) n⟩

end Complexes

end

end WebsterWilliamson.FilteredObjectSanity
