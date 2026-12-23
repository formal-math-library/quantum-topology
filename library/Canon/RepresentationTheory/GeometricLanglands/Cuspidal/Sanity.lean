import Canon.RepresentationTheory.GeometricLanglands.Cuspidal
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Monoidal.Discrete

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

section Cuspidal

variable {ι : Type*} {D : Type*} [Category D] {E : ι → Type*} [∀ i, Category (E i)]

/-- `M` is cuspidal iff `CT_P(M)` is a zero object for every proper `P`. -/
theorem cuspidalObjects_iff (CT : ∀ i, D ⥤ E i) (M : D) :
    cuspidalObjects CT M ↔ ∀ i, IsZero ((CT i).obj M) := by
  simp only [cuspidalObjects, iInf_apply, iInf_Prop_eq, ObjectProperty.prop_inverseImage_iff]

/-- Anisotropic `G` (no proper parabolics): every object of `D-mod(Bun_G)` is cuspidal. -/
theorem cuspidalObjects_of_isEmpty [IsEmpty ι] (CT : ∀ i, D ⥤ E i) (M : D) :
    cuspidalObjects CT M :=
  (cuspidalObjects_iff CT M).2 fun i => isEmptyElim i

/-- Anisotropic `G` (no proper parabolics): the embedding of the cuspidal subcategory into
`D-mod_{1/2}(Bun_G)` is an equivalence. -/
theorem isEquivalence_ι_cuspidalSubcategory_of_isEmpty [IsEmpty ι] (CT : ∀ i, D ⥤ E i) :
    (ObjectProperty.ι _ : CuspidalSubcategory CT ⥤ D).IsEquivalence where
  essSurj := ⟨fun Y => ⟨⟨Y, cuspidalObjects_of_isEmpty CT Y⟩, ⟨Iso.refl _⟩⟩⟩

/-- A cuspidal `M` has vanishing coefficient `coeff_{G,P}(M)` for every proper `P`, when
`coeff_{G,P}` factors through `CT_P` by a functor preserving zero morphisms. -/
theorem isZero_coeff_of_cuspidalObjects {F : ι → Type*} [∀ i, Category (F i)]
    [∀ i, HasZeroMorphisms (E i)] [∀ i, HasZeroMorphisms (F i)] (CT : ∀ i, D ⥤ E i)
    (c : ∀ i, E i ⥤ F i) [∀ i, (c i).PreservesZeroMorphisms] (coeff : ∀ i, D ⥤ F i)
    (h : ∀ i, coeff i ≅ CT i ⋙ c i) {M : D} (hM : cuspidalObjects CT M) (i : ι) :
    IsZero ((coeff i).obj M) :=
  ((c i).map_isZero ((cuspidalObjects_iff CT M).1 hM i)).of_iso ((h i).app M)

/-- For `CT = 𝟭` on `ℚ`-vector spaces (the `P = G` term a correct definition excludes), the
cuspidal objects are exactly the zero spaces; `ℚ` itself is not cuspidal. -/
theorem not_cuspidalObjects_id_rat :
    ¬ cuspidalObjects (fun _ : Unit => 𝟭 (ModuleCat.{0} ℚ)) (ModuleCat.of ℚ ℚ) := by
  intro h
  have := (ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of ℚ ℚ)).1
    ((cuspidalObjects_iff _ _).1 h ())
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

variable [HasZeroMorphisms D]

/-- Anisotropic `G`: `D-mod_{1/2}(Bun_G)_Eis = 0`, so every object is cuspidal. -/
theorem eisensteinRightOrthogonal_of_isEmpty [IsEmpty ι] (Eis : ∀ i, E i ⥤ D) (M : D) :
    eisensteinRightOrthogonal Eis M := by
  intro X f hX
  simp only [iSup_apply, iSup_Prop_eq] at hX
  obtain ⟨i, -⟩ := hX
  exact isEmptyElim i

/-- Anisotropic `G`: `e : D-mod_{1/2}(Bun_G)_cusp ⥤ D-mod_{1/2}(Bun_G)` is an equivalence. -/
theorem isEquivalence_ι_cuspidalAutomorphicCategory_of_isEmpty [IsEmpty ι]
    (Eis : ∀ i, E i ⥤ D) :
    (ObjectProperty.ι _ : CuspidalAutomorphicCategory Eis ⥤ D).IsEquivalence where
  essSurj := ⟨fun Y => ⟨⟨Y, eisensteinRightOrthogonal_of_isEmpty Eis Y⟩, ⟨Iso.refl _⟩⟩⟩

/-- ⸢Tautologically⸣: with `Eis_P ⊣ CT_P`, the right orthogonal of the Eisenstein subcategory is
the common kernel of the constant-term functors. -/
theorem eisensteinRightOrthogonal_iff_cuspidalObjects [∀ i, HasZeroMorphisms (E i)]
    (Eis : ∀ i, E i ⥤ D) (CT : ∀ i, D ⥤ E i) (adj : ∀ i, Eis i ⊣ CT i) (M : D) :
    eisensteinRightOrthogonal Eis M ↔ cuspidalObjects CT M := by
  have : ∀ i, (Eis i).PreservesZeroMorphisms := fun i =>
    have := (adj i).isLeftAdjoint; inferInstance
  have : ∀ i, (CT i).PreservesZeroMorphisms := fun i =>
    have := (adj i).isRightAdjoint; inferInstance
  rw [cuspidalObjects_iff]
  constructor
  · intro h i
    rw [IsZero.iff_id_eq_zero]
    have h0 : (adj i).counit.app M = 0 :=
      h _ (by simp only [iSup_apply, iSup_Prop_eq]; exact ⟨i, (CT i).obj M, ⟨Iso.refl _⟩⟩)
    have := (adj i).right_triangle_components M
    rw [h0, Functor.map_zero, comp_zero] at this
    exact this.symm
  · intro h X f hX
    simp only [iSup_apply, iSup_Prop_eq] at hX
    obtain ⟨i, N, ⟨e⟩⟩ := hX
    have hg : e.hom ≫ f = 0 := by
      rw [← ((adj i).homEquiv N M).symm_apply_apply (e.hom ≫ f),
        (h i).eq_of_tgt ((adj i).homEquiv N M (e.hom ≫ f)) 0, Adjunction.homEquiv_counit,
        Functor.map_zero, zero_comp]
    rw [← cancel_epi e.hom, hg, comp_zero]

/-- An Eisenstein object (in the essential image of some `Eis_P`) that is cuspidal is zero:
`D_Eis ∩ D_cusp = 0`. -/
theorem isZero_of_essImage_of_eisensteinRightOrthogonal (Eis : ∀ i, E i ⥤ D) {M : D} (i : ι)
    (hE : (Eis i).essImage M) (hM : eisensteinRightOrthogonal Eis M) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  exact hM _ (by simp only [iSup_apply, iSup_Prop_eq]; exact ⟨i, hE⟩)

end Cuspidal

namespace MonoidalCategory

/-- The line bundle of degree `n` in the toy Picard category. -/
abbrev deg (n : ℤ) : Discrete (Multiplicative ℤ) := ⟨Multiplicative.ofAdd n⟩

/-- The dual of a degree-`n` line bundle has degree `-n`. -/
instance (X : Discrete (Multiplicative ℤ)) : HasRightDual X where
  rightDual := ⟨X.as⁻¹⟩
  exact :=
    { coevaluation' := eqToHom (Discrete.ext (by
        simp only [Discrete.monoidal_tensorUnit_as, Discrete.monoidal_tensorObj_as,
          mul_inv_cancel]))
      evaluation' := eqToHom (Discrete.ext (by
        simp only [Discrete.monoidal_tensorObj_as, inv_mul_cancel,
          Discrete.monoidal_tensorUnit_as]))
      coevaluation_evaluation' := Subsingleton.elim _ _
      evaluation_coevaluation' := Subsingleton.elim _ _ }

/-- Pullback of line bundles along a double cover, multiplying degrees by `2`. -/
abbrev doubleCover : Discrete (Multiplicative ℤ) ⥤ Discrete (Multiplicative ℤ) :=
  Discrete.monoidalFunctor (powMonoidHom 2)

/-- A square root of a degree-`n` line bundle has degree `n / 2`: `2 · deg r = n`. -/
theorem degree_of_squareRoot {n : ℤ} (r : SquareRoot (deg n)) :
    Multiplicative.toAdd r.root.as + Multiplicative.toAdd r.root.as = n := by
  have := Discrete.eq_of_hom r.iso.hom
  simp only [Discrete.monoidal_tensorObj_as] at this
  rw [← toAdd_mul, this]
  rfl

/-- The `μ₂`-gerbe of square roots of a degree-one line bundle has no global object, while its
pullback along a double cover does: `det^{1/2}` is pulled back as a gerbe, not as a groupoid. -/
theorem pullbackHalfDet_doubleCover :
    IsEmpty (SquareRoot (deg 1)) ∧ Nonempty (PullbackHalfDet doubleCover (deg 1)) := by
  refine ⟨⟨fun r => ?_⟩, ⟨⟨deg 1, eqToIso (Discrete.ext ?_)⟩⟩⟩
  · have := degree_of_squareRoot r
    omega
  · simp only [Discrete.monoidal_tensorObj_as, doubleCover, Discrete.monoidalFunctor_obj,
      powMonoidHom_apply]
    rfl

/-- `det_{G,M}^{1/2}` has a global object when `det_G`, `det_M` have degrees of the same parity
(here both odd, where neither `det_G^{1/2}` nor `det_M^{1/2}` has one), and none otherwise. -/
theorem relativeHalfDet_parity :
    Nonempty (RelativeHalfDet (𝟭 _) (𝟭 _) (deg 1) (deg 1)) ∧
      IsEmpty (RelativeHalfDet (𝟭 _) (𝟭 _) (deg 1) (deg 0)) ∧
      IsEmpty (PullbackHalfDet (𝟭 _) (deg 1)) := by
  refine ⟨⟨⟨deg 0, eqToIso (Discrete.ext ?_)⟩⟩, ⟨fun r => ?_⟩, ⟨fun r => ?_⟩⟩
  · show (Multiplicative.ofAdd (0 : ℤ)) * Multiplicative.ofAdd 0 =
      Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 1)⁻¹
    simp only [ofAdd_zero, mul_one, mul_inv_cancel]
  · have h := Discrete.eq_of_hom r.iso.hom
    change r.root.as * r.root.as = Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 0)⁻¹ at h
    have h' := congrArg Multiplicative.toAdd h
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at h'
    omega
  · have := degree_of_squareRoot (n := 1) r
    omega

end MonoidalCategory

end CategoryTheory
