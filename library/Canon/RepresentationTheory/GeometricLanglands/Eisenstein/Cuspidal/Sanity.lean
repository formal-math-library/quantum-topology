import Canon.RepresentationTheory.GeometricLanglands.Eisenstein.Cuspidal

universe u v

open CategoryTheory Limits Pretriangulated ZeroObject

namespace CategoryTheory

/-- `⟨true⟩` is not a zero object of `Discrete Bool` (there is no map to `⟨false⟩`). -/
theorem not_isZero_discrete_true : ¬ IsZero (⟨true⟩ : Discrete Bool) := fun h =>
  Bool.noConfusion (Discrete.eq_of_hom (h.to_ ⟨false⟩))

section GeneralLinear

variable {D : Type*} [Category D]

/-- `GL_1` has no maximal parabolic: every object of `D(Bun_1)` is cuspidal. -/
theorem cuspidalMaximalGL_one {E : Set.Ioo 0 1 → Type*} [∀ n₁, Category (E n₁)]
    (CT : ∀ n₁ : Set.Ioo 0 1, D ⥤ E n₁) (M : D) : cuspidalMaximalGL 1 CT M := by
  simp only [cuspidalMaximalGL, cuspidalObjects, iInf_apply, iInf_Prop_eq]
  rintro ⟨n₁, h₀, h₁⟩
  omega

/-- `GL_2`: for `CT^2_{1,1} = 𝟭`, the nonzero `⟨true⟩` is not cuspidal (the parabolic
`(1, 1)` is tested). -/
theorem not_cuspidalMaximalGL_two :
    ¬ cuspidalMaximalGL 2 (fun _ : Set.Ioo 0 2 => 𝟭 (Discrete Bool)) ⟨true⟩ := by
  intro h
  simp only [cuspidalMaximalGL, cuspidalObjects, iInf_apply, iInf_Prop_eq] at h
  exact not_isZero_discrete_true (h ⟨1, by simp⟩)

/-- `GL_1` has no proper parabolic (its only composition `(1)` has one part): every object is
cuspidal. -/
theorem cuspidalGL_one {E : {c : Composition 1 // 2 ≤ c.length} → Type*} [∀ c, Category (E c)]
    (CT : ∀ c : {c : Composition 1 // 2 ≤ c.length}, D ⥤ E c) (M : D) : cuspidalGL 1 CT M := by
  simp only [cuspidalGL, cuspidalObjects, iInf_apply, iInf_Prop_eq]
  rintro ⟨c, hc⟩
  have := c.length_le
  omega

/-- `GL_2`: for `CT_B = 𝟭` at the Borel `(1, 1)`, the nonzero `⟨true⟩` is not cuspidal. -/
theorem not_cuspidalGL_two :
    ¬ cuspidalGL 2 (fun _ : {c : Composition 2 // 2 ≤ c.length} => 𝟭 (Discrete Bool)) ⟨true⟩ := by
  intro h
  simp only [cuspidalGL, cuspidalObjects, iInf_apply, iInf_Prop_eq] at h
  exact not_isZero_discrete_true (h ⟨Composition.ones 2, by simp [Composition.ones_length]⟩)

end GeneralLinear

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {ι : Type*} {E : ι → Type*} [∀ i, Category (E i)]

/-- Every Eisenstein image `Eis_P(N)` lies in the Eisenstein subcategory. -/
theorem eisensteinGenerated_obj (Eis : ∀ i, E i ⥤ D) (i : ι) (N : E i) :
    eisensteinGenerated Eis ((Eis i).obj N) := fun _ _ hle =>
  hle _ ((ObjectProperty.prop_iSup_iff _ _).2 ⟨i, (Eis i).obj_mem_essImage N⟩)

/-- The Eisenstein subcategory contains every shift `Eis_P(N)[n]`, `n ∈ ℤ`. -/
theorem eisensteinGenerated_shift (Eis : ∀ i, E i ⥤ D) (i : ι) (N : E i) (n : ℤ) :
    eisensteinGenerated Eis (((Eis i).obj N)⟦n⟧) := fun Q hQ hle => by
  have := hQ
  exact Q.le_shift n _ (eisensteinGenerated_obj Eis i N Q hQ hle)

/-- The Eisenstein subcategory is closed under direct sums. -/
theorem eisensteinGenerated_sigma (Eis : ∀ i, E i ⥤ D) {J : Type v} (X : J → D) [HasCoproduct X]
    (hX : ∀ j, eisensteinGenerated Eis (X j)) : eisensteinGenerated Eis (∐ X) :=
  fun Q hQ hle => by
    have := hQ
    exact Q.prop_colimit (Discrete.functor X) fun j => hX j.as Q hQ hle

/-- `G` a torus (`ι` empty): the Eisenstein subcategory consists of zero objects. -/
theorem isZero_of_eisensteinGenerated [IsEmpty ι] (Eis : ∀ i, E i ⥤ D) {X : D}
    (hX : eisensteinGenerated Eis X) : IsZero X := by
  have hI : ObjectProperty.IsClosedUnderIsomorphisms (IsZero : ObjectProperty D) :=
    ⟨fun e h => h.of_iso e.symm⟩
  have hT : ObjectProperty.IsTriangulated (IsZero : ObjectProperty D) :=
    { exists_zero := ⟨0, isZero_zero D, isZero_zero D⟩
      isStableUnderShiftBy := fun a => ⟨fun Y h => (shiftFunctor D a).map_isZero h⟩
      ext₂' := fun T hT h₁ h₃ =>
        ⟨T.obj₂, Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃, ⟨Iso.refl _⟩⟩ }
  have hS : ObjectProperty.IsStrictlyTriangulated (IsZero : ObjectProperty D) := {}
  refine hX IsZero { isClosedUnderCoproducts := fun J => ⟨fun Y ⟨h⟩ => ?_⟩ } ?_
  · exact h.isColimit.isZero_pt (Functor.isZero _ h.prop_diag_obj)
  · intro Y hY
    obtain ⟨i, -⟩ := (ObjectProperty.prop_iSup_iff _ _).1 hY
    exact isEmptyElim i

/-- Every Eisenstein image is (isomorphic to) an object of `D-mod(Bun_G)_Eis`. -/
theorem exists_eisensteinSubcategory (Eis : ∀ i, E i ⥤ D) (i : ι) (N : E i) :
    ∃ X : EisensteinSubcategory Eis, Nonempty (X.obj ≅ (Eis i).obj N) :=
  ⟨⟨_, eisensteinGenerated_obj Eis i N⟩, ⟨Iso.refl _⟩⟩

/-- `G` a torus: every object of `D-mod(Bun_G)_Eis` is zero in `D-mod(Bun_G)`. -/
theorem isZero_eisensteinSubcategory [IsEmpty ι] (Eis : ∀ i, E i ⥤ D)
    (X : EisensteinSubcategory Eis) : IsZero X.obj :=
  isZero_of_eisensteinGenerated Eis X.property

/-- A cuspidal `M` receives no nonzero map from an Eisenstein image: `cusp ⊆ (Eis images)^⊥`. -/
theorem cuspidalOrthogonal_le (Eis : ∀ i, E i ⥤ D) :
    cuspidalOrthogonal Eis ≤ eisensteinRightOrthogonal Eis := fun _ hM _ f hX =>
  hM f fun _ _ hle => hle _ hX

/-- A cuspidal `M` receives no nonzero map from any shift `Eis_P(N)[n]` (DG orthogonality). -/
theorem cuspidalOrthogonal_shift (Eis : ∀ i, E i ⥤ D) {M : D} (hM : cuspidalOrthogonal Eis M)
    (i : ι) (N : E i) (n : ℤ) (f : ((Eis i).obj N)⟦n⟧ ⟶ M) : f = 0 :=
  hM f (eisensteinGenerated_shift Eis i N n)

/-- `G` a torus: every object is cuspidal. -/
theorem cuspidalOrthogonal_of_isEmpty [IsEmpty ι] (Eis : ∀ i, E i ⥤ D) (M : D) :
    cuspidalOrthogonal Eis M := fun _ _ hX =>
  (isZero_of_eisensteinGenerated Eis hX).eq_of_src _ _

/-- Every map from `Eis^{co,*}(N)` to an object of the co-cuspidal category vanishes. -/
theorem coCuspidal_hom_eq_zero (Eis : ∀ i, E i ⥤ D) (X : CoCuspidalCategory Eis) (i : ι)
    (N : E i) (f : (Eis i).obj N ⟶ (coCuspidalEmbedding Eis).obj X) : f = 0 :=
  X.property f (eisensteinGenerated_obj Eis i N)

/-- `G` a torus: `e^co` is essentially surjective (every object is co-cuspidal). -/
theorem coCuspidalEmbedding_essSurj [IsEmpty ι] (Eis : ∀ i, E i ⥤ D) :
    (coCuspidalEmbedding Eis).EssSurj :=
  ⟨fun Y => ⟨⟨Y, cuspidalOrthogonal_of_isEmpty Eis Y⟩, ⟨Iso.refl _⟩⟩⟩

section Truncation

variable {Λ : ι → Type*} {F : ∀ i, Λ i → Type*} [∀ i μ, Category (F i μ)]
  {Γ : Type*} [AddCommGroup Γ] [PartialOrder Γ]

/-- Genus `0`: `λ'' = λ + 2ρ_{P''}` is killed (the bound `λ - 2(g-1)ρ_{P''}` is `λ + 2ρ_{P''}`). -/
theorem mem_spectralTruncationIndex_genus_zero (deg : ∀ i, Λ i → Γ) (ρ : ι → Γ) (lam : Γ)
    (i : ι) (μ : Λ i) (h : deg i μ = lam + 2 • ρ i) :
    (⟨i, μ⟩ : Σ i, Λ i) ∈ spectralTruncationIndex deg ρ 0 lam := by
  show ¬ deg i μ < _
  rw [h]
  have : lam - (2 * ((0 : ℕ) - 1 : ℤ)) • ρ i = lam + 2 • ρ i := by
    rw [show (2 * ((0 : ℕ) - 1 : ℤ)) = -2 by norm_num, neg_smul, sub_neg_eq_add, two_zsmul,
      two_nsmul]
  rw [this]
  exact lt_irrefl _

/-- A pair strictly below the bound is not killed. -/
theorem not_mem_spectralTruncationIndex (deg : ∀ i, Λ i → Γ) (ρ : ι → Γ) (g : ℕ) (lam : Γ)
    (i : ι) (μ : Λ i) (h : deg i μ < lam - (2 * ((g : ℤ) - 1)) • ρ i) :
    (⟨i, μ⟩ : Σ i, Λ i) ∉ spectralTruncationIndex deg ρ g lam := fun h' => h' h

/-- A killed Eisenstein image becomes isomorphic to `0` in `IndCoh_Nilp(LS_Ǧ)^{(<λ)}`: the
quotient functor inverts `0 ⟶ Eis^spec(N)`. -/
theorem isIso_spectralTruncationFunctor_map (Eis : ∀ i μ, F i μ ⥤ D) (deg : ∀ i, Λ i → Γ)
    (ρ : ι → Γ) (g : ℕ) (lam : Γ) (x : spectralTruncationIndex deg ρ g lam)
    (N : F x.1.1 x.1.2) :
    IsIso ((spectralTruncationFunctor Eis deg ρ g lam).map
      (0 : (0 : D) ⟶ (Eis x.1.1 x.1.2).obj N)) :=
  Localization.inverts _ (spectralTruncationKernel Eis deg ρ g lam).trW _
    ⟨_, 𝟙 _, 0, contractible_distinguished₁ _,
      eisensteinGenerated_obj (fun x : spectralTruncationIndex deg ρ g lam => Eis x.1.1 x.1.2)
        x N⟩

end Truncation

end CategoryTheory
