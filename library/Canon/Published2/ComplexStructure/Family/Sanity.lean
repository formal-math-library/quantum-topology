/-
Tests for smooth families of complex structures.
-/
import Canon.Published2.ComplexStructure.Family
import Canon.Lemmas.Links2.ComplexStructure.Family
import Canon.Lemmas.SymmetricProduct.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Tests for `Published2.ComplexStructure.IsSmoothFamily` and `IsCompatibleChart`

Examples.  A complex manifold gives a constant family.  On the plane the coordinates
`x + i e^{a(t)} y`, for a smooth function `a` of the real parameter `t`, are a smooth family of
complex structures; the standard coordinate `x + i y` is compatible with it exactly when `a`
vanishes.

Non-examples.  The coordinates `z` and `z̄` of the plane together are no family, the change of
coordinates not being holomorphic.  A single coordinate of the plane is a family only if it keeps
the parameter and is a diffeomorphism, so `x + i e^{|t|} y` is none.

Properties.  At every parameter a family of complex structures on a surface makes it a complex
manifold.  A chart is compatible exactly when its changes of coordinates to and from the charts of
the family are holomorphic; the compatible charts are a family themselves.
-/

namespace Published2.ComplexStructure

namespace FamilySanity

open scoped Manifold ContDiff

open Set

section Properties

variable {P Q E H V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {J : ModelWithCorners ℝ P Q} {I : ModelWithCorners ℝ E H}
  {B X : Type*} [TopologicalSpace B] [ChartedSpace Q B] [TopologicalSpace X] [ChartedSpace H X]
  {𝒜 : Set (OpenPartialHomeomorph (B × X) (B × V))}

/-- A chart is compatible with a smooth family exactly when it keeps the parameter, is smooth in
both directions, and has holomorphic changes of coordinates to and from every chart of the
family. -/
theorem isCompatibleChart_iff (h𝒜 : IsSmoothFamily J I 𝒜)
    (φ : OpenPartialHomeomorph (B × X) (B × V)) :
    IsCompatibleChart J I 𝒜 φ ↔
      (∀ p ∈ φ.source, (φ p).1 = p.1) ∧
      ContMDiffOn (J.prod I) (J.prod 𝓘(ℝ, V)) ∞ φ φ.source ∧
      ContMDiffOn (J.prod 𝓘(ℝ, V)) (J.prod I) ∞ φ.symm φ.target ∧
      ∀ ψ ∈ 𝒜, ∀ b : B,
        DifferentiableOn ℂ (fun z => (ψ (φ.symm (b, z))).2)
          {z | (b, z) ∈ φ.target ∧ φ.symm (b, z) ∈ ψ.source} ∧
        DifferentiableOn ℂ (fun z => (φ (ψ.symm (b, z))).2)
          {z | (b, z) ∈ ψ.target ∧ ψ.symm (b, z) ∈ φ.source} := by
  constructor
  · intro h
    exact ⟨h.fst_apply φ (mem_insert _ _), h.contMDiffOn φ (mem_insert _ _),
      h.contMDiffOn_symm φ (mem_insert _ _), fun ψ hψ b =>
        ⟨h.differentiableOn φ (mem_insert _ _) ψ (mem_insert_of_mem _ hψ) b,
          h.differentiableOn ψ (mem_insert_of_mem _ hψ) φ (mem_insert _ _) b⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ψ (rfl | hψ)
      exacts [h1, h𝒜.fst_apply ψ hψ]
    · rintro ψ (rfl | hψ)
      exacts [h2, h𝒜.contMDiffOn ψ hψ]
    · rintro ψ (rfl | hψ)
      exacts [h3, h𝒜.contMDiffOn_symm ψ hψ]
    · intro p
      obtain ⟨ψ, hψ, hp⟩ := h𝒜.exists_mem_source p
      exact ⟨ψ, mem_insert_of_mem _ hψ, hp⟩
    · rintro ψ (rfl | hψ) χ (rfl | hχ) b
      · exact differentiableOn_id.congr fun z hz =>
          congrArg Prod.snd (OpenPartialHomeomorph.right_inv _ hz.1)
      · exact (h4 χ hχ b).1
      · exact (h4 ψ hψ b).2
      · exact h𝒜.differentiableOn ψ hψ χ hχ b

/-- The charts of a smooth family are compatible with it. -/
theorem isCompatibleChart_of_mem (h𝒜 : IsSmoothFamily J I 𝒜)
    {φ : OpenPartialHomeomorph (B × X) (B × V)} (hφ : φ ∈ 𝒜) : IsCompatibleChart J I 𝒜 φ := by
  rwa [IsCompatibleChart, insert_eq_of_mem hφ]

/-- The compatible charts of a smooth family are a smooth family themselves. -/
theorem isSmoothFamily_setOf_isCompatibleChart (h𝒜 : IsSmoothFamily J I 𝒜) :
    IsSmoothFamily J I {φ | IsCompatibleChart J I 𝒜 φ} :=
  h𝒜.setOf_isCompatibleChart

/-- At every parameter `b` a smooth family of complex structures on a surface `X` makes `X` a
complex manifold of dimension one, with the coordinates `x ↦ z` given by `φ (b, x) = (b, z)`. -/
theorem exists_chartedSpace_isManifold {𝒜 : Set (OpenPartialHomeomorph (B × X) (B × ℂ))}
    (h𝒜 : IsSmoothFamily J I 𝒜) (b : B) :
    ∃ c : ChartedSpace ℂ X, @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω X _ c ∧
      ∀ φ ∈ 𝒜, ∃ e ∈ c.atlas, e.source = {x | (b, x) ∈ φ.source} ∧
        ∀ x ∈ e.source, φ (b, x) = (b, e x) :=
  ⟨h𝒜.chartedSpace b, h𝒜.isManifold b, fun φ hφ => ⟨_, ⟨φ, hφ, rfl⟩, rfl, fun _ hx =>
    Prod.ext (h𝒜.fst_apply φ hφ _ hx) rfl⟩⟩

end Properties

section Examples

/-- Example: a complex manifold `X` gives a constant family of complex structures, with parameters
in any manifold `B`. -/
theorem isSmoothFamily_const {P Q V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace Q] [NormedAddCommGroup V] [NormedSpace ℂ V] (J : ModelWithCorners ℝ P Q)
    (B X : Type*) [TopologicalSpace B] [ChartedSpace Q B] [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℂ, V) ω X] :
    IsSmoothFamily J 𝓘(ℝ, V)
      ((fun e : OpenPartialHomeomorph X V => (OpenPartialHomeomorph.refl B).prod e) '' atlas V X) := by
  have := IsManifold.real_of_complex (E := V) X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨e, -, rfl⟩ p -
    rfl
  · rintro _ ⟨e, he, rfl⟩
    exact contMDiffOn_id.prodMap (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he))
  · rintro _ ⟨e, he, rfl⟩
    exact contMDiffOn_id.prodMap (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he))
  · intro p
    exact ⟨_, ⟨chartAt V p.2, chart_mem_atlas V p.2, rfl⟩, mem_univ _, mem_chart_source V p.2⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ b
    have h := (contDiffGroupoid ω 𝓘(ℂ, V)).compatible he he'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
    have h1 := h.1
    simp only [contDiffPregroupoid, mfld_simps] at h1
    refine (h1.differentiableOn (by simp)).mono ?_
    rintro z ⟨hz1, hz2⟩
    exact ⟨hz1.2, hz2.2⟩

/-- On the product of the line and the plane smoothness in the sense of manifolds is the usual
one. -/
theorem contMDiffOn_iff {f : ℝ × ℂ → ℝ × ℂ} {s : Set (ℝ × ℂ)} :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ f s ↔ ContDiffOn ℝ ∞ f s := by
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-- A single homeomorphism `F` of the product of the line and the plane is a smooth family of
complex structures on the plane exactly when it keeps the parameter and is a diffeomorphism.  So
`(t, z) ↦ (t + 1, z)` gives no family, nor do the coordinates `∛x + i y` and `e^{|t|} z`. -/
theorem isSmoothFamily_singleton_iff (F : ℝ × ℂ ≃ₜ ℝ × ℂ) :
    IsSmoothFamily 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) {F.toOpenPartialHomeomorph} ↔
      (∀ p, (F p).1 = p.1) ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm := by
  constructor
  · intro h
    exact ⟨fun p => h.fst_apply _ rfl p (mem_univ _),
      contDiffOn_univ.1 (contMDiffOn_iff.1 (h.contMDiffOn _ rfl)),
      contDiffOn_univ.1 (contMDiffOn_iff.1 (h.contMDiffOn_symm _ rfl))⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro _ rfl p -
      exact h1 p
    · rintro _ rfl
      exact contMDiffOn_iff.2 h2.contDiffOn
    · rintro _ rfl
      exact contMDiffOn_iff.2 h3.contDiffOn
    · exact fun p => ⟨_, rfl, mem_univ p⟩
    · rintro _ rfl _ rfl b
      exact differentiableOn_id.congr fun z hz =>
        congrArg Prod.snd (OpenPartialHomeomorph.right_inv _ hz.1)

/-- The coordinates `x + i e^{a(t)} y` of the plane, which depend on the real parameter `t`. -/
noncomputable def stretch (a : C(ℝ, ℝ)) : ℝ × ℂ ≃ₜ ℝ × ℂ where
  toFun p := (p.1, ⟨p.2.re, Real.exp (a p.1) * p.2.im⟩)
  invFun p := (p.1, ⟨p.2.re, Real.exp (-a p.1) * p.2.im⟩)
  left_inv p := Prod.ext rfl (Complex.ext rfl (by simp [← mul_assoc, ← Real.exp_add]))
  right_inv p := Prod.ext rfl (Complex.ext rfl (by simp [← mul_assoc, ← Real.exp_add]))
  continuous_toFun := by
    refine continuous_fst.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : ℝ × ℂ => (p.2.re, Real.exp (a p.1) * p.2.im)) (by fun_prop))
  continuous_invFun := by
    refine continuous_fst.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : ℝ × ℂ => (p.2.re, Real.exp (-a p.1) * p.2.im)) (by fun_prop))

/-- For a smooth function `a` the map `(t, x + i y) ↦ (t, x + i e^{a(t)} y)` is smooth. -/
theorem contDiff_stretch {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, (⟨p.2.re, Real.exp (a p.1) * p.2.im⟩ : ℂ)) := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact contDiff_fst.prodMk (Complex.equivRealProdCLM.symm.contDiff.comp
    (hre.prodMk (((Real.contDiff_exp.comp ha).comp contDiff_fst).mul him)))

/-- Example and non-example: the coordinates `x + i e^{a(t)} y` are a smooth family of complex
structures on the plane exactly when the function `a` is smooth.  So `a(t) = t` gives a family, and
`a(t) = |t|` gives none. -/
theorem isSmoothFamily_stretch_iff (a : C(ℝ, ℝ)) :
    IsSmoothFamily 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) {(stretch a).toOpenPartialHomeomorph} ↔ ContDiff ℝ ∞ a := by
  rw [isSmoothFamily_singleton_iff]
  constructor
  · rintro ⟨-, h1, -⟩
    have h2 : ContDiff ℝ ∞ fun t : ℝ => (stretch a (t, Complex.I)).2.im :=
      Complex.imCLM.contDiff.comp (contDiff_snd.comp (h1.comp (contDiff_id.prodMk contDiff_const)))
    have h3 : ContDiff ℝ ∞ fun t : ℝ => Real.exp (a t) := by simpa [stretch] using h2
    simpa using h3.log fun t => (Real.exp_pos _).ne'
  · exact fun ha => ⟨fun _ => rfl, contDiff_stretch ha, contDiff_stretch ha.neg⟩

/-- A linear map of the plane over the real numbers that is differentiable over the complex numbers
commutes with the multiplication by `i`. -/
theorem apply_I_of_differentiableAt (L : ℂ →L[ℝ] ℂ) {z : ℂ} (h : DifferentiableAt ℂ L z) :
    L Complex.I = Complex.I * L 1 := by
  have h1 : (fderiv ℂ L z).restrictScalars ℝ = L :=
    (h.hasFDerivAt.restrictScalars ℝ).unique L.hasFDerivAt
  have h2 : ∀ w, fderiv ℂ L z w = L w := fun w => DFunLike.congr_fun h1 w
  rw [← h2, ← h2, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- The complex structures of the family `x + i e^{a(t)} y` do vary: the standard coordinate of the
plane is compatible with the family only if `a` vanishes. -/
theorem isCompatibleChart_refl_iff (a : C(ℝ, ℝ)) :
    IsCompatibleChart 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) {(stretch a).toOpenPartialHomeomorph}
      (OpenPartialHomeomorph.refl (ℝ × ℂ)) ↔ ∀ t, a t = 0 := by
  constructor
  · intro h t
    have h1 := h.differentiableOn _ (mem_insert _ _) _ (mem_insert_of_mem _ rfl) t 0
      ⟨mem_univ _, mem_univ _⟩
    have h2 : DifferentiableAt ℂ (Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
        Complex.reCLM.prod (Real.exp (a t) • Complex.imCLM)) 0 := by
      refine h1.differentiableAt (Filter.univ_mem' fun z => ⟨mem_univ _, mem_univ _⟩)
    have h3 := congrArg Complex.im (apply_I_of_differentiableAt _ h2)
    simpa using h3
  · intro h
    have h0 : (stretch a).toOpenPartialHomeomorph = OpenPartialHomeomorph.refl (ℝ × ℂ) := by
      have h1 : stretch a = Homeomorph.refl (ℝ × ℂ) :=
        Homeomorph.ext fun p => Prod.ext rfl (Complex.ext rfl (by simp [stretch, h]))
      rw [h1, Homeomorph.refl_toOpenPartialHomeomorph]
    have h1 : ContDiff ℝ ∞ a := by
      rw [show (a : ℝ → ℝ) = fun _ => 0 from funext h]
      exact contDiff_const
    have h2 := isCompatibleChart_of_mem ((isSmoothFamily_stretch_iff a).2 h1) (mem_singleton _)
    rwa [h0] at h2 ⊢

/-- Non-example: the coordinates `z` and `z̄` of the plane do not belong to one family of complex
structures. -/
theorem not_isSmoothFamily_conj :
    ¬ IsSmoothFamily 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) {OpenPartialHomeomorph.refl (ℝ × ℂ),
      ((Homeomorph.refl ℝ).prodCongr Complex.conjCLE.toHomeomorph).toOpenPartialHomeomorph} := by
  intro h
  have h1 := h.differentiableOn _ (mem_insert _ _) _ (mem_insert_of_mem _ rfl) 0 0
    ⟨mem_univ _, mem_univ _⟩
  have h2 : DifferentiableAt ℂ (Complex.conjCLE : ℂ →L[ℝ] ℂ) 0 :=
    h1.differentiableAt (Filter.univ_mem' fun z => ⟨mem_univ _, mem_univ _⟩)
  have h3 := congrArg Complex.im (apply_I_of_differentiableAt _ h2)
  norm_num at h3

end Examples

end FamilySanity

end Published2.ComplexStructure
