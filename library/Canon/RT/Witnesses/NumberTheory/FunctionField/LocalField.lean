import Canon.NumberTheory.FunctionField.LocalField
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RingHom.StandardSmooth

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

namespace RT.Witnesses.NumberTheory.FunctionField.LocalField

variable (F : Type u) [Field F]

/-- `F[t]` presented over `F` by one variable and no relations. -/
noncomputable def polynomialSubmersivePresentation :
    Algebra.SubmersivePresentation F (MvPolynomial Unit F) Unit PEmpty.{1} where
  toGenerators := Algebra.Generators.mvPolynomial F Unit
  relation := PEmpty.elim
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_mvPolynomial, Set.range_eq_empty, Ideal.span_empty]
  map := PEmpty.elim
  map_inj a := a.elim
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
      map_one]
    exact isUnit_one

/-- `F → F[t]` is standard smooth of relative dimension one. -/
theorem isStandardSmoothOfRelativeDimension_polynomial :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap F (MvPolynomial Unit F)) := by
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact (polynomialSubmersivePresentation F).isStandardSmoothOfRelativeDimension
    (by simp [Algebra.Presentation.dimension])

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `F[X₀, X₁]` by total degree. -/
abbrev grading : ℕ → Submodule F (MvPolynomial (Fin 2) F) := homogeneousSubmodule (Fin 2) F

lemma X_mem (i : Fin 2) : (X i : MvPolynomial (Fin 2) F) ∈ grading F 1 :=
  isHomogeneous_X F i

lemma algebraMap_gradeZero_bijective :
    Function.Bijective (algebraMap F (grading F 0)) := by
  refine ⟨fun a b h => C_injective (Fin 2) F (congrArg Subtype.val h), fun p => ?_⟩
  have hp : (p : MvPolynomial (Fin 2) F) ∈ (1 : Submodule F (MvPolynomial (Fin 2) F)) := by
    rw [← homogeneousSubmodule_zero]; exact p.2
  obtain ⟨c, hc⟩ := Submodule.mem_one.1 hp
  exact ⟨c, Subtype.ext hc⟩

lemma adjoin_X : Algebra.adjoin (grading F 0)
    (Set.range (X : Fin 2 → MvPolynomial (Fin 2) F)) = ⊤ := by
  refine eq_top_iff.2 fun p hp' => ?_
  clear hp'
  have hp : p ∈ Algebra.adjoin F (Set.range (X : Fin 2 → MvPolynomial (Fin 2) F)) := by
    rw [adjoin_range_X]; trivial
  induction hp using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap c => exact Subalgebra.algebraMap_mem _ (algebraMap F (grading F 0) c)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- `F ≅ 𝒜₀`, the constants of `F[X₀, X₁]`. -/
noncomputable def gradeZeroEquiv : F ≃+* grading F 0 :=
  RingEquiv.ofBijective _ (algebraMap_gradeZero_bijective F)

variable {F}

/-- The coordinate `X_{i+1}/X_i` on the chart `D₊(X_i)` of `ℙ¹`. -/
noncomputable def chartCoord (i : Fin 2) : Away (grading F) (X i) :=
  Away.mk (grading F) (X_mem F i) 1 (X (i + 1)) (by simpa using X_mem F (i + 1))

/-- The constants `F → (F[X₀, X₁]_{X_i})₀`. -/
noncomputable def chartConst (i : Fin 2) : F →+* Away (grading F) (X i) :=
  (fromZeroRingHom (grading F) _).comp (algebraMap F (grading F 0))

/-- `F[t] → (F[X₀, X₁]_{X_i})₀`, `t ↦ X_{i+1}/X_i`. -/
noncomputable def chartInv (i : Fin 2) : MvPolynomial Unit F →+* Away (grading F) (X i) :=
  eval₂Hom (chartConst i) fun _ => chartCoord i

/-- Dehomogenisation `F[X₀, X₁] → F[t]`, `X_i ↦ 1`, `X_{i+1} ↦ t`. -/
noncomputable def dehom (i : Fin 2) : MvPolynomial (Fin 2) F →+* MvPolynomial Unit F :=
  (aeval (R := F) fun k : Fin 2 => if k = i then 1 else X ()).toRingHom

/-- `(F[X₀, X₁]_{X_i})₀ → F[t]`, induced by dehomogenisation. -/
noncomputable def chartFwd (i : Fin 2) : Away (grading F) (X i) →+* MvPolynomial Unit F :=
  (IsLocalization.Away.lift (S := Localization.Away (X i : MvPolynomial (Fin 2) F)) (X i)
    (g := dehom i) (by simp [dehom])).comp
    (algebraMap (Away (grading F) (X i)) (Localization.Away (X i)))

lemma chartFwd_chartInv (i : Fin 2) (p : MvPolynomial Unit F) : chartFwd i (chartInv i p) = p := by
  suffices h : (chartFwd i).comp (chartInv i) = RingHom.id _ from RingHom.congr_fun h p
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun _ => ?_)
  · simp only [chartFwd, chartInv, chartConst, RingHom.comp_apply, eval₂Hom_C]
    change IsLocalization.Away.lift _ _ (Localization.mk _ 1) = _
    rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift, IsLocalization.lift_eq]
    simp [dehom]
  · simp only [chartFwd, chartInv, chartCoord, RingHom.comp_apply, eval₂Hom_X']
    change IsLocalization.Away.lift _ _ (Localization.mk _ _) = _
    rw [Localization.mk_eq_mk'_apply, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    fin_cases i <;> simp [dehom]

lemma chartInv_surjective (i : Fin 2) : Function.Surjective (chartInv (F := F) i) := by
  let S : Subalgebra (grading F 0) (Away (grading F) (X i)) :=
    { (chartInv i).range with
      algebraMap_mem' := fun r => by
        obtain ⟨c, rfl⟩ := (algebraMap_gradeZero_bijective F).2 r
        exact ⟨C c, by simp [chartInv, chartConst]; rfl⟩ }
  have htop := Away.adjoin_mk_prod_pow_eq_top (X_mem F i) (Fin 2) X (adjoin_X F) (fun _ => 1)
    (fun k => X_mem F k)
  have hle : (⊤ : Subalgebra (grading F 0) (Away (grading F) (X i))) ≤ S := by
    rw [← htop, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ai, hai, -, rfl⟩
    refine ⟨X () ^ ai (i + 1), ?_⟩
    ext
    simp only [smul_eq_mul, mul_one, Fin.sum_univ_two] at hai
    subst hai
    simp [chartInv, chartCoord, Localization.mk_pow]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    fin_cases i <;> simp <;> ring
  intro x
  exact hle (Algebra.mem_top (x := x))

lemma chartInv_bijective (i : Fin 2) : Function.Bijective (chartInv (F := F) i) :=
  ⟨Function.LeftInverse.injective (chartFwd_chartInv i), chartInv_surjective i⟩

/-- The chart `F[t] ≅ (F[X₀, X₁]_{X_i})₀`. -/
noncomputable def chartEquiv (i : Fin 2) : MvPolynomial Unit F ≃+* Away (grading F) (X i) :=
  RingEquiv.ofBijective _ (chartInv_bijective i)

lemma isStandardSmoothOfRelativeDimension_chartConst (i : Fin 2) :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (chartConst (F := F) i) := by
  have h : chartConst (F := F) i = (chartEquiv (F := F) i).toRingHom.comp (algebraMap F _) := by
    ext c
    simp [chartEquiv, chartInv]
  have := (RingHom.IsStandardSmoothOfRelativeDimension.equiv (chartEquiv (F := F) i)).comp
    (isStandardSmoothOfRelativeDimension_polynomial F)
  rw [zero_add] at this
  rwa [h]

variable (F)

/-- The projective line `ℙ¹_F = Proj F[X₀, X₁]`. -/
noncomputable abbrev projectiveLine : Scheme.{u} := Proj (grading F)

/-- The structure morphism `ℙ¹_F → Spec F`. -/
noncomputable def projectiveLineHom : projectiveLine F ⟶ Spec (CommRingCat.of F) :=
  Proj.toSpecZero (grading F) ≫ Spec.map (gradeZeroEquiv F).toCommRingCatIso.hom

instance : Algebra.FiniteType (grading F 0) (MvPolynomial (Fin 2) F) :=
  by classical exact ⟨⟨Finset.univ.image X, by simp [adjoin_X]⟩⟩

instance : IsProper (projectiveLineHom F) := by
  unfold projectiveLineHom
  infer_instance

lemma basicOpen_ι (i : Fin 2) : (Proj.basicOpen (grading F) (X i)).ι =
    (Proj.basicOpenIsoSpec _ _ (X_mem F i) one_pos).hom ≫
      Proj.awayι _ _ (X_mem F i) one_pos := by
  rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]

lemma iSup_basicOpen : ⨆ i : Fin 2, Proj.basicOpen (grading F) (X i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, X_mem F i⟩) (adjoin_X F)

instance : SmoothOfRelativeDimension 1 (projectiveLineHom F) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) _
    (iSup_basicOpen F) fun i => ?_
  rw [basicOpen_ι, Category.assoc, projectiveLineHom, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} 1) ?_ _
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (isStandardSmoothOfRelativeDimension_chartConst i)

/-- The generic point of `ℙ¹_F`: the zero ideal of `F[X₀, X₁]`. -/
noncomputable def genericPt : ProjectiveSpectrum (grading F) where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le h := by
    have hX : (X 0 : MvPolynomial (Fin 2) F) ∈ HomogeneousIdeal.irrelevant (grading F) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (X_mem F 0) one_ne_zero]
    have := h hX
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at this
    exact X_ne_zero _ this

instance (i : Fin 2) : IsDomain (Away (grading F) (X i)) :=
  Function.Injective.isDomain (chartEquiv (F := F) i).symm (chartEquiv i).symm.injective

instance : ConnectedSpace (projectiveLine F) := by
  have hU (i : Fin 2) :
      _root_.IsConnected ((Proj.basicOpen (grading F) (X i) : Set (projectiveLine F))) := by
    rw [← Proj.opensRange_awayι _ _ (X_mem F i) one_pos]
    exact isConnected_range (Proj.awayι _ _ (X_mem F i) one_pos).continuous
  let x : projectiveLine F := genericPt F
  have hx (i : Fin 2) : x ∈ Proj.basicOpen (grading F) (X i) := by
    show X i ∉ (genericPt F).asHomogeneousIdeal
    intro h
    change X i ∈ (⊥ : HomogeneousIdeal (grading F)).toIdeal at h
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h
    exact X_ne_zero _ h
  rw [connectedSpace_iff_univ]
  convert (hU 0).union ⟨_, hx 0, hx 1⟩ (hU 1)
  refine (Set.eq_univ_of_forall fun y => ?_).symm
  have hy : y ∈ ⨆ i : Fin 2, Proj.basicOpen (grading F) (X i) := by
    rw [iSup_basicOpen F]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
  fin_cases i
  exacts [Or.inl hi, Or.inr hi]

/-- The projective line `ℙ¹_F = Proj F[X₀, X₁]` as a smooth projective curve over the field `F`:
smooth of relative dimension one (its charts `D₊(X_i)` are `Spec F[t]`), proper, and connected. -/
noncomputable def projectiveLineCurve : SmoothProjectiveCurve F where
  toScheme := projectiveLine F
  hom := projectiveLineHom F
  smoothOfRelativeDimension := inferInstance
  isProper := inferInstance
  connectedSpace := inferInstance

/-- The complex projective line `ℙ¹_ℂ = Proj ℂ[X₀, X₁]`, the genus-zero smooth projective curve
over `ℂ` (Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.2). -/
noncomputable def projectiveLineCurveComplex : SmoothProjectiveCurve ℂ :=
  projectiveLineCurve ℂ

end RT.Witnesses.NumberTheory.FunctionField.LocalField
