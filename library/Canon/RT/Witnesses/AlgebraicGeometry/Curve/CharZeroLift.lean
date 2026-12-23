import Canon.AlgebraicGeometry.Curve.CharZeroLift
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RingHom.StandardSmooth

universe u

open CategoryTheory Limits MvPolynomial HomogeneousLocalization AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.Curve.CharZeroLift

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

/-- The presentation of `R[t]` by one generator and no relation. -/
noncomputable def polySubmersivePresentation :
    Algebra.SubmersivePresentation R (MvPolynomial Unit R) Unit PEmpty.{1} where
  toGenerators := Algebra.Generators.mvPolynomial R Unit
  relation := PEmpty.elim
  span_range_relation_eq_ker := by
    rw [Set.range_eq_empty, Ideal.span_empty, Algebra.Generators.ker_eq_ker_aeval_val]
    ext x
    simp [Algebra.Generators.mvPolynomial]
  map := PEmpty.elim
  map_inj := fun a => a.elim
  jacobian_isUnit := by
    classical
    simp [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]

/-- `R → R[t]` is standard smooth of relative dimension `1`. -/
theorem isStandardSmoothOfRelativeDimension_C :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (C : R →+* MvPolynomial Unit R) := by
  rw [← algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact (polySubmersivePresentation R).isStandardSmoothOfRelativeDimension
    (by simp [Algebra.Presentation.dimension])

local notation "𝒜" => homogeneousSubmodule (Fin 2) R

/-- Constants, as the degree-zero part of `R[X₀, X₁]`. -/
noncomputable def constZero : R →+* 𝒜 0 where
  toFun r := ⟨C r, isHomogeneous_C _ r⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem constZero_bijective : Function.Bijective (constZero R) := by
  refine ⟨fun a b h => C_injective _ _ (congrArg Subtype.val h), fun a => ?_⟩
  obtain ⟨a, ha⟩ := a
  refine ⟨coeff 0 a, Subtype.ext ?_⟩
  change C (coeff 0 a) = a
  by_cases h : a = 0
  · simp [h]
  exact (totalDegree_eq_zero_iff_eq_C.mp (IsHomogeneous.totalDegree ha h)).symm

theorem X_mem (i : Fin 2) : (X i : MvPolynomial (Fin 2) R) ∈ 𝒜 1 := isHomogeneous_X R i

theorem irrelevant_le_span :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
      Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) R)) := by
  intro a ha
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff] at ha
  rw [← Set.image_univ, mem_ideal_span_X_image]
  have h1 : (DirectSum.decompose 𝒜 a 0 : MvPolynomial (Fin 2) R) = homogeneousComponent 0 a :=
    decomposition.decompose'_apply a 0
  rw [GradedRing.proj_apply, h1, homogeneousComponent_zero, C_eq_zero] at ha
  intro m hm
  by_contra hne
  push Not at hne
  have hm0 : m = 0 := Finsupp.ext fun i => hne i (Set.mem_univ i)
  rw [MvPolynomial.mem_support_iff, hm0, ha] at hm
  exact hm rfl

/-- The chart coordinate `X_{i+1} / X_i` on the basic open `D₊(X_i)`. -/
noncomputable def chartCoord (i : Fin 2) : Away 𝒜 (X i) :=
  Away.mk 𝒜 (X_mem R i) 1 (X (i + 1)) (by simpa using X_mem R (i + 1))

/-- `R[t] → (R[X₀, X₁]_{X_i})₀`, `t ↦ X_{i+1} / X_i`. -/
noncomputable def chartHom (i : Fin 2) : MvPolynomial Unit R →+* Away 𝒜 (X i) :=
  eval₂Hom ((fromZeroRingHom 𝒜 _).comp (constZero R)) fun _ => chartCoord R i

/-- Dehomogenisation `X_i ↦ 1`, `X_{i+1} ↦ t`. -/
noncomputable def dehom (i : Fin 2) : MvPolynomial (Fin 2) R →+* MvPolynomial Unit R :=
  eval₂Hom C fun l => if l = i then 1 else X ()

theorem dehom_X_self (i : Fin 2) : dehom R i (X i) = 1 := by simp [dehom]

theorem dehom_X_succ (i : Fin 2) : dehom R i (X (i + 1)) = X () := by
  fin_cases i <;> simp [dehom]

/-- The inverse of `chartHom`: dehomogenise. -/
noncomputable def chartInv (i : Fin 2) : Away 𝒜 (X i) →+* MvPolynomial Unit R :=
  (Localization.awayLift (dehom R i) (X i) (by simp [dehom_X_self])).comp
    (algebraMap (Away 𝒜 (X i)) (Localization.Away (X i)))

theorem chartInv_comp_chartHom (i : Fin 2) :
    (chartInv R i).comp (chartHom R i) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun _ => ?_)
  · simp only [chartInv, chartHom, RingHom.comp_apply, eval₂Hom_C,
      HomogeneousLocalization.algebraMap_apply]
    change Localization.awayLift _ _ _ (Localization.mk (C r) 1) = _
    rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
    simp [dehom]
  · simp only [chartInv, chartHom, RingHom.comp_apply, eval₂Hom_X',
      HomogeneousLocalization.algebraMap_apply, chartCoord, Away.val_mk, RingHom.id_apply]
    rw [Localization.awayLift_mk (dehom R i) (X i) (X (i + 1)) 1 (by simp [dehom_X_self]),
      dehom_X_succ, one_pow, mul_one]

theorem adjoin_X_eq_top :
    Algebra.adjoin (𝒜 0) (Set.range (X : Fin 2 → MvPolynomial (Fin 2) R)) = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  induction a using MvPolynomial.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ (constZero R r)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem chartHom_surjective (i : Fin 2) : Function.Surjective (chartHom R i) := by
  intro z
  have hz : z ∈ (⊤ : Subalgebra (𝒜 0) (Away 𝒜 (X i))) := Algebra.mem_top
  rw [← Away.adjoin_mk_prod_pow_eq_top (X_mem R i) (Fin 2) X (adjoin_X_eq_top R) (fun _ => 1)
    (X_mem R)] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ai, hai, -, rfl⟩ := hx
    refine ⟨X () ^ ai (i + 1), val_injective _ ?_⟩
    simp only [map_pow, chartHom, eval₂Hom_X', val_pow, chartCoord, Away.val_mk,
      Localization.mk_pow]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [smul_eq_mul, mul_one, Fin.sum_univ_two, Fin.prod_univ_two] at hai ⊢
    subst hai
    fin_cases i <;> simp <;> ring
  | algebraMap r =>
    obtain ⟨c, rfl⟩ := (constZero_bijective R).2 r
    exact ⟨C c, by simp [chartHom]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

theorem chartHom_bijective (i : Fin 2) : Function.Bijective (chartHom R i) :=
  ⟨Function.LeftInverse.injective (g := chartInv R i)
    (fun z => by simpa using congrArg (· z) (chartInv_comp_chartHom R i)), chartHom_surjective R i⟩

instance : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin 2) R) :=
  ⟨⟨Set.finite_range X |>.toFinset, by simpa using adjoin_X_eq_top R⟩⟩

/-- The projective line `ℙ¹_R = Proj R[X₀, X₁]` over `Spec R`: its structure morphism. -/
noncomputable def projectiveLineHom : Proj 𝒜 ⟶ Spec (.of R) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (constZero R))

instance : IsIso (CommRingCat.ofHom (constZero R)) :=
  (RingEquiv.ofBijective _ (constZero_bijective R)).toCommRingCatIso.isIso_hom

instance isProper_projectiveLineHom : IsProper (projectiveLineHom R) := by
  unfold projectiveLineHom
  infer_instance

instance smoothOfRelativeDimension_projectiveLineHom :
    SmoothOfRelativeDimension 1 (projectiveLineHom R) := by
  let 𝒰 := Proj.affineOpenCoverOfIrrelevantLESpan 𝒜 X (m := fun _ => 1) (X_mem R)
    (fun _ => one_pos) (irrelevant_le_span R)
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover 𝒰.openCover fun i => ?_
  change SmoothOfRelativeDimension 1
    (Proj.awayι 𝒜 (X i : MvPolynomial (Fin 2) R) (X_mem R i) one_pos ≫ Proj.toSpecZero 𝒜 ≫ _)
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  have e : (fromZeroRingHom 𝒜 _).comp (constZero R) = (chartHom R i).comp C := by
    ext; simp [chartHom]
  rw [e]
  have h := (RingHom.IsStandardSmoothOfRelativeDimension.equiv
    (RingEquiv.ofBijective _ (chartHom_bijective R i))).comp
      (isStandardSmoothOfRelativeDimension_C R)
  rw [zero_add] at h
  exact h

/-- The projective line `ℙ¹_{W(k)} = Proj W(k)[X₀, X₁]` is a lift to `W(k)` of its special fibre
`ℙ¹_{W(k)} ×_{W(k)} Spec k`, the projective line over `k`, with the identity identification. -/
noncomputable def projectiveLineLift (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] :
    Scheme.Hom.CharZeroLift p
      (pullback.snd (projectiveLineHom (WittVector p k)) (wittVectorSpecialPoint p k)) where
  total := Proj (homogeneousSubmodule (Fin 2) (WittVector p k))
  hom := projectiveLineHom (WittVector p k)
  isProper_hom := inferInstance
  smoothOfRelativeDimension_hom := inferInstance
  specialFibreIso := Iso.refl _
  specialFibreIso_hom_comp := Category.id_comp _

/-- The lift `ℙ¹_{W(k)}` of `ℙ¹_k` for `p = 2` and `k` an algebraic closure of `𝔽₂` (the source's
setting: `k` algebraically closed of characteristic `p`). `X` is the special fibre of `ℙ¹_{W(k)}`.
Catalogue: rt-con-lift-curve-positive-characteristic-field-characteristic-0-vi. -/
noncomputable def projectiveLineLiftTwo :
    Scheme.Hom.CharZeroLift 2
      (pullback.snd (projectiveLineHom (WittVector 2 (AlgebraicClosure (ZMod 2))))
        (wittVectorSpecialPoint 2 (AlgebraicClosure (ZMod 2)))) :=
  projectiveLineLift 2 (AlgebraicClosure (ZMod 2))

end RT.Witnesses.AlgebraicGeometry.Curve.CharZeroLift
