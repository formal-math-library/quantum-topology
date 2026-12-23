/-
Tests for first-order differential operators on differential forms.
-/
import Canon.FieldTheory.BV.Fields
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Published3.Manifold.FirstOrderOperator
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for `Published3.IsFirstOrderOperator`

* Examples: the exterior derivative and the product with a fixed form.
* Operators that are not of first order: the second derivative on the line, the value at a point,
  and operators whose coefficients are not smooth.
* Properties: a first-order operator is linear on smooth forms and sends them to smooth forms; its
  commutators with two functions vanish; on a vector space it is given by two smooth functions.
* Link to the library: on functions it is an operator of order one for `BVTheory.IsDiffOpOfOrder`.
-/

namespace Published3

namespace FirstOrderOperatorSanity

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

section Examples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {k l : ℕ}

/-- **The exterior derivative** is a first-order operator. -/
theorem isFirstOrderOperator_extDeriv :
    IsFirstOrderOperator I (M := M) (Manifold.extDeriv I (V := V) (k := k)) := fun x₀ =>
  ⟨fun _ => ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V, 0, contDiffOn_const,
    contDiffOn_const, fun η hη z hz => by
      rw [Manifold.formInChart_extDeriv hη x₀ hz, Pi.zero_apply, zero_apply, add_zero]
      rfl⟩

/-- The exterior product with a fixed smooth form is an operator of order zero. -/
theorem isFirstOrderOperator_wedgeForms {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm I α) :
    IsFirstOrderOperator I fun η : (x : M) → TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ =>
      Manifold.wedgeForms α η := fun x₀ => by
  obtain ⟨B, hB⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt (E := E) (A := ℝ)
    (p := k) (q := l)
  exact ⟨0, fun z => B (Manifold.formInChartB I x₀ α z), contDiffOn_const,
    B.contDiff.comp_contDiffOn (hα x₀), fun η _ z _ => by
      rw [Manifold.WedgeAlgebra.formInChartB_wedgeForms, Pi.zero_apply, zero_apply, zero_add, hB]⟩

variable {L : ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) →
  (x : M) → TangentSpace I x [⋀^Fin l]→L[ℝ] W} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}

/-- A form read in the chart at `x`, at the coordinates of `x`, is the form at `x`. -/
theorem formInChartB_self (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x : M) :
    Manifold.formInChartB I x η (extChartAt I x x) = η x :=
  ContinuousAlternatingMap.ext fun v => Manifold.formInChart_self x η v

/-- The value of a first-order operator at a point depends linearly on the form and its derivative
there, both read in the chart of the point. -/
theorem exists_apply_eq (hL : IsFirstOrderOperator I L) (x : M) :
    ∃ (A : (E →L[ℝ] E [⋀^Fin k]→L[ℝ] V) →L[ℝ] E [⋀^Fin l]→L[ℝ] W)
      (B : (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] E [⋀^Fin l]→L[ℝ] W),
      ∀ η, Manifold.IsSmoothForm I η → L η x =
        A (fderivWithin ℝ (Manifold.formInChartB I x η) (Set.range I) (extChartAt I x x)) +
          B (Manifold.formInChartB I x η (extChartAt I x x)) := by
  obtain ⟨A, B, -, -, h⟩ := hL x
  exact ⟨A (extChartAt I x x), B (extChartAt I x x), fun η hη =>
    (formInChartB_self (L η) x).symm.trans (h η hη _ (mem_extChartAt_target x))⟩

/-- A form multiplied by a function, read in a chart. -/
theorem formInChartB_smul (f : M → ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x : M) :
    Manifold.formInChartB I x (fun y => f y • η y) =
      fun z => f ((extChartAt I x).symm z) • Manifold.formInChartB I x η z := rfl

/-- A smooth form multiplied by a smooth function is smooth. -/
theorem isSmoothForm_smul {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hη : Manifold.IsSmoothForm I η) :
    Manifold.IsSmoothForm I fun y => f y • η y := fun x => by
  rw [formInChartB_smul]
  exact ContDiffOn.smul (contMDiffOn_iff_contDiffOn.1
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))) (hη x)

/-- The derivative of a product of a function and a form, read in a chart. -/
theorem exists_fderivWithin_smul {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    ∃ df : E →L[ℝ] ℝ, ∀ η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V,
      Manifold.IsSmoothForm I η →
      fderivWithin ℝ (Manifold.formInChartB I x fun y => f y • η y) (Set.range I)
        (extChartAt I x x) =
      f x • fderivWithin ℝ (Manifold.formInChartB I x η) (Set.range I) (extChartAt I x x) +
        df.smulRight (Manifold.formInChartB I x η (extChartAt I x x)) := by
  refine ⟨fderivWithin ℝ (f ∘ (extChartAt I x).symm) (Set.range I) (extChartAt I x x),
    fun η hη => ?_⟩
  have h₁ : DifferentiableWithinAt ℝ (f ∘ (extChartAt I x).symm) (Set.range I)
      (extChartAt I x x) :=
    ((contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)) _
      (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin x)).differentiableWithinAt (by simp)
  have h₂ : UniqueDiffWithinAt ℝ (Set.range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (Set.mem_range_self _)
  have h₃ : (f ∘ (extChartAt I x).symm) (extChartAt I x x) = f x :=
    congrArg f (extChartAt_to_inv x)
  rw [← h₃]
  exact fderivWithin_fun_smul h₂ h₁ (hη.differentiableWithinAt x)

/-- **The commutators of a first-order operator with two functions vanish.** -/
theorem commutator_eq_zero (hL : IsFirstOrderOperator I L) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hη : Manifold.IsSmoothForm I η)
    (x : M) : L (fun y => f y • g y • η y) x + f x • g x • L η x =
      f x • L (fun y => g y • η y) x + g x • L (fun y => f y • η y) x := by
  obtain ⟨A, B, h⟩ := exists_apply_eq hL x
  obtain ⟨df, hdf⟩ := exists_fderivWithin_smul (k := k) (V := V) hf x
  obtain ⟨dg, hdg⟩ := exists_fderivWithin_smul (k := k) (V := V) hg x
  have e (f : M → ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
      Manifold.formInChartB I x (fun y => f y • η y) (extChartAt I x x) =
        f x • Manifold.formInChartB I x η (extChartAt I x x) :=
    congrArg (fun y => f y • Manifold.formInChartB I x η (extChartAt I x x)) (extChartAt_to_inv x)
  rw [h _ (isSmoothForm_smul hf (isSmoothForm_smul hg hη)), h _ hη, h _ (isSmoothForm_smul hg hη),
    h _ (isSmoothForm_smul hf hη), hdf _ (isSmoothForm_smul hg hη), hdf _ hη, hdg _ hη, e, e, e,
    e]
  have key (a b : ℝ) (D : E →L[ℝ] E [⋀^Fin k]→L[ℝ] V) (φ : E [⋀^Fin k]→L[ℝ] V) :
      A (a • (b • D + dg.smulRight φ) + df.smulRight (b • φ)) + B (a • b • φ) +
          a • b • (A D + B φ) =
        a • (A (b • D + dg.smulRight φ) + B (b • φ)) +
          b • (A (a • D + df.smulRight φ) + B (a • φ)) := by
    have h₁ : df.smulRight (b • φ) = b • df.smulRight φ := by ext; simp [smul_comm b]
    simp only [h₁, map_add, map_smul, smul_add, smul_comm b a]
    abel
  exact key _ _ _ _

/-- A first-order operator sends smooth forms to smooth forms. -/
theorem isSmoothForm_apply (hL : IsFirstOrderOperator I L) (hη : Manifold.IsSmoothForm I η) :
    Manifold.IsSmoothForm I (L η) := fun x₀ => by
  obtain ⟨A, B, hA, hB, h⟩ := hL x₀
  have hD : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ (Manifold.formInChartB I x₀ η) (Set.range I) z)
      (extChartAt I x₀).target := fun z hz =>
    (((hη x₀ z hz).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin_of_mem hz)).fderivWithin_right I.uniqueDiffOn (by simp)
        (extChartAt_target_subset_range x₀ hz)).mono (extChartAt_target_subset_range x₀)
  exact ((hA.clm_apply hD).add (hB.clm_apply (hη x₀))).congr fun z hz => h η hη z hz

/-- A first-order operator is additive on smooth forms. -/
theorem map_add (hL : IsFirstOrderOperator I L) {θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hη : Manifold.IsSmoothForm I η) (hθ : Manifold.IsSmoothForm I θ) :
    L (η + θ) = L η + L θ := by
  funext x
  obtain ⟨A, B, h⟩ := exists_apply_eq hL x
  have hx : UniqueDiffWithinAt ℝ (Set.range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (Set.mem_range_self _)
  rw [Pi.add_apply, h _ (hη.add hθ), h _ hη, h _ hθ, Manifold.formInChart_add,
    fderivWithin_add hx (hη.differentiableWithinAt x) (hθ.differentiableWithinAt x), Pi.add_apply]
  exact (congrArg₂ (· + ·) (A.map_add _ _) (B.map_add _ _)).trans (add_add_add_comm _ _ _ _)

/-- A first-order operator commutes on smooth forms with multiplication by numbers. -/
theorem map_smul (hL : IsFirstOrderOperator I L) (c : ℝ) (hη : Manifold.IsSmoothForm I η) :
    L (c • η) = c • L η := by
  funext x
  obtain ⟨A, B, h⟩ := exists_apply_eq hL x
  have hx : UniqueDiffWithinAt ℝ (Set.range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (Set.mem_range_self _)
  rw [Pi.smul_apply, h _ (hη.const_smul c), h _ hη, Manifold.formInChart_smul,
    fderivWithin_const_smul hx (hη.differentiableWithinAt x), Pi.smul_apply]
  exact (congrArg₂ (· + ·) (A.map_smul _ _) (B.map_smul _ _)).trans (smul_add _ _ _).symm

/-- A function as a form of degree zero. -/
noncomputable def zeroForm (u : M → V) (x : M) : TangentSpace I x [⋀^Fin 0]→L[ℝ] V :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (u x)

/-- **On functions a first-order operator is a differential operator of order at most one** in the
sense of `BVTheory.IsDiffOpOfOrder`. -/
theorem isDiffOpOfOrder {L : ((x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] V) →
      (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W} (hL : IsFirstOrderOperator I L) :
    BVTheory.IsDiffOpOfOrder I 1 fun (u : M → V) x => L (zeroForm u) x ![] := by
  have hz {u : M → V} (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) :
      Manifold.IsSmoothForm I (zeroForm (I := I) u) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff u).2 hu
  refine ⟨fun u hu => ?_, fun u v hu hv => ?_, fun c u hu => ?_, fun fs hfs hf u hu => ?_⟩
  · refine (Manifold.isSmoothForm_constOfIsEmpty_iff _).1 ?_
    have h := isSmoothForm_apply hL (hz hu)
    rwa [Manifold.eq_constOfIsEmpty (L (zeroForm u))] at h
  · funext x
    exact congrArg (fun η => η x ![]) (map_add hL (hz hu) (hz hv))
  · funext x
    exact congrArg (fun η => η x ![]) (map_smul hL c (hz hu))
  · obtain ⟨f, g, rfl⟩ := List.length_eq_two.1 hfs
    funext x
    have h : L (zeroForm (g • f • u)) x ![] + g x • f x • L (zeroForm u) x ![] =
        g x • L (zeroForm (f • u)) x ![] + f x • L (zeroForm (g • u)) x ![] :=
      congrArg (fun φ => φ ![])
        (commutator_eq_zero hL (hf g (by simp)) (hf f (by simp)) (hz hu) x)
    show L (zeroForm (g • f • u)) x ![] - g x • L (zeroForm (f • u)) x ![] -
      f x • (L (zeroForm (g • u)) x ![] - g x • L (zeroForm u) x ![]) = 0
    rw [eq_sub_of_add_eq h, smul_sub, smul_comm (f x) (g x)]
    abel

end Examples

/-! ### Vector spaces -/

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {k l : ℕ}

/-- On a vector space a form read in a chart is the form itself. -/
theorem formInChartB_vector (η : E → E [⋀^Fin k]→L[ℝ] V) (x : E) :
    Manifold.formInChartB 𝓘(ℝ, E) (M := E) x η = η :=
  Manifold.formInChart_modelSpace _ x η

/-- **On a vector space** a first-order operator is given by two smooth functions `A` and `B`, as
the coefficients of the derivative of a form and of the form itself. -/
theorem isFirstOrderOperator_self_iff
    {L : (E → E [⋀^Fin k]→L[ℝ] V) → E → E [⋀^Fin l]→L[ℝ] W} :
    IsFirstOrderOperator 𝓘(ℝ, E) (M := E) L ↔
      ∃ (A : E → (E →L[ℝ] E [⋀^Fin k]→L[ℝ] V) →L[ℝ] E [⋀^Fin l]→L[ℝ] W)
        (B : E → (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] E [⋀^Fin l]→L[ℝ] W),
        ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
          ∀ η, ContDiff ℝ ∞ η → ∀ z, L η z = A z (fderiv ℝ η z) + B z (η z) := by
  have h₁ (x : E) : (extChartAt 𝓘(ℝ, E) x).target = Set.univ := by
    rw [extChartAt_model_space_eq_id]; rfl
  have h₂ (A : E → (E →L[ℝ] E [⋀^Fin k]→L[ℝ] V) →L[ℝ] E [⋀^Fin l]→L[ℝ] W)
      (B : E → (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] E [⋀^Fin l]→L[ℝ] W) (η : E → E [⋀^Fin k]→L[ℝ] V)
      (x z : E) : Manifold.formInChartB 𝓘(ℝ, E) (M := E) x (L η) z =
        A z (fderivWithin ℝ (Manifold.formInChartB 𝓘(ℝ, E) (M := E) x η) (Set.range 𝓘(ℝ, E)) z) +
          B z (Manifold.formInChartB 𝓘(ℝ, E) (M := E) x η z) ↔
      L η z = A z (fderiv ℝ η z) + B z (η z) := by
    rw [formInChartB_vector, formInChartB_vector, modelWithCornersSelf_coe, Set.range_id,
      fderivWithin_univ]
  constructor
  · intro h
    obtain ⟨A, B, hA, hB, h⟩ := h 0
    rw [h₁, contDiffOn_univ] at hA hB
    exact ⟨A, B, hA, hB, fun η hη z => (h₂ A B η 0 z).1
      (h η ((Manifold.isSmoothForm_self_iff η).2 hη) z (h₁ 0 ▸ Set.mem_univ z))⟩
  · rintro ⟨A, B, hA, hB, h⟩ x
    exact ⟨A, B, hA.contDiffOn, hB.contDiffOn, fun η hη z _ => (h₂ A B η x z).2
      (h η ((Manifold.isSmoothForm_self_iff η).1 hη) z)⟩

end Vector

/-! ### Functions on the line -/

/-- A function on the line as a form of degree zero. -/
noncomputable def lineForm (u : ℝ → ℝ) (x : ℝ) : ℝ [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (u x)

theorem contDiff_lineForm {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lineForm u) :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).contDiff.comp hu

theorem fderiv_lineForm {u : ℝ → ℝ} {x : ℝ} (hu : HasDerivAt u 0 x) :
    fderiv ℝ (lineForm u) x = 0 := by
  have h := ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).toContinuousLinearEquiv
    : ℝ →L[ℝ] ℝ [⋀^Fin 0]→L[ℝ] ℝ).hasFDerivAt.comp x hu.hasFDerivAt
  refine h.fderiv.trans ?_
  ext
  simp

/-- A form of degree zero on the line is determined by its values. -/
theorem contDiff_apply {η : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ fun x => η x ![] := by
  have h : (fun x => η x ![]) =
      (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).symm ∘ η :=
    funext fun x => congrArg (η x) (Subsingleton.elim _ _)
  exact h ▸ (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).symm.contDiff.comp hη

theorem deriv_apply {η : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) (x : ℝ) :
    deriv (fun y => η y ![]) x = fderiv ℝ η x 1 ![] := by
  let e : (ℝ [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).symm.toContinuousLinearEquiv
  have he (φ : ℝ [⋀^Fin 0]→L[ℝ] ℝ) : φ ![] = e φ := congrArg φ (Subsingleton.elim _ _)
  simp only [he]
  exact (e.hasFDerivAt.comp_hasDerivAt x
    (hη.differentiable (by simp) x).hasFDerivAt.hasDerivAt).deriv

/-- **The derivative of functions on the line** is of first order. -/
theorem isFirstOrderOperator_deriv :
    IsFirstOrderOperator 𝓘(ℝ, ℝ) (M := ℝ) (k := 0) (l := 0) (V := ℝ) (W := ℝ) fun η =>
      lineForm (deriv fun y => η y ![]) :=
  isFirstOrderOperator_self_iff.2 ⟨fun _ => ContinuousLinearMap.apply ℝ _ 1, 0, contDiff_const,
    contDiff_const, fun η hη z => ContinuousAlternatingMap.ext fun v => by
      rw [Subsingleton.elim v ![]]
      exact (deriv_apply hη z).trans (by simp)⟩

/-! ### Operators that are not of first order -/

/-- The square of a function is not linear in it. -/
theorem not_isFirstOrderOperator_sq :
    ¬ IsFirstOrderOperator 𝓘(ℝ, ℝ) (M := ℝ) (k := 0) (l := 0) (V := ℝ) (W := ℝ) fun η =>
      lineForm fun x => η x ![] ^ 2 := fun h => by
  have h₁ := map_smul h 2 ((Manifold.isSmoothForm_self_iff (lineForm fun _ => 1)).2
    (contDiff_lineForm contDiff_const))
  have h₂ : ((2 : ℝ) * 1) ^ 2 = 2 * 1 ^ 2 := congrArg (fun φ => φ 0 ![]) h₁
  norm_num at h₂

/-- The second derivative is not of first order: its value at `0` on `x²` is not zero. -/
theorem not_isFirstOrderOperator_deriv_deriv :
    ¬ IsFirstOrderOperator 𝓘(ℝ, ℝ) (M := ℝ) (k := 0) (l := 0) (V := ℝ) (W := ℝ) fun η =>
      lineForm (deriv (deriv fun y => η y ![])) := fun h => by
  obtain ⟨A, B, -, -, h⟩ := isFirstOrderOperator_self_iff.1 h
  have h₁ := h (lineForm fun x => x ^ 2) (contDiff_lineForm (contDiff_id.pow 2)) 0
  have h₂ : lineForm (fun x => x ^ 2) 0 = 0 := by ext; simp [lineForm]
  rw [fderiv_lineForm (by simpa using hasDerivAt_pow 2 (0 : ℝ)), h₂, map_zero, map_zero,
    zero_add] at h₁
  have h₃ : deriv (deriv fun y : ℝ => y ^ 2) 0 = 0 := congrArg (fun φ => φ ![]) h₁
  have h₄ : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by ext; simp
  rw [h₄] at h₃
  simp at h₃

/-- The value at a fixed point is no differential operator. -/
theorem not_isFirstOrderOperator_eval :
    ¬ IsFirstOrderOperator 𝓘(ℝ, ℝ) (M := ℝ) (k := 0) (l := 0) (V := ℝ) (W := ℝ) fun η _ => η 0 :=
  fun h => by
  obtain ⟨A, B, -, -, h⟩ := isFirstOrderOperator_self_iff.1 h
  have h₁ := h (lineForm fun x => (x - 1) ^ 2)
    (contDiff_lineForm ((contDiff_id.sub contDiff_const).pow 2)) 1
  have h₂ : lineForm (fun x => (x - 1) ^ 2) 1 = 0 := by ext; simp [lineForm]
  rw [fderiv_lineForm (by simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).fun_pow 2), h₂,
    map_zero, map_zero, zero_add] at h₁
  have h₃ : ((0 : ℝ) - 1) ^ 2 = 0 := congrArg (fun φ => φ ![]) h₁
  norm_num at h₃

/-- The coefficients have to be smooth: the product with `|x|` is not allowed. -/
theorem not_isFirstOrderOperator_abs_smul :
    ¬ IsFirstOrderOperator 𝓘(ℝ, ℝ) (M := ℝ) (k := 0) (l := 0) (V := ℝ) (W := ℝ) fun η (x : ℝ) =>
      |x| • η x := fun h => by
  have h₁ := contDiff_apply ((Manifold.isSmoothForm_self_iff _).1
    (isSmoothForm_apply h ((Manifold.isSmoothForm_self_iff (lineForm fun _ => 1)).2
      (contDiff_lineForm contDiff_const))))
  have h₂ : ContDiff ℝ ∞ fun x : ℝ => |x| := by
    convert h₁ using 2 with x
    exact (mul_one |x|).symm
  exact not_differentiableAt_abs_zero (h₂.differentiable (by simp) 0)

/-- The coefficients have to be smooth: `|x|` times the derivative is not allowed. -/
theorem not_isFirstOrderOperator_abs_smul_deriv :
    ¬ IsFirstOrderOperator 𝓘(ℝ, ℝ) (M := ℝ) (k := 0) (l := 0) (V := ℝ) (W := ℝ) fun η =>
      lineForm fun x => |x| * deriv (fun y => η y ![]) x := fun h => by
  have h₁ := contDiff_apply ((Manifold.isSmoothForm_self_iff _).1
    (isSmoothForm_apply h ((Manifold.isSmoothForm_self_iff (lineForm fun x => x)).2
      (contDiff_lineForm contDiff_id))))
  have h₂ : ContDiff ℝ ∞ fun x : ℝ => |x| := by
    convert h₁ using 2 with x
    show |x| = |x| * deriv (fun y : ℝ => y) x
    simp
  exact not_differentiableAt_abs_zero (h₂.differentiable (by simp) 0)

end FirstOrderOperatorSanity

end Published3
