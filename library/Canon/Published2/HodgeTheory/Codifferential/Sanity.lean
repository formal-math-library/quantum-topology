/-
Tests for the Hodge Laplacian and for harmonic forms.
-/
import Canon.Lemmas.Links2.HodgeTheory.ClosedManifold
import Canon.Lemmas.Links2.HodgeTheory.Euclidean
import Canon.Published2.HodgeTheory.Codifferential
import Canon.Published3.Manifold.Codifferential.Sanity

/-!
# Tests for `Published2.HodgeTheory.hodgeLaplacian` and `Published2.HodgeTheory.IsHarmonic`

* The Laplacian does not depend on the orientation.
* On Euclidean three-space the Laplacian of a function is minus the sum of the second partial
  derivatives, and that of a one-form acts on the coefficients.
* A function on Euclidean three-space is harmonic when it is a harmonic function in the sense of
  calculus: the coordinate `x₀` is, although its derivative does not vanish, and `x₀²` is not.
* On a closed manifold the harmonic forms are the closed and coclosed ones.
-/

namespace Published2.HodgeTheorySanity

open HodgeTheory
open Published3.EuclideanStar (E3 e)
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
  (o : Manifold.Orientation I M) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Laplacian does not depend on the orientation. -/
theorem hodgeLaplacian_neg_orientation : ∀ {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V),
    hodgeLaplacian g (-o) η = hodgeLaplacian g o η
  | 0, _ => Published3.codifferential_neg_orientation g o _
  | _ + 1, _ => by
    rw [hodgeLaplacian, hodgeLaplacian, Published3.codifferential_neg_orientation,
      Published3.codifferential_neg_orientation]

end General

/-! ### Closed manifolds -/

/-- On a closed manifold a form is harmonic if and only if it is smooth with `dη = 0` and
`d ⋆η = 0`. -/
theorem isHarmonic_iff_closed_coclosed {n k : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (o : Manifold.Orientation (𝓡 n) M)
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    IsHarmonic g o η ↔ Manifold.IsSmoothForm (𝓡 n) η ∧ Manifold.extDeriv (𝓡 n) η = 0 ∧
      Manifold.extDeriv (𝓡 n) (Manifold.hodgeStar g o (n - k) η) = 0 :=
  isHarmonic_iff_mem_harmonicForms g o η

/-! ### Euclidean space -/

noncomputable section

/-- On Euclidean three-space the Laplacian of a smooth function is minus the sum of its second
partial derivatives. -/
theorem hodgeLaplacian_function {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : E3) :
    hodgeLaplacian (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3)
        (fun y : E3 => ContinuousAlternatingMap.constOfIsEmpty ℝ E3 (Fin 0) (f y)) x ![] =
      -∑ i, fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e i) := by
  have hs := (Manifold.isSmoothForm_constOfIsEmpty_iff (I := 𝓡 3) f).2 hf.contMDiff
  have hd (y v : E3) := (Manifold.extDeriv_constOfIsEmpty_apply (I := 𝓡 3) f y
    (hf.contMDiff.mdifferentiable (by simp) y) v).trans
      (congrArg (fun L : E3 →L[ℝ] ℝ => L v) mfderiv_eq_fderiv)
  exact (codifferential_one_form hs.extDeriv x).trans
    (congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
      congrArg (fun F : E3 → ℝ => fderiv ℝ F x (e i)) (funext fun y => hd y (e i))))

/-- A function on Euclidean three-space is a harmonic form if and only if it is smooth and the sum
of its second partial derivatives vanishes. -/
theorem isHarmonic_function_iff (f : E3 → ℝ) :
    IsHarmonic (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3)
        (fun y : E3 => ContinuousAlternatingMap.constOfIsEmpty ℝ E3 (Fin 0) (f y)) ↔
      ContDiff ℝ ∞ f ∧ ∀ x, ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e i) = 0 := by
  constructor
  · intro h
    have hf : ContDiff ℝ ∞ f :=
      ((Manifold.isSmoothForm_constOfIsEmpty_iff f).1 h.isSmoothForm).contDiff
    refine ⟨hf, fun x => neg_eq_zero.1 ?_⟩
    rw [← hodgeLaplacian_function hf, h.hodgeLaplacian_eq_zero]
    rfl
  · rintro ⟨hf, h⟩
    refine ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff f).2 hf.contMDiff, ?_⟩
    funext x
    ext v
    rw [Subsingleton.elim v ![]]
    exact (hodgeLaplacian_function hf x).trans (neg_eq_zero.2 (h x))

/-- The first coordinate of Euclidean three-space is harmonic, although it is not a closed form. -/
theorem isHarmonic_coordinate :
    IsHarmonic (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3)
        (fun y : E3 => ContinuousAlternatingMap.constOfIsEmpty ℝ E3 (Fin 0) (y 0)) ∧
      Manifold.extDeriv (𝓡 3)
        (fun y : E3 => ContinuousAlternatingMap.constOfIsEmpty ℝ E3 (Fin 0) (y 0)) ≠ 0 := by
  have hc : ContDiff ℝ ∞ fun x : E3 => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  refine ⟨(isHarmonic_function_iff _).2 ⟨hc, fun x => ?_⟩, fun h => ?_⟩
  · simp only [Published3.EuclideanStar.fderiv_coord]
    simp
  · have h1 := (Manifold.extDeriv_constOfIsEmpty_apply (fun x : E3 => x 0) 0
      (hc.contMDiff.mdifferentiable (by simp) 0) (e 0)).symm.trans
        (congrArg (fun ζ : E3 [⋀^Fin 1]→L[ℝ] ℝ => ζ ![e 0]) (congrFun h 0))
    rw [mfderiv_eq_fderiv] at h1
    have h2 : (e 0 : E3) 0 = 0 :=
      ((Published3.EuclideanStar.fderiv_coord 0 (e 0)).symm.trans h1).trans rfl
    simp at h2

/-- The square of the first coordinate is not harmonic: its Laplacian is `-2`. -/
theorem hodgeLaplacian_sq (x : E3) :
    hodgeLaplacian (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3)
      (fun y : E3 => ContinuousAlternatingMap.constOfIsEmpty ℝ E3 (Fin 0) (y 0 ^ 2)) x ![] = -2 := by
  have hp (y : E3) : HasFDerivAt (fun x : E3 => x 0) (EuclideanSpace.proj (𝕜 := ℝ) 0) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have hc : ContDiff ℝ ∞ fun x : E3 => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 (y v : E3) : fderiv ℝ (fun x : E3 => x 0 ^ 2) y v = 2 * v 0 * y 0 := by
    rw [((hp y).pow 2).fderiv]
    simp
    ring
  rw [hodgeLaplacian_function (hc.pow 2)]
  simp only [h1]
  have h2 (i : Fin 3) : fderiv ℝ (fun y : E3 => 2 * (e i : E3) 0 * y 0) x (e i) =
      2 * (e i : E3) 0 * (e i : E3) 0 := by
    rw [((hp x).const_mul _).fderiv]
    rfl
  simp only [h2]
  simp

/-- The square of the first coordinate is not harmonic. -/
theorem not_isHarmonic_sq :
    ¬ IsHarmonic (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3)
      (fun y : E3 => ContinuousAlternatingMap.constOfIsEmpty ℝ E3 (Fin 0) (y 0 ^ 2)) := fun h => by
  have h1 := (hodgeLaplacian_sq 0).symm.trans
    (congrArg (fun ζ : E3 [⋀^Fin 0]→L[ℝ] ℝ => ζ ![]) (congrFun h.hodgeLaplacian_eq_zero 0))
  exact absurd (h1.trans rfl : (-2 : ℝ) = 0) (by norm_num)

/-- The function with the value one at the origin and zero elsewhere is not harmonic, because it is
not smooth. -/
theorem not_isHarmonic_point :
    ¬ IsHarmonic (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3)
      (fun y : E3 => ContinuousAlternatingMap.constOfIsEmpty ℝ E3 (Fin 0)
        (Set.indicator {0} (fun _ => (1 : ℝ)) y)) := by
  intro h
  have h1 := ((Manifold.isSmoothForm_constOfIsEmpty_iff _).1 h.isSmoothForm).continuous
  have h2 := isOpen_Ioi (a := (0 : ℝ)) |>.preimage h1
  have h3 : Set.indicator {0} (fun _ => (1 : ℝ)) ⁻¹' Set.Ioi 0 = ({0} : Set E3) := by
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [h3] at h2
  exact not_isOpen_singleton _ h2

/-- The coefficients of a smooth one-form on Euclidean three-space are smooth. -/
theorem contDiff_coefficient {η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) (i : Fin 3) : ContDiff ℝ ∞ fun y => η y ![e i] :=
  ((ContinuousAlternatingMap.apply ℝ E3 ℝ ![e i]).contDiff (n := ∞)).comp
    ((Manifold.isSmoothForm_self_iff (E := E3) (V := ℝ) (k := 1) η).1 hη)

/-- On Euclidean three-space the Laplacian of a smooth one-form is minus the sum of the second
partial derivatives of its coefficients. -/
theorem hodgeLaplacian_one_form {η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) (x : E3) (i : Fin 3) :
    hodgeLaplacian (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3) η x ![e i] =
      -∑ j, fderiv ℝ (fun y => fderiv ℝ (fun z => η z ![e i]) y (e j)) x (e j) := by
  have hc (k : Fin 3) : ContDiff ℝ ∞ fun y => η y ![e k] := contDiff_coefficient hη k
  have hcd (k l : Fin 3) : ContDiff ℝ ∞ fun y => fderiv ℝ (fun z => η z ![e k]) y (e l) :=
    ((hc k).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdiff (k l : Fin 3) (y : E3) :
      DifferentiableAt ℝ (fun y => fderiv ℝ (fun z => η z ![e k]) y (e l)) y :=
    (hcd k l).differentiable (by simp) y
  -- the codifferential as a function
  have hδ : Published3.codifferential (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3)
      η = fun y : E3 => ContinuousAlternatingMap.constOfIsEmpty ℝ E3 (Fin 0)
        (-∑ j, fderiv ℝ (fun z => η z ![e j]) y (e j)) := by
    funext y
    ext v
    rw [Subsingleton.elim v ![]]
    exact codifferential_one_form hη y
  have hf : ContDiff ℝ ∞ fun y => -∑ j, fderiv ℝ (fun z => η z ![e j]) y (e j) :=
    (ContDiff.sum fun j _ => hcd j j).neg
  have h1 : Manifold.extDeriv (𝓡 3) (Published3.codifferential (Riemannian.flatMetric E3)
      (Manifold.Orientation.euclidean 3) η) x ![e i] =
        -∑ j, fderiv ℝ (fun y => fderiv ℝ (fun z => η z ![e j]) y (e j)) x (e i) := by
    rw [hδ]
    refine (Manifold.extDeriv_constOfIsEmpty_apply _ x
      (hf.contMDiff.mdifferentiable (by simp) x) (e i)).trans ?_
    rw [mfderiv_eq_fderiv]
    have h := (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (hdiff j j x).hasFDerivAt).neg.fderiv
    refine (congrArg (fun L : E3 →L[ℝ] ℝ => L (e i)) h).trans ?_
    simp
  have h2 : Published3.codifferential (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3)
      (Manifold.extDeriv (𝓡 3) η) x ![e i] =
        -∑ j, (fderiv ℝ (fun y => fderiv ℝ (fun z => η z ![e i]) y (e j)) x (e j) -
          fderiv ℝ (fun y => fderiv ℝ (fun z => η z ![e j]) y (e i)) x (e j)) := by
    refine (codifferential_two_form hη.extDeriv x i).trans
      (congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_))
    have h3 : (fun y => Manifold.extDeriv (𝓡 3) η y ![e j, e i]) = fun y =>
        fderiv ℝ (fun z => η z ![e i]) y (e j) - fderiv ℝ (fun z => η z ![e j]) y (e i) :=
      funext fun y => extDeriv_one_form hη y i j
    refine (congrArg (fun F : E3 → ℝ => fderiv ℝ F x (e j)) h3).trans ?_
    exact congrArg (fun L : E3 →L[ℝ] ℝ => L (e j))
      ((hdiff i j x).hasFDerivAt.sub (hdiff j i x).hasFDerivAt).fderiv
  have hsymm (j : Fin 3) : fderiv ℝ (fun y => fderiv ℝ (fun z => η z ![e j]) y (e j)) x (e i) =
      fderiv ℝ (fun y => fderiv ℝ (fun z => η z ![e j]) y (e i)) x (e j) := by
    have h := ((hc j).contDiffAt (x := x)).isSymmSndFDerivAt
      (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    have hd : DifferentiableAt ℝ (fderiv ℝ fun z => η z ![e j]) x :=
      ((hc j).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using h (e i) (e j)
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  simp only [hsymm, Finset.sum_sub_distrib]
  ring

end

end Published2.HodgeTheorySanity
