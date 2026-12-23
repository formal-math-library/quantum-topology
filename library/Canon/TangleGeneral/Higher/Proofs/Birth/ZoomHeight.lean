import Canon.TangleGeneral.Higher.Proofs.Birth.Normalise
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldSet

/-!
# Heights of zoomed charts

A zoom by a positive size for each coordinate reads a birth chart in coordinates rescaled by the
sizes of its rows, moved along the axis, and the last time in a unit of its own.  The height stays
an axis function, with the Hessian pulled back and divided by this unit.

## Main definitions

* `TangleGeneral.Higher.zoomCoords`, `zoomRatio`: the coordinates and their sizes.
* `TangleGeneral.Higher.zoomHeight`: the height in them.

## Main results

* `TangleGeneral.Higher.fderiv_zoomHeight`: its derivatives.
* `TangleGeneral.Higher.isAxisFunction_zoomHeight`: **the fold is kept.**
-/

open Set CobordismGeneral HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)}

/-- The coordinates of a zoomed chart. -/
def zoomCoords (p : Fin (n + 1)) (x₀ : ℝ) (ρ : Fin (n + 1) → ℝ)
    (q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ)) : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) :=
  (Pi.single p x₀ + ρ * q.1, q.2)

/-- The sizes of the coordinates of a chart zoomed by the sizes `a`: the rows up to the axis are
read again, the other coordinates are kept. -/
def zoomRatio (p : Fin (n + 1)) (a : Fin (k + (n + 1)) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : i ≤ p ∧ (p : ℕ) + 1 ≤ n + i then
    a ⟨k + n + i - ((p : ℕ) + 1), by have := h.2; have := Fin.le_def.1 h.1; omega⟩
  else 1

/-- They are positive. -/
theorem zoomRatio_pos {a : Fin (k + (n + 1)) → ℝ} (ha : ∀ i, 0 < a i) (i : Fin (n + 1)) :
    0 < zoomRatio p a i := by
  unfold zoomRatio
  split_ifs
  exacts [ha _, one_pos]

/-- The size along the axis. -/
theorem zoomRatio_self (hn : 1 ≤ n) (a : Fin (k + (n + 1)) → ℝ) :
    zoomRatio p a p = a (axisDir k n) := by
  rw [zoomRatio, dif_pos ⟨le_rfl, by omega⟩]
  exact congrArg a (Fin.ext (by simp [axisDir]; omega))

/-- The point moved on the axis. -/
theorem single_add_mul_single (p : Fin (n + 1)) (x₀ : ℝ) (ρ : Fin (n + 1) → ℝ) (Y : ℝ) :
    Pi.single p x₀ + ρ * Pi.single p Y = (Pi.single p (x₀ + ρ p * Y) : Fin (n + 1) → ℝ) := by
  ext i
  rcases eq_or_ne i p with rfl | h <;> simp [*]

/-- The height of the zoomed chart: moved by `η` and divided by `A`. -/
def zoomHeight (p : Fin (n + 1)) (x₀ η A : ℝ) (ρ : Fin (n + 1) → ℝ)
    (F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ) (q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  (F (zoomCoords p x₀ ρ q) - η) / A

section Height

variable {x₀ η A : ℝ} {ρ : Fin (n + 1) → ℝ} {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ}
  {w : Fin 1 → ℝ}

/-- The coordinates are a change of the coordinates. -/
theorem contDiff_zoomCoords : ContDiff ℝ ∞ (zoomCoords (n := n) p x₀ ρ) :=
  ((contDiff_const (c := (Pi.single p x₀ : Fin (n + 1) → ℝ))).add
    ((contDiff_const (c := ρ)).mul contDiff_fst)).prodMk contDiff_snd

/-- The height is smooth. -/
theorem contDiff_zoomHeight (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (zoomHeight p x₀ η A ρ F) :=
  ((hF.comp contDiff_zoomCoords).sub contDiff_const).div_const A

/-- Its derivatives at each parameter. -/
theorem fderiv_zoomHeight (hF : ContDiff ℝ 2 fun x ↦ F (x, w)) (x u v : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun x ↦ zoomHeight p x₀ η A ρ F (x, w)) x v =
        A⁻¹ * fderiv ℝ (fun x ↦ F (x, w)) (Pi.single p x₀ + ρ * x) (ρ * v) ∧
      fderiv ℝ (fderiv ℝ fun x ↦ zoomHeight p x₀ η A ρ F (x, w)) x u v =
        A⁻¹ * fderiv ℝ (fderiv ℝ fun x ↦ F (x, w)) (Pi.single p x₀ + ρ * x) (ρ * u) (ρ * v) := by
  let R : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ρ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i
  set T := fun x : Fin (n + 1) → ℝ ↦ Pi.single p x₀ + ρ * x
  have hR : ∀ u, R u = ρ * u := fun u ↦ rfl
  have hT : ∀ x, HasFDerivAt T R x := fun x ↦ R.hasFDerivAt.const_add (Pi.single p x₀)
  have h₁ : ∀ x, HasFDerivAt (fun x ↦ zoomHeight p x₀ η A ρ F (x, w))
      (A⁻¹ • (fderiv ℝ (fun x ↦ F (x, w)) (T x)).comp R) x := fun x ↦ by
    show HasFDerivAt (fun x ↦ (F (T x, w) - η) / A) _ x
    simp only [div_eq_inv_mul]
    exact ((((hF.differentiable (by simp)) (T x)).hasFDerivAt.comp x (hT x)).sub_const η).const_mul
      A⁻¹
  refine ⟨by rw [(h₁ x).fderiv]; rfl, ?_⟩
  rw [show fderiv ℝ (fun x ↦ zoomHeight p x₀ η A ρ F (x, w)) =
    fun x ↦ A⁻¹ • (fderiv ℝ (fun x ↦ F (x, w)) (T x)).comp R from
    funext fun x ↦ (h₁ x).fderiv]
  have h := ((((hF.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) (T x)).hasFDerivAt.comp
    x (hT x)).clm_comp (hasFDerivAt_const R x)
  refine (congrArg (fun L ↦ L u v) (h.const_smul A⁻¹).fderiv).trans ?_
  simp [hR, T]

/-- **The profile** of the zoomed chart. -/
theorem axisRestriction_zoomHeight :
    axisRestriction (fun x ↦ zoomHeight p x₀ η A ρ F (x, w)) p =
      fun Y ↦ A⁻¹ * (axisRestriction (fun x ↦ F (x, w)) p (x₀ + ρ p * Y) - η) := by
  funext Y
  simp only [axisRestriction, zoomHeight, zoomCoords, single_add_mul_single, div_eq_inv_mul]

/-- Its higher derivatives along the axis. -/
theorem iteratedDeriv_zoomHeight {m : ℕ} (hF : ContDiff ℝ (m + 1 : ℕ) fun x ↦ F (x, w)) (Y : ℝ) :
    iteratedDeriv (m + 1) (axisRestriction (fun x ↦ zoomHeight p x₀ η A ρ F (x, w)) p) Y =
      A⁻¹ * ρ p ^ (m + 1) *
        iteratedDeriv (m + 1) (axisRestriction (fun x ↦ F (x, w)) p) (x₀ + ρ p * Y) := by
  set G := axisRestriction (fun x ↦ F (x, w)) p
  have hG : ContDiff ℝ (m + 1 : ℕ) G :=
    hF.comp (contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) _ p)
  rw [axisRestriction_zoomHeight, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (f := fun Z ↦ G (x₀ + Z) - η)
      ((hG.comp (contDiff_const.add contDiff_id)).sub contDiff_const),
    iteratedDeriv_succ', deriv_sub_const_fun, ← iteratedDeriv_succ', iteratedDeriv_comp_const_add]
  ring

/-- **The fold is kept.** -/
theorem isAxisFunction_zoomHeight (hF : ContDiff ℝ 3 fun x ↦ F (x, w))
    (h : IsAxisFunction (fun x ↦ F (x, w)) p) (hρ : ∀ i, 0 < ρ i) (hA : 0 < A) :
    IsAxisFunction (fun x ↦ zoomHeight p x₀ η A ρ F (x, w)) p := by
  have key := fun x u v ↦ fderiv_zoomHeight (p := p) (x₀ := x₀) (η := η) (A := A) (ρ := ρ)
    (hF.of_le (by norm_num)) x u v
  have hne : ∀ {v : Fin (n + 1) → ℝ}, v ≠ 0 → ρ * v ≠ 0 := fun hv e ↦
    hv (funext fun i ↦ by simpa [(hρ i).ne'] using congrFun e i)
  refine ⟨fun x v hv hz ↦ ?_, fun x v hv hz ↦ ?_, fun Y v hv ↦ ?_, fun Y ↦ ?_⟩
  · rw [(key x v v).2]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hA) (h.neg _ _ (hne hv) fun i hi ↦ by simp [hz i hi])
  · rw [(key x v v).2]
    exact mul_pos (inv_pos.2 hA) (h.pos _ _ (hne hv) fun i hi ↦ by simp [hz i hi])
  · rw [(key _ v v).1, single_add_mul_single, h.axis _ _ (by simp [hv]), mul_zero]
  · rw [iteratedDeriv_zoomHeight (m := 2) (by exact_mod_cast hF)]
    exact mul_pos (mul_pos (inv_pos.2 hA) (pow_pos (hρ p) 3)) (h.third _)

end Height

end TangleGeneral.Higher
