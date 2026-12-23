import Canon.TangleGeneral.Higher.Proofs.Birth.AlongAxis
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightFold

/-!
# Straight members of births

A straight member of a birth has affine positions over the axis, one map across it, and as height a
straight height in coordinates adapted to its form.  It is a sheet over an axis, so an aligned birth
chart on all coordinates, and its height is its own profile and form across the axis.  The forms,
rows, axes, profiles and positions may depend smoothly on the parameters, so a straight move at a
time which is smooth in the parameters is such a member.

## Main definitions

* `TangleGeneral.Higher.straightSheetHeight`: the height.
* `TangleGeneral.Higher.affineBase c e`: the positions on the axis.

## Main results

* `TangleGeneral.Higher.axisQuadratic_straightSheetHeight`: it is its own profile and form.
* `TangleGeneral.Higher.isAxisSheet_straight`: **the straight members.**
-/

open Matrix Set
open CobordismGeneral (IsAxisFunction single_eq_smul)
open CobordismGeneral.Generation (axisCross axisCross_self single_add_axisCross)
open scoped ContDiff

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l j d : ℕ} {p : Fin (n + 1)}

/-- Affine positions on the axis. -/
def affineBase (c e : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ) (z : ℝ × (Fin (l + 1) → ℝ)) :
    Fin (k + n) → ℝ :=
  c z.2 + z.1 • e z.2

/-- The height of a straight member: a straight height in the coordinates `T`. -/
def straightSheetHeight (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ) (r : (Fin (l + 1) → ℝ) → Fin d → ℝ)
    (H : (Fin (l + 1) → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (T : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin d → ℝ))
    (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  straightHeight (fun X ↦ μ (X, q.2)) (r q.2) (H q.2) (T q.2 q.1)

variable {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ} {r : (Fin (l + 1) → ℝ) → Fin d → ℝ}
  {H : (Fin (l + 1) → ℝ) → Matrix (Fin d) (Fin d) ℝ}
  {T : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin d → ℝ)}

/-- **The height is its own restriction and form across the axis**, where the form kills the axis
and the row of the profile reads it alone. -/
theorem axisQuadratic_straightSheetHeight (hμ : ∀ w, ContDiff ℝ 3 fun X ↦ μ (X, w))
    (hH : ∀ w, (H w)ᵀ = H w) (hker : ∀ w, H w *ᵥ T w (Pi.single p 1) = 0)
    (hr : ∀ w v, v p = 0 → r w ⬝ᵥ T w v = 0) :
    axisQuadratic p (straightSheetHeight μ r H T) = straightSheetHeight μ r H T := by
  funext q
  obtain ⟨x, w⟩ := q
  have hkill : ∀ u, T w (Pi.single p 1) ⬝ᵥ H w *ᵥ u = 0 := fun u ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, hker, zero_dotProduct]
  have hx : T w x = T w (axisCross p x) + x p • T w (Pi.single p 1) := by
    conv_lhs => rw [← single_add_axisCross p x, single_eq_smul, map_add, map_smul]
    exact add_comm _ _
  have hc := hr w _ (axisCross_self p x)
  simp only [axisQuadratic, axisForm, straightSheetHeight, _root_.smul_apply,
    ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
  rw [(fderiv_straightHeight_comp (hμ w) (hH w) (T w) _ _ _).2, hc, straightHeight, straightHeight,
    single_eq_smul, map_smul, hx]
  simp [hc, mulVec_add, mulVec_smul, hker, hkill]

variable {B R : (Fin (l + 1) → ℝ) → Matrix (Fin j) (Fin d) ℝ} {x₀ : (Fin (l + 1) → ℝ) → ℝ}
  {c e : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {L : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {σ : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ}

/-- **A straight member is a sheet over the axis**: aligned forms allowed by a slope, coordinates
adapted to them, inflected profiles and affine positions whose rows read the coordinates. -/
theorem isAxisSheet_straight (hn : 0 < n) (hμs : ContDiff ℝ ∞ μ) (hrs : ContDiff ℝ ∞ r)
    (hHs : ∀ a b, ContDiff ℝ ∞ fun w ↦ H w a b) (hTs : ContDiff ℝ ∞ T)
    (hH : ∀ w, IsAlignedBirthForm (B w) (T w (Pi.single p 1)) (H w))
    (hS : ∀ w, IsSlopeForm (R w) (B w) (H w))
    (hv : ∀ w, rowProjection (B w) *ᵥ T w (Pi.single p 1) = T w (Pi.single p 1))
    (hμ : ∀ w, IsInflectedProfile (fun X ↦ μ (X, w)) (x₀ w))
    (hT : ∀ w, Function.Injective (T w))
    (hlow : ∀ w v, (∀ i, p ≤ i → v i = 0) → rowProjection (B w) *ᵥ T w v = T w v)
    (hhigh : ∀ w v, (∀ i, i ≤ p → v i = 0) → R w *ᵥ T w v = 0)
    (hr : ∀ w v, v p = 0 → r w ⬝ᵥ T w v = 0) (hrv : ∀ w, 0 < r w ⬝ᵥ T w (Pi.single p 1))
    (hc : ContDiff ℝ ∞ c) (he : ContDiff ℝ ∞ e) (hL : ContDiff ℝ ∞ L)
    (hinj : ∀ w v, v p = 0 → L w v = 0 → v = 0) (hσ : ContDiff ℝ ∞ σ) (hσp : ∀ z, σ z p = 0)
    (hbase : ∀ z, ∀ i : Fin (n + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i) (a : Fin (k + n)),
      (a : ℕ) = k + n + i - ((p : ℕ) + 1) →
        affineBase c e z a = (if i = p then z.1 else 0) + σ z i)
    (hcross : ∀ w v, v p = 0 → ∀ i : Fin (n + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i)
      (a : Fin (k + n)), (a : ℕ) = k + n + i - ((p : ℕ) + 1) → L w v a = v i) :
    IsAxisSheet p (affineBase c e) (fun z ↦ L z.2) (straightSheetHeight μ r H T) σ where
  pos := hn
  contDiff_base := (hc.comp contDiff_snd).add (contDiff_fst.smul (he.comp contDiff_snd))
  contDiff_cross := hL.comp contDiff_snd
  eq_zero z := hinj z.2
  contDiff_height := contDiff_straightHeight_family hμs hrs hHs hTs
  isAxisFunction w := (hH w).isAxisFunction_straightHeight (hS w) (hv w) (hμ w) (hT w) rfl
    (hlow w) (hhigh w) (hr w) (hrv w)
  contDiff_shift := hσ
  shift_axis := hσp
  base_row := hbase
  cross_row z := hcross z.2

end TangleGeneral.Higher
