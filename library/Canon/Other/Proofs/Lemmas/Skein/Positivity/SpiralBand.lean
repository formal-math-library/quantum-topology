import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Curves
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove

/-!
# Bands round loops

A band is an immersion of the plane in the free points of a marked surface that is periodic with
period two in the first coordinate and otherwise injective. Curves of the plane that advance by an
even number in each unit of time give loops of the surface, whose velocities and double points are
read off in the plane.

## Main definitions

* `Canon.MarkedSurface.LoopBand`: a band.
* `Canon.MarkedSurface.LoopBand.path`: the curve of the surface given by two coordinates.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable (S : MarkedSurface)

/-- An immersion of the plane in the free points, periodic with period two in the first
coordinate and otherwise injective. -/
structure LoopBand where
  /-- The immersion. -/
  toFun : EuclideanSpace ℝ (Fin 2) → S.carrier
  contMDiff : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ toFun
  eq_iff : ∀ z w, toFun z = toFun w ↔ z 1 = w 1 ∧ ∃ k : ℤ, w 0 = z 0 + 2 * k
  mem_freePoints : ∀ z, toFun z ∈ S.freePoints
  injective_mfderiv : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) toFun z)

variable {S}

namespace LoopBand

variable (B : LoopBand S)

/-- The differential of a band, as a linear map of the plane. -/
def differential (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv (𝓡 2) (𝓡∂ 2) B.toFun z

lemma injective_differential (z : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (B.differential z) :=
  B.injective_mfderiv z

/-- The curve of the surface with the given coordinates in the band. -/
def path (x y : ℝ → ℝ) (t : ℝ) : S.carrier := B.toFun (planePoint (x t) (y t))

lemma toFun_eq_iff {a b a' b' : ℝ} :
    B.toFun (planePoint a b) = B.toFun (planePoint a' b') ↔
      b = b' ∧ ∃ k : ℤ, a' = a + 2 * k := by
  rw [B.eq_iff]; simp

lemma toFun_add_two_mul (a b : ℝ) (k : ℤ) :
    B.toFun (planePoint (a + 2 * k) b) = B.toFun (planePoint a b) :=
  (B.toFun_eq_iff.2 ⟨rfl, k, rfl⟩).symm

/-- At translates by even numbers the band has the same differential. -/
lemma differential_eq_of_eq {z w : EuclideanSpace ℝ (Fin 2)} (h : B.toFun z = B.toFun w) :
    B.differential w = B.differential z := by
  obtain ⟨h1, k, hk⟩ := (B.eq_iff z w).1 h
  set d := planePoint (2 * k) 0 with hd
  have hw : w = z + d := plane_ext (by simp [hd, hk]) (by simp [hd, h1])
  have hfun : B.toFun ∘ (fun p => p + d) = B.toFun :=
    funext fun p => ((B.eq_iff p (p + d)).2 ⟨by simp [hd], k, by simp [hd]⟩).symm
  have ht : HasMFDerivAt (𝓡 2) (𝓡 2) (fun p => p + d) z (ContinuousLinearMap.id ℝ _) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id z).add_const d)
  have := ((B.contMDiff (z + d)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z ht
  rw [hfun] at this
  rw [differential, differential, hw, this.mfderiv]
  rfl

variable {x y : ℝ → ℝ} {t : ℝ}

lemma contMDiff_path (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (B.path x y) :=
  B.contMDiff.comp (contDiff_iff_contDiffAt.2 fun _ =>
    contDiffAt_planePoint hx.contDiffAt hy.contDiffAt).contMDiff

/-- A smooth family of coordinates gives a smooth family of curves. -/
lemma contMDiff_path₂ {X Y : ℝ × ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => B.toFun (planePoint (X p) (Y p))) := by
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun p : ℝ × ℝ => planePoint (X p) (Y p)) :=
    (contDiff_iff_contDiffAt.2 fun _ =>
      contDiffAt_planePoint hX.contDiffAt hY.contDiffAt).contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact B.contMDiff.comp h

/-- The velocity of a curve in the band is the image of the derivative of its coordinates. -/
lemma velocity_path (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (t : ℝ) :
    curveVelocityWithin S false (B.path x y) t =
      B.differential (planePoint (x t) (y t)) (planePoint (deriv x t) (deriv y t)) := by
  have hd : HasDerivAt (fun u => planePoint (x u) (y u)) (planePoint (deriv x t) (deriv y t)) t :=
    SmoothDisc.hasDerivAt_planePoint (hx.differentiable (by simp) t).hasDerivAt
      (hy.differentiable (by simp) t).hasDerivAt
  have h := ((B.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt)
  rw [curveVelocityWithin, show paramDomain false = univ from rfl, mfderivWithin_univ,
    show B.path x y = B.toFun ∘ fun u => planePoint (x u) (y u) from rfl, h.mfderiv]
  refine congrArg (B.differential _) ?_
  exact one_smul ℝ _

lemma velocity_path_ne_zero (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (h : deriv x t ≠ 0 ∨ deriv y t ≠ 0) : curveVelocityWithin S false (B.path x y) t ≠ 0 := by
  rw [B.velocity_path hx hy]
  intro e
  have := B.injective_differential _ (e.trans (map_zero _).symm)
  rcases h with h | h
  · exact h (by simpa using congrArg (· 0) this)
  · exact h (by simpa using congrArg (· 1) this)

/-- Velocities at one point are independent when the derivatives of the coordinates are. -/
lemma linearIndependent_velocity {x' y' : ℝ → ℝ} {t' : ℝ} (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hx' : ContDiff ℝ ∞ x') (hy' : ContDiff ℝ ∞ y')
    (he : B.path x y t = B.path x' y' t')
    (h : deriv x t * deriv y' t' - deriv y t * deriv x' t' ≠ 0) :
    LinearIndependent ℝ ![curveVelocityWithin S false (B.path x y) t,
      curveVelocityWithin S false (B.path x' y') t'] := by
  rw [B.velocity_path hx hy, B.velocity_path hx' hy',
    B.differential_eq_of_eq (z := planePoint (x t) (y t)) (w := planePoint (x' t') (y' t')) he]
  rw [LinearIndependent.pair_iff]
  intro a b hab
  rw [← map_smul, ← map_smul, ← map_add,
    ← map_zero (B.differential (planePoint (x t) (y t)))] at hab
  have h0 := B.injective_differential _ hab
  have h1 : a * deriv x t + b * deriv x' t' = 0 := by simpa using congrArg (· 0) h0
  have h2 : a * deriv y t + b * deriv y' t' = 0 := by simpa using congrArg (· 1) h0
  exact ⟨(mul_eq_zero.1 (show a * (deriv x t * deriv y' t' - deriv y t * deriv x' t') = 0 by
      linear_combination deriv y' t' * h1 - deriv x' t' * h2)).resolve_right h,
    (mul_eq_zero.1 (show b * (deriv x t * deriv y' t' - deriv y t * deriv x' t') = 0 by
      linear_combination -deriv y t * h1 + deriv x t * h2)).resolve_right h⟩

/-- A loop in the band is a transverse multicurve when it is regular, the two directions at each
double point are independent and it has no triple point. -/
lemma isTransverseMulticurve_path {n : ℕ} (X Y : Fin n → ℝ → ℝ) (d : Fin n → ℤ)
    (hX : ∀ i, ContDiff ℝ ∞ (X i)) (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hXper : ∀ i t, X i (t + 1) = X i t + 2 * d i) (hYper : ∀ i, Function.Periodic (Y i) 1)
    (hreg : ∀ i t, deriv (X i) t ≠ 0 ∨ deriv (Y i) t ≠ 0)
    (hpair : ∀ i j s t, B.path (X i) (Y i) s = B.path (X j) (Y j) t →
      (i = j ∧ ∃ k : ℤ, t = s + k) ∨
        deriv (X i) s * deriv (Y j) t - deriv (Y i) s * deriv (X j) t ≠ 0)
    (htriple : ∀ i j k r s t, B.path (X i) (Y i) r = B.path (X j) (Y j) s →
      B.path (X j) (Y j) s = B.path (X k) (Y k) t →
      (i = j ∧ ∃ m : ℤ, s = r + m) ∨ (j = k ∧ ∃ m : ℤ, t = s + m) ∨
        (i = k ∧ ∃ m : ℤ, t = r + m)) :
    IsTransverseMulticurve S (fun _ : Fin n => false) fun i => B.path (X i) (Y i) := by
  refine ⟨fun i _ t => ?_, fun i => (B.contMDiff_path (hX i) (hY i)).contMDiffOn,
    fun i t _ => B.velocity_path_ne_zero (hX i) (hY i) (hreg i t), fun i h => absurd h (by simp),
    fun i t _ => B.mem_freePoints _, fun i j s _ t _ he hne =>
      B.linearIndependent_velocity (hX i) (hY i) (hX j) (hY j) he
        ((hpair i j s t he).resolve_left hne),
    fun i j k r _ s _ t _ h1 h2 => htriple i j k r s t h1 h2, fun i j h => absurd h (by simp)⟩
  show B.toFun (planePoint (X i (t + 1)) (Y i (t + 1))) = _
  rw [hXper, hYper, B.toFun_add_two_mul]
  rfl

end LoopBand

end Canon.MarkedSurface

end
