import Mathlib.LinearAlgebra.Matrix.ToLin
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Torus.AngleLink
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# Linear automorphisms of the torus

An integral matrix of determinant one acts on the torus preserving orientation, and the induced
automorphism of the skein algebra moves the curve classes by the matrix.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Module

namespace Canon.Skein.Torus

/-- The map of the torus given by the integral matrix `!![a, b; c, d]`. -/
def linearMap (a b c d : ℤ) (z : Torus) : Torus := (z.1 ^ a * z.2 ^ b, z.1 ^ c * z.2 ^ d)

/-- The same matrix acting on angle coordinates. -/
def angleLinear (a b c d : ℤ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  ((a : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (b : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((c : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

variable {a b c d : ℤ}

lemma linearMap_angleMap (v : ℝ × ℝ) :
    linearMap a b c d (angleMap 1 v) = angleMap 1 (angleLinear a b c d v) := by
  simp [linearMap, angleMap, angleLinear, Circle.exp_add]

lemma contMDiff_linearMap : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (linearMap a b c d) :=
    by
  have hz : ∀ n : ℤ, ContMDiff (𝓡 1) (𝓡 1) ∞ fun x : Circle => x ^ n := fun n => by
    cases n with
    | ofNat m => simpa using contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) m
    | negSucc m => simpa using (contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) (m + 1)).inv
  exact (((hz a).comp contMDiff_fst).mul ((hz b).comp contMDiff_snd)).prodMk
    (((hz c).comp contMDiff_fst).mul ((hz d).comp contMDiff_snd))

lemma linearMap_injective (h : a * d - b * c = 1) : Function.Injective (linearMap a b c d) := by
  have key : Function.LeftInverse (linearMap d (-b) (-c) a) (linearMap a b c d) := fun z => by
    simp only [linearMap, mul_zpow, ← zpow_mul]
    ext1
    · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show a * d + c * -b = 1 by linarith,
        show b * d + d * -b = 0 by ring, zpow_one, zpow_zero, mul_one]
    · dsimp only
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show a * -c + c * a = 0 by ring,
        show b * -c + d * a = 1 by linarith, zpow_one, zpow_zero, one_mul]
  exact key.injective

lemma det_angleLinear (h : a * d - b * c = 1) :
    LinearMap.det (angleLinear a b c d).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [angleLinear, LinearMap.toMatrix_apply]
  exact_mod_cast h

lemma isOrientationPreserving_linearMap (h : a * d - b * c = 1) :
    IsOrientationPreserving orientation orientation (linearMap a b c d) := by
  intro z
  obtain ⟨y, rfl⟩ : ∃ y, angleMap 1 y = z := ⟨(Complex.arg z.1, Complex.arg z.2),
    Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩
  have hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (angleMap 1) := contMDiff_angleMap 1
  have hL : IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation
      (angleLinear a b c d) := fun x => by
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ x).toLinearMap
      planeOrientation planeOrientation
    rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (angleLinear a b c d) x = angleLinear a b c d from
      (mfderiv_eq_fderiv (𝕜 := ℝ)).trans (angleLinear a b c d).fderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 (det_angleLinear h ▸ one_pos)
  have hcomp := isOrientationPreserving_angleMap.comp hL (hA.mdifferentiable (by simp))
    ((angleLinear a b c d).contDiff.contMDiff.mdifferentiable one_ne_zero)
  exact PreservesOrientationAt.of_comp_right (f := angleMap 1) (o := planeManifoldOrientation)
    (isOrientationPreserving_angleMap y)
    (by rw [show linearMap a b c d ∘ angleMap 1 = angleMap 1 ∘ angleLinear a b c d from
      funext linearMap_angleMap]; exact hcomp y)
    ((contMDiff_linearMap (a := a) (b := b) (c := c) (d := d)).mdifferentiableAt (by simp))
    (hA.mdifferentiableAt (by simp))

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The endomorphism of the skein algebra of the torus induced by an integral matrix of
determinant one. -/
def skeinLinearMap (h : a * d - b * c = 1) :
    SkeinAlgebra orientation R A →ₐ[R] SkeinAlgebra orientation R A :=
  SkeinAlgebra.inducedMap R A contMDiff_linearMap (linearMap_injective h)
    (isOrientationPreserving_linearMap h)

lemma skeinLinearMap_curve (h : a * d - b * c = 1) {p q p' q' : ℤ} (hpq : IsCoprime p q)
    (hpq' : IsCoprime p' q') (hp : p' = a * p + b * q) (hq : q' = c * p + d * q) :
    skeinLinearMap A h (SkeinAlgebra.mk orientation R A (curve 1 p q hpq).flatLift) =
      SkeinAlgebra.mk orientation R A (curve 1 p' q' hpq').flatLift := by
  subst hp hq
  rw [skeinLinearMap, SkeinAlgebra.inducedMap_mk]
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (FramedLink.isIsotopic_of_support_eq ?_)
  rw [FramedLink.support_map, flatLift_curve, flatLift_curve, support_angleLink, support_angleLink,
    iUnion_fin_one, iUnion_fin_one, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  set v : ℝ × ℝ := 0 + t • ((2 * π * p, 2 * π * q) : ℝ × ℝ)
  have hb : (framedPoint 1 v (1 / 2)).proj = (angleMap 1 v, toHeight (1 / 2)) := rfl
  have hd : mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
      (Prod.map (linearMap a b c d) (id : openUnitInterval → openUnitInterval))
      (angleMap 1 v, toHeight (1 / 2))
      ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) =
      ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) := by
    have h1 := (contMDiff_linearMap (a := a) (b := b) (c := c) (d := d)).mdifferentiableAt
      (by simp) (x := angleMap 1 v)
    have h2 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (id : openUnitInterval → openUnitInterval)
        (toHeight (1 / 2)) (ContinuousLinearMap.id ℝ ℝ) := hasMFDerivAt_id _
    rw [(h1.hasMFDerivAt.prodMap (p := (angleMap 1 v, toHeight (1 / 2))) h2).mfderiv]
    refine Prod.ext ?_ ?_
    · exact (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (linearMap a b c d)
        (angleMap 1 v)).map_zero
    · show mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : openUnitInterval → openUnitInterval) (toHeight (1 / 2))
        (1 : ℝ) = (1 : ℝ)
      rw [h2.mfderiv]
      rfl
  have key : tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
      (Prod.map (linearMap a b c d) (id : openUnitInterval → openUnitInterval))
      (framedPoint 1 v (1 / 2)) = framedPoint 1 (angleLinear a b c d v) (1 / 2) :=
    Bundle.TotalSpace.ext (Prod.ext (linearMap_angleMap v) rfl) (heq_of_eq hd)
  refine key.trans (congrArg (framedPoint 1 · (1 / 2)) ?_)
  simp [v, angleLinear]
  constructor <;> ring

end Canon.Skein.Torus
