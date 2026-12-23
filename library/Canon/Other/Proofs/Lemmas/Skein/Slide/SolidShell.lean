import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.ShellCurves
import Canon.Other.Proofs.Lemmas.Skein.Slide.ShellAlgebra
import Canon.Other.Proofs.Lemmas.Skein.Torus.ProductFormula
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Extension

/-!
# The shell of a solid torus as a filled thickened torus

The thickened torus pushed into the solid torus as the shell about its core satisfies the
hypotheses of filling, for every number of turns of the curve taken as longitude: the meridian
bounds a disc, one more turn of the core multiplies it by `-A³`, and a factor on the right acts
from outside.

## Main results

* `Canon.SolidTorus.mk_framedParallelCores_add_one`
* `Canon.SolidTorus.filling_shellMap`
-/

noncomputable section

open Module Real Set Canon.Skein
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The core with a framing that turns `β` times. -/
abbrev coreLink (β : ℤ) : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) :=
  coverLink (isCoverLink_parallel β (r := fun _ : Fin 1 => (0 : ℝ))
    (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => 1) fun _ => one_ne_zero)

lemma mk_coreLink (β : ℤ) : SkeinModule.mk orientation R A (coreLink β) =
    SkeinModule.mk orientation R A (framedParallelCores β 1) :=
  mk_parallel R A β (Subsingleton.strictMono _) fun _ => one_ne_zero

/-- The second normal field of the core, a quarter turn after the framing. -/
def coreNormal (β : ℤ) (t : ℝ) : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) :=
  coverPoint (windingCurve 1 β 0 t) (windingFraming β 0 Complex.I t)

lemma curveVelocity_coreLink (β : ℤ) (i : Fin (coreLink β).numComponents) (t : ℝ) :
    modelVec (I := (𝓡 1).prod 𝓘(ℝ, ℂ))
      (curveVelocity ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun s => ((coreLink β).band i s).proj) t) =
      differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (windingCurve 1 β 0 t)
        (2 * π, 0) := by
  show mfderiv 𝓘(ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (cover ∘ windingCurve 1 β 0) t (1 : ℝ) = _
  rw [mfderiv_comp t (contMDiff_cover.mdifferentiableAt (by simp))
    ((contDiff_windingCurve 1 β 0).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  refine congrArg (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (windingCurve 1 β 0 t)) ?_
  exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := windingCurve 1 β 0) (x := t)).trans
    (by rw [deriv_windingCurve]; simp)

lemma isNormalField_coreNormal (β : ℤ) (i : Fin (coreLink β).numComponents) :
    IsNormalField (coreLink β) i (coreNormal β) := by
  refine ⟨contMDiff_coverPoint (contDiff_windingCurve _ _ _) (contDiff_windingFraming _ _ _),
    fun t => ?_, fun t => rfl, fun t => ?_⟩
  · simp only [coreNormal, windingFraming, turn_add_one]
    exact coverPoint_congr (cover_windingCurve_add_one _ _ _ _) _
  · rw [curveVelocity_coreLink]
    set D := differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (windingCurve 1 β 0 t)
    have hli : LinearIndependent ℝ
        ![((2 * π, 0) : ℝ × ℂ), windingFraming β 0 1 t, windingFraming β 0 Complex.I t] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_three, windingFraming, Prod.ext_iff] at hc
      obtain ⟨h1, h2⟩ := hc
      simp [pi_ne_zero] at h1
      have h3 : ((c 1 : ℂ) + c 2 * Complex.I) * turn β t = 0 := by
        simp at h2
        rw [← h2]; ring
      have h4 := (mul_eq_zero.1 h3).resolve_right (Complex.exp_ne_zero _)
      simp [Complex.ext_iff] at h4
      intro k
      fin_cases k
      exacts [h1, h4.1, h4.2]
    have := hli.map' D.toLinearMap
        (LinearMap.ker_eq_bot.2 (bijective_differential_cover _).injective)
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 1) × ℂ)
      ![D (2 * π, 0), D (windingFraming β 0 1 t), D (windingFraming β 0 Complex.I t)]
    rwa [show (![D (2 * π, 0), D (windingFraming β 0 1 t), D (windingFraming β 0 Complex.I t)] :
      Fin 3 → EuclideanSpace ℝ (Fin 1) × ℂ) = D.toLinearMap ∘
        ![((2 * π, 0) : ℝ × ℂ), windingFraming β 0 1 t, windingFraming β 0 Complex.I t] by
      funext j; fin_cases j <;> rfl]

lemma rotatedPoint_core (β : ℤ) (i : Fin (coreLink β).numComponents) (t φ : ℝ) :
    rotatedPoint ((coreLink β).band i t) (coreNormal β t) φ = coverPoint (windingCurve 1 β 0 t)
      (0, Complex.exp (φ * Complex.I) * turn β t) := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show Real.cos φ • differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover
      (windingCurve 1 β 0 t) (windingFraming β 0 1 t) +
    Real.sin φ • differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover
      (windingCurve 1 β 0 t) (windingFraming β 0 Complex.I t) =
    differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (windingCurve 1 β 0 t) _
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp only [windingFraming, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero,
    Complex.real_smul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact Prod.ext rfl (by ring)

lemma isPositiveFrame_core (β : ℤ) (i : Fin (coreLink β).numComponents) :
    IsPositiveFrame (orientation.orient ((coreLink β).band i 0).proj)
      (Skein.triple finrank_torus
        (curveVelocity ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun s => ((coreLink β).band i s).proj) 0 :
          EuclideanSpace ℝ (Fin 1) × ℂ)
        (((coreLink β).band i 0).2 : EuclideanSpace ℝ (Fin 1) × ℂ)
        ((coreNormal β 0).2 : EuclideanSpace ℝ (Fin 1) × ℂ)) := by
  set D := differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (windingCurve 1 β 0 0)
  have h : IsPositiveFrame coverOrientation (Skein.triple (finrank_cover)
      ((2 * π, 0) : ℝ × ℂ) (windingFraming β 0 1 0) (windingFraming β 0 Complex.I 0)) := by
    rw [coverOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex, Basis.det_apply,
      Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, coverBasis, windingFraming, turn, Skein.triple, pi_pos]
  have h' := Skein.isPositiveFrame_triple_map (hE := finrank_torus)
    (preserves_orientation_cover (windingCurve 1 β 0 0)) h
  have hv : (curveVelocity ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun s => ((coreLink β).band i s).proj) 0 :
      EuclideanSpace ℝ (Fin 1) × ℂ) = D (2 * π, 0) := curveVelocity_coreLink β i 0
  show IsPositiveFrame (orientation.orient (cover (windingCurve 1 β 0 0)))
    (Skein.triple finrank_torus _ (D (windingFraming β 0 1 0))
      (D (windingFraming β 0 Complex.I 0)))
  rw [hv]
  exact h'

/-- One more turn of the framing multiplies the core by `-A³`. -/
theorem mk_framedParallelCores_add_one (β : ℤ) :
    SkeinModule.mk orientation R A (framedParallelCores (β + 1) 1) =
      (-(A : R) ^ 3) • SkeinModule.mk orientation R A (framedParallelCores β 1) := by
  let i : Fin (coreLink β).numComponents := (0 : Fin 1)
  have hu := isNormalField_coreNormal β i
  have h₀ : IsAngle (fun _ => (0 : ℝ)) 0 := ⟨contDiff_const, fun t => by simp⟩
  have h₁ : IsAngle (fun t : ℝ => 2 * π * t) (0 + 1) :=
    ⟨contDiff_const.mul contDiff_id, fun t => by push_cast; ring⟩
  have key := mk_rotatedLink_add_one orientation R (A := A) finrank_torus hu
    (BoundarylessManifold.isInteriorPoint' (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) _)
    (isPositiveFrame_core β i) h₀ h₁
  rw [← mk_coreLink, ← mk_coreLink]
  have e : ∀ (γ : ℤ) (θ : ℝ → ℝ) (n : ℤ) (hθ : IsAngle θ n),
      (∀ t, Complex.exp (θ t * Complex.I) * turn β t = turn γ t) →
        SkeinModule.mk orientation R A (rotatedLink hu hθ) =
          SkeinModule.mk orientation R A (coreLink γ) := fun γ θ n hθ he => by
    refine SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => funext fun t => ?_)
    obtain rfl : j = i := Subsingleton.elim (α := Fin 1) _ _
    show coverPoint (windingCurve 1 γ 0 t) (windingFraming γ 0 1 t) =
      Function.update (coreLink β).band i
        (fun t => rotatedPoint ((coreLink β).band i t) (coreNormal β t) (θ t)) i t
    refine Eq.trans ?_ (congrFun (Function.update_self i _ (coreLink β).band) t).symm
    refine Eq.trans ?_ (rotatedPoint_core β i t (θ t)).symm
    rw [he, windingFraming, one_mul]
    exact coverPoint_congr (congrArg cover (by simp [windingCurve])) _
  rw [e (β + 1) _ _ h₁ fun t => ?_, e β _ _ h₀ fun t => ?_] at key
  · exact key
  · simp
  · simp only [turn, ← Complex.exp_add]
    congr 1
    push_cast
    ring

variable {R} {A}

lemma contMDiff_shell_lower :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (shell ∘ lower (F := Torus)) :=
  contMDiff_shell.comp contMDiff_lower

lemma isOrientationPreserving_shell_lower :
    IsOrientationPreserving (thickeningOrientation Skein.Torus.orientation) orientation
      (shell ∘ lower (F := Torus)) := fun p =>
  PreservesOrientationAt.comp (isOrientationPreserving_shell _)
    (isOrientationPreserving_lower Skein.Torus.orientation p)
    (contMDiff_shell.mdifferentiableAt (by simp)) (contMDiff_lower.mdifferentiableAt (by simp))

variable (R A) in
/-- The skein of a solid torus in a tube about the core, united with one of the shell outside. -/
def outerUnion : SkeinModule orientation R A →ₗ[R] SkeinAlgebra Skein.Torus.orientation R A →ₗ[R]
    SkeinModule orientation R A :=
  SkeinModule.union₂ R A contMDiff_tube tube_injective isOrientationPreserving_tube
    contMDiff_shell_lower (shell_injective.comp lower_injective)
    isOrientationPreserving_shell_lower disjoint_range_shell_lower

/-- A product pushed into the solid torus is the left factor inside and the right one outside. -/
theorem shellMap_mul (x y : SkeinAlgebra Skein.Torus.orientation R A) :
    LensSpace.shellMap R A (x * y) = outerUnion R A (LensSpace.shellMap R A x) y :=
  Skein.Torus.map_mul_eq_union₂_of_raise contMDiff_shell shell_injective
    isOrientationPreserving_shell contMDiff_tube tube_injective isOrientationPreserving_tube
    contMDiff_shell shell_injective isOrientationPreserving_shell shell_comp_raise
    isOrientationPreserving_shell_lower disjoint_range_shell_lower x y

variable (A) in
/-- The curves of the torus in the coordinates whose longitude makes `β` turns. -/
def shearedCurve (β : ℤ) (v : ℤ × ℤ) : SkeinAlgebra Skein.Torus.orientation R A :=
  Skein.Torus.threaded A v.1 (v.2 + β * v.1)

lemma isThreaded_shearedCurve (β : ℤ) : ProductToSum.IsThreaded R (shearedCurve A β) :=
  fun n x hx => by
    have h := Skein.Torus.isThreaded_threaded A n (x.1, x.2 + β * x.1) (hx.add_mul_right_right β)
    simpa [shearedCurve, mul_add, mul_left_comm] using h

lemma holds_shearedCurve (β : ℤ) (v w : ℤ × ℤ) :
    ProductToSum.Holds A (shearedCurve A β) v w := by
  simp only [ProductToSum.Holds, ProductToSum.det, shearedCurve, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub]
  rw [Skein.Torus.threaded_mul_threaded,
    show v.1 * (w.2 + β * w.1) - (v.2 + β * v.1) * w.1 = v.1 * w.2 - v.2 * w.1 by ring,
    show v.2 + β * v.1 + (w.2 + β * w.1) = v.2 + w.2 + β * (v.1 + w.1) by ring,
    show v.2 + β * v.1 - (w.2 + β * w.1) = v.2 - w.2 + β * (v.1 - w.1) by ring]

/-- The shell of the solid torus fills the thickened torus, whatever curve is the longitude. -/
theorem filling_shellMap (β : ℤ) : ProductToSum.Filling A (shearedCurve A β)
    (LensSpace.shellMap R A) ((outerUnion R A).flip (shearedCurve A β (1, 0))) where
  threaded := isThreaded_shearedCurve β
  holds := holds_shearedCurve β
  disc y := by
    have e : LensSpace.shellMap R A (shearedCurve A β (0, 1)) =
        (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) • LensSpace.shellMap R A 1 := by
      rw [shearedCurve, mul_zero, add_zero, shellMap_meridian]
      congr 1
      simp [zpow_two, zpow_neg, sq]
      ring
    rw [shellMap_mul, e, map_smul, LinearMap.smul_apply, ← shellMap_mul, one_mul]
  framed y := by
    have e : LensSpace.shellMap R A (shearedCurve A β (1, 1)) =
        -((A ^ (3 : ℤ) : Rˣ) : R) • LensSpace.shellMap R A (shearedCurve A β (1, 0)) := by
      simp only [shearedCurve, mul_one, zero_add]
      rw [shellMap_longitude, shellMap_longitude, add_comm (1 : ℤ),
        mk_framedParallelCores_add_one]
      simp
    rw [shellMap_mul, e, map_smul, LinearMap.smul_apply, ← shellMap_mul]
  outer y := shellMap_mul _ _

end Canon.SolidTorus
