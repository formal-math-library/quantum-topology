/-
Tests for configurations and Seiberg-Witten monopoles in the frame model.
-/
import Canon.SeibergWitten.Monopole
import Canon.SeibergWitten.Gauge
import Canon.SeibergWitten.Dirac.Sanity
import Canon.Manifold.SobolevJets.Sanity
import Canon.Lemmas.Analysis.AlternatingWedge
import Canon.Lemmas.Manifold.ExpCubeFrame
import Canon.Lemmas.Manifold.FrameSobolevJetsClosed
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.TorusFourierWeak
import Canon.Lemmas.Manifold.TorusJump
import Canon.Lemmas.Manifold.TorusSobolevCoefficients
import Canon.Lemmas.Manifold.WeakDerivModel
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Lemmas.SeibergWitten.Chambers.ReducibleClass
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.Compactness.SpinorBound
import Canon.Lemmas.SeibergWitten.ConfigurationNorm
import Canon.Lemmas.SeibergWitten.CubeConfiguration
import Canon.Lemmas.SeibergWitten.CubeJets
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.FrameRotation.Inverse
import Canon.Lemmas.SeibergWitten.FrameRotation.Monopole
import Canon.Lemmas.SeibergWitten.GaugeEquivariance
import Canon.Lemmas.SeibergWitten.GaugeOrthogonality
import Canon.Lemmas.SeibergWitten.HomologousConjugation
import Canon.Lemmas.SeibergWitten.MonopoleAlgebra
import Canon.Lemmas.SeibergWitten.SpinRotation
import Canon.Lemmas.SeibergWitten.SpinorConjugation
import Canon.Lemmas.SeibergWitten.TorusChernSimonsDirac
import Canon.Lemmas.SeibergWitten.TorusGaugeAction
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# Tests for configurations and monopoles

* The Seiberg-Witten map is the unperturbed one minus the Hodge star of the perturbation, formula
  (III, 5) of the source, and equivariant under gauge transformations. It is computed for frames of
  commuting fields, for frames whose only nonzero bracket is `[e 0, e 1] = e 1`, and for fields
  which turn against the frame. Where the vector field vanishes, outside the domain of the source,
  the quadratic term drops out.
* A configuration is a pair of a spinor and a one-form of class `L²_1` and is determined by it. The
  configurations form a complete space with a norm equivalent to the Hilbert norm of `L²_1`. On the
  flat three-torus this is the classical space of Fourier analysis, and a one-form with a jump
  across a two-torus is the one-form of no configuration.
* A monopole satisfies the two equations of the source and `|F_A + i η| = (1/4) |ψ|²`. On closed
  manifolds the monopoles are the critical points of the perturbed Chern-Simons-Dirac functional,
  Definition (III, 2.2), and a perturbation with a monopole is closed.
* The monopoles do not depend on the orthonormal frame, nor on the field chosen inside the spin-c
  structure, and the gauge transformations carry monopoles to monopoles, Lemma (I, 2.5).
* On a closed manifold the spinor of a monopole is bounded by the scalar curvature and the
  perturbation, Proposition (III, 2.5), and the perturbations with a reducible monopole are the
  closed two-forms of one cohomology class, Proposition (III, 2.7).
* Examples, each for a suitable perturbation: reducible monopoles on flat space; the constant spinor
  `1` on the flat cube and on the flat three-torus, its gauge transforms, and a monopole with
  nonzero curvature; a parallel spinor for the metric of the hyperbolic plane times a line;
  monopoles of the torus for fields which are not frame fields. Not monopoles: the zero
  configuration for a nonzero perturbation, and constant nonzero spinors for the perturbation zero.
-/

namespace SeibergWitten

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Formula (III, 5) of the source: the perturbed Seiberg-Witten map is the unperturbed one minus
`(0, ∗η)`, where the Hodge star of the two-form `η` has the components `η (e (k+1), e (k+2))`
in the frame. -/
theorem seibergWittenAt_eq_sub (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he u η x J =
      seibergWittenAt he u 0 x J - (0, fun k => η x ![e (k + 1) x, e (k + 2) x]) := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp [seibergWittenAt]
  · simp [seibergWittenAt]
    ring

/-- The convention outside the source's domain: at a point where the vector field vanishes its
direction is `0`, there is no complex structure on spinors, and the quadratic term drops out of
the Seiberg-Witten map, which is then `(D_A ψ, -∗(F_A + i η) / i)`. -/
theorem seibergWittenAt_of_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (hu : u x = 0) (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he u η x J =
      (dirac he u x J.1.2 J.1.1 (fun i => (J.2 i).1),
        fun k => -(curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2)
          + η x ![e (k + 1) x, e (k + 2) x])) := by
  have hd : direction he u x = 0 := by
    funext i
    simp [direction, hu]
  refine Prod.ext rfl (funext fun k => ?_)
  simp [seibergWittenAt, hd, quadratic, spinorInner, spinorSMul, re_imQ, imI_imQ, imJ_imQ,
    imK_imQ]

/-- The Seiberg-Witten map is equivariant under gauge transformations, at the level of jets: the
gauge transformation `γ` acts by `(ψ, A) ↦ (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)`, formula (I, 5) of the source.
At the point `x` write `z = γ⁻¹`, of modulus one, and `γ⁻¹ dγ = i θ` with `θ` real, so that the
derivative of `z` along `e j` is `-i θ j z` and the derivatives `dθ` of the closed one-form `θ`
satisfy `dθ i j - dθ j i = θ ([e i, e j])`.  The derivative of the spinor `z ψ` along `e j` is
then `(-i θ j z) ψ + z dψ j` plus the term from the derivative of the complex structure, as in
`SeibergWitten.dirac_spinorSMul`.  The first component of the map is multiplied by `z` and the
second one does not change; for `θ = 0` this is invariance under constant gauge
transformations. -/
theorem seibergWittenAt_gauge (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ y, u y ≠ 0)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) (z : ℂ)
    (hz : z.re ^ 2 + z.im ^ 2 = 1) (θ : Fin 3 → ℝ) (dθ : Fin 3 → Fin 3 → ℝ)
    (hθ : ∀ i j, dθ i j - dθ j i = ∑ k, structureFunction he i j k x * θ k)
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (dψ : Fin 3 → ℍ[ℝ]) (da : Fin 3 → Fin 3 → ℝ) :
    seibergWittenAt he u η x ((spinorSMul (direction he u x) z ψ, a + (2 : ℝ) • θ),
        fun j => (spinorSMul (direction he u x) (-Complex.I * θ j * z) ψ
          + (spinorSMul (direction he u x) z (dψ j)
            - z.im • (ψ * frameDeriv e j (fun y => imQ (direction he u y)) x)),
          da j + (2 : ℝ) • dθ j)) =
      (spinorSMul (direction he u x) z (seibergWittenAt he u η x ((ψ, a), fun j => (dψ j, da j))).1,
        (seibergWittenAt he u η x ((ψ, a), fun j => (dψ j, da j))).2) :=
  seibergWittenAt_gaugeJet he u hu η x z hz θ dθ hθ ψ a dψ da

/-- The base gauge field of the spin-c structure of a frame field is flat. -/
theorem curvature_frame_zero (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 3) (x : M)
    (i k : Fin 3) : curvature he (e j) x 0 0 i k = 0 := by
  have hd : direction he (e j) = fun _ => Pi.single j 1 :=
    funext fun y => direction_frame he j y
  simp [curvature, hd, frameDeriv_const]

/-- Where the structure functions of the frame vanish, as they do for a frame of commuting
fields, the Seiberg-Witten map for the spin-c structure of the third frame field is
`(D ψ + (1/2) i c(a) ψ, (1/4) ψ k star ψ - curl a - ∗η)`, with `D ψ = i dψ 0 + j dψ 1 + k dψ 2`
for the derivatives `dψ` of the spinor along the frame, the curl
`da (k+1) (k+2) - da (k+2) (k+1)` of the one-form, and the imaginary quaternion `ψ k star ψ`
read as a vector. -/
theorem seibergWittenAt_of_structureFunction_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (hc : ∀ i j k, structureFunction he i j k x = 0)
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (dψ : Fin 3 → ℍ[ℝ]) (da : Fin 3 → Fin 3 → ℝ) :
    seibergWittenAt he (e 2) η x ((ψ, a), fun i => (dψ i, da i)) =
      (∑ i, imQ (Pi.single i 1) * dψ i
          + (1 / 2 : ℝ) • spinorSMul (Pi.single 2 1) Complex.I (clifford a ψ),
        fun k => (1 / 4) * ![(ψ * imQ (Pi.single 2 1) * star ψ).imI,
            (ψ * imQ (Pi.single 2 1) * star ψ).imJ, (ψ * imQ (Pi.single 2 1) * star ψ).imK] k
          - (da (k + 1) (k + 2) - da (k + 2) (k + 1) + η x ![e (k + 1) x, e (k + 2) x])) := by
  have hd : direction he (e 2) = fun _ => Pi.single 2 1 :=
    funext fun y => direction_frame he 2 y
  have hs : ∀ i, spinCoeff he i x = 0 := by
    intro i
    ext <;> simp [re_spinCoeff, imI_spinCoeff, imJ_spinCoeff, imK_spinCoeff,
      frameLeviCivitaCoeff, hc]
  refine Prod.ext ?_ (funext fun k => ?_)
  · have h := dirac_add_oneForm he (e 2) x 0 a ψ dψ
    rw [zero_add] at h
    have h0 : dirac he (e 2) x 0 ψ dψ = ∑ i, imQ (Pi.single i 1) * dψ i := by
      simp [dirac, spinorDeriv, hd, hs, frameDeriv_const, clifford]
    rw [h0, hd] at h
    exact h
  · have hcurv : ∀ i j, curvature he (e 2) x a (fun i => da i) i j = da i j - da j i := by
      intro i j
      simp [curvature, hd, frameDeriv_const, hc]
    simp only [seibergWittenAt, hcurv, hd, quadratic_im]
    fin_cases k <;> simp <;> ring

/-- Where the only nonzero bracket of the frame is `[e 0, e 1] = e 1`, as for an orthonormal
frame of the product of the hyperbolic plane with a line, the Seiberg-Witten map for the spin-c
structure of the third frame field has two more terms than for commuting fields: the Levi-Civita
connection adds `-(1/2) i ψ` to the Dirac operator, and the bracket adds `-a 1` to the curvature
on `e 0, e 1`. -/
theorem seibergWittenAt_of_structureFunction_exp (he : IsLocalFrameOn I E ∞ e univ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (hc : ∀ i j k, structureFunction he i j k x =
      if k = 1 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0) else 0)
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (dψ : Fin 3 → ℍ[ℝ]) (da : Fin 3 → Fin 3 → ℝ) :
    seibergWittenAt he (e 2) η x ((ψ, a), fun i => (dψ i, da i)) =
      (∑ i, imQ (Pi.single i 1) * dψ i - (1 / 2 : ℝ) • (imQ (Pi.single 0 1) * ψ)
          + (1 / 2 : ℝ) • spinorSMul (Pi.single 2 1) Complex.I (clifford a ψ),
        fun k => (1 / 4) * ![(ψ * imQ (Pi.single 2 1) * star ψ).imI,
            (ψ * imQ (Pi.single 2 1) * star ψ).imJ, (ψ * imQ (Pi.single 2 1) * star ψ).imK] k
          - (da (k + 1) (k + 2) - da (k + 2) (k + 1) - ![0, 0, a 1] k
            + η x ![e (k + 1) x, e (k + 2) x])) := by
  have hd : direction he (e 2) = fun _ => Pi.single 2 1 :=
    funext fun y => direction_frame he 2 y
  have hs1 : spinCoeff he 1 x = -imQ (Pi.single 2 1) := by
    ext <;> simp [re_spinCoeff, imI_spinCoeff, imJ_spinCoeff, imK_spinCoeff, re_imQ, imI_imQ,
      imJ_imQ, imK_imQ, frameLeviCivitaCoeff, hc]
    norm_num
  have hs0 : spinCoeff he 0 x = 0 := by
    ext <;> simp [re_spinCoeff, imI_spinCoeff, imJ_spinCoeff, imK_spinCoeff,
      frameLeviCivitaCoeff, hc]
  have hs2 : spinCoeff he 2 x = 0 := by
    ext <;> simp [re_spinCoeff, imI_spinCoeff, imJ_spinCoeff, imK_spinCoeff,
      frameLeviCivitaCoeff, hc]
  refine Prod.ext ?_ (funext fun k => ?_)
  · have h := dirac_add_oneForm he (e 2) x 0 a ψ dψ
    rw [zero_add] at h
    have h0 : dirac he (e 2) x 0 ψ dψ =
        ∑ i, imQ (Pi.single i 1) * dψ i - (1 / 2 : ℝ) • (imQ (Pi.single 0 1) * ψ) := by
      simp only [dirac, spinorDeriv, Fin.sum_univ_three, hd, frameDeriv_const, hs1, hs0, hs2,
        clifford]
      ext <;> simp [re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring
    rw [h0, hd] at h
    exact h
  · have hcurv : ∀ i j, curvature he (e 2) x a (fun i => da i) i j =
        da i j - da j i - ∑ m, structureFunction he i j m x * a m := by
      intro i j
      simp [curvature, hd, frameDeriv_const]
    simp only [seibergWittenAt, hcurv, hd, quadratic_im, hc, Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring

/-- The algebra of a monopole for a field which turns in the plane of the first two frame
fields.  At a point where the structure functions of the frame vanish, let the direction of `u`
be `(c, s, 0)` with derivative `w • (-s, c, 0)` along `e 0` and zero along the other two fields,
let `η (e 1, e 2) = 1/4` and `η (e 2, e 0) = η (e 0, e 1) = 0`, and take the jet with spinor
`ψ = (1 + c)/2 - (s/2) i - ((1 - c)/2) j - (s/2) k`, one-form `-w θ⁰`, and derivatives
`w • φ` of the spinor along `e 0`, with `φ = -(s/2) - (c/2) i - (s/2) j - (c/2) k`, and zero
otherwise.  Then the Seiberg-Witten map vanishes: the spinor is parallel, the three terms
`dψ`, `-(1/2) ψ (e 0 n) n` and `-(1/2) i a ψ` of its covariant derivative cancelling. -/
theorem seibergWittenAt_winding (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (c s w : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hc : ∀ i j k, structureFunction he i j k x = 0)
    (hd : direction he u x = ![c, s, 0])
    (hdd : ∀ i, frameDeriv e i (direction he u) x = (if i = 0 then w else 0) • ![-s, c, 0])
    (hη : ∀ k, η x ![e (k + 1) x, e (k + 2) x] = ![1 / 4, 0, 0] k)
    (ψ φ : ℍ[ℝ])
    (hψ : ψ.re = (1 + c) / 2 ∧ ψ.imI = -s / 2 ∧ ψ.imJ = -(1 - c) / 2 ∧ ψ.imK = -s / 2)
    (hφ : φ.re = -s / 2 ∧ φ.imI = -c / 2 ∧ φ.imJ = -s / 2 ∧ φ.imK = -c / 2) :
    seibergWittenAt he u η x
      ((ψ, ![-w, 0, 0]), fun i => ((if i = 0 then w else 0) • φ, 0)) = 0 := by
  obtain ⟨p0, p1, p2, p3⟩ := hψ
  obtain ⟨f0, f1, f2, f3⟩ := hφ
  have hs : ∀ i, spinCoeff he i x = 0 := by
    intro i
    ext <;> simp [re_spinCoeff, imI_spinCoeff, imJ_spinCoeff, imK_spinCoeff,
      frameLeviCivitaCoeff, hc]
  have hdq : ∀ i, frameDeriv e i (fun y => imQ (direction he u y)) x =
      (if i = 0 then w else 0) • imQ ![-s, c, 0] := by
    intro i
    rw [frameDeriv_imQ_direction, hdd]
    exact imQL.map_smul _ _
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [seibergWittenAt, dirac, spinorDeriv, Fin.sum_univ_three, hd, hdq, hs, clifford]
    ext
    · simp [re_imQ, imI_imQ, imJ_imQ, imK_imQ, p0, p1, p2, p3, f0, f1, f2, f3]
      linear_combination (-(w * c) / 4) * hcs
    · simp [re_imQ, imI_imQ, imJ_imQ, imK_imQ, p0, p1, p2, p3, f0, f1, f2, f3]
      linear_combination (w * s / 4) * hcs
    · simp [re_imQ, imI_imQ, imJ_imQ, imK_imQ, p0, p1, p2, p3, f0, f1, f2, f3]
      linear_combination (-(w * c) / 4) * hcs
    · simp [re_imQ, imI_imQ, imJ_imQ, imK_imQ, p0, p1, p2, p3, f0, f1, f2, f3]
      linear_combination (w * s / 4) * hcs
  · simp only [seibergWittenAt, curvature, hd, hdd, hc, hη]
    rw [quadratic_im]
    fin_cases k
    · simp [crossProduct, re_imQ, imI_imQ, imJ_imQ, imK_imQ, p0, p1, p2, p3]
      linear_combination (1 / 4 : ℝ) * hcs
    · simp [crossProduct, re_imQ, imI_imQ, imJ_imQ, imK_imQ, p0, p1, p2, p3]
      linear_combination (-s / 2) * hcs
    · simp [crossProduct, re_imQ, imI_imQ, imJ_imQ, imK_imQ, p0, p1, p2, p3]
      linear_combination (-c / 2) * hcs

end Pointwise

section Flat

/-- On flat space, with the spin-c structure of the third coordinate field, the Seiberg-Witten
map is `(D ψ + (1/2) i c(a) ψ, (1/4) ψ k star ψ - curl a - ∗η)`, with the classical Dirac
operator `D` of `SeibergWitten.dirac_stdFrame` and the imaginary quaternion `ψ k star ψ` read as a
vector. -/
theorem seibergWittenAt_stdFrame
    (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ) (x : Fin 3 → ℝ)
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (dψ : Fin 3 → ℍ[ℝ]) (da : Fin 3 → Fin 3 → ℝ) :
    seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 2) η x ((ψ, a), fun i => (dψ i, da i)) =
      (∑ i, imQ (Pi.single i 1) * dψ i
          + (1 / 2 : ℝ) • spinorSMul (Pi.single 2 1) Complex.I (clifford a ψ),
        fun k => (1 / 4) * ![(ψ * imQ (Pi.single 2 1) * star ψ).imI,
            (ψ * imQ (Pi.single 2 1) * star ψ).imJ, (ψ * imQ (Pi.single 2 1) * star ψ).imK] k
          - (da (k + 1) (k + 2) - da (k + 2) (k + 1)
            + η x ![stdFrame (k + 1) x, stdFrame (k + 2) x])) :=
  seibergWittenAt_of_structureFunction_eq_zero isLocalFrameOn_stdFrame η x
    (fun i j k => structureFunction_stdFrame i j k x) ψ a dψ da

/-- A value: on flat space the constant spinor `1` with the base gauge field has Seiberg-Witten
map `(0, (1/2) q(1))`, where `(1/2) q(1) / i` is one quarter of the third basis vector. -/
theorem seibergWittenAt_stdFrame_one (x : Fin 3 → ℝ) :
    seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 2) 0 x ((1, 0), 0) = (0, ![0, 0, 1 / 4]) := by
  have h := seibergWittenAt_stdFrame 0 x 1 0 0 0
  have h0 : (fun i : Fin 3 => (((0 : Fin 3 → ℍ[ℝ]) i, (0 : Fin 3 → Fin 3 → ℝ) i))) = 0 := rfl
  rw [h0] at h
  rw [h]
  refine Prod.ext ?_ (funext fun k => ?_)
  · ext <;> simp [clifford, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
  · fin_cases k <;> simp [imI_imQ, imJ_imQ, imK_imQ]

/-- On flat space a reducible configuration has Seiberg-Witten map `(0, -(curl a + ∗η))`. -/
theorem seibergWittenAt_stdFrame_reducible
    (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ) (x : Fin 3 → ℝ)
    (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) :
    seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 2) η x ((0, a), fun i => (0, da i)) =
      (0, fun k => -(da (k + 1) (k + 2) - da (k + 2) (k + 1)
        + η x ![stdFrame (k + 1) x, stdFrame (k + 2) x])) := by
  rw [seibergWittenAt_reducible]
  simp only [curvature_stdFrame]

end Flat

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The derivative components of a configuration are weak derivatives of its value along the
frame fields. -/
theorem configuration_isWeakFrameDeriv {he : IsLocalFrameOn I E ∞ e univ} (c : Configuration he)
    (i : Fin 3) : IsWeakFrameDeriv he i (fun x => (c.1 x).1) (fun x => (c.1 x).2 i) :=
  c.2 i

/-- The source's notion back: the spinor of a configuration is of Sobolev class `L²_1`. -/
theorem configuration_memFrameL2Sobolev_spinor {he : IsLocalFrameOn I E ∞ e univ}
    (c : Configuration he) : MemFrameL2Sobolev he 1 fun x => (c.1 x).1.1 := by
  have hmem : MemLp (fun x => c.1 x) 2 (frameVolume e) := Lp.memLp c.1
  refine ⟨hmem.fst.fst, fun i x => ((c.1 x).2 i).1, fun i => ⟨?_, ?_⟩⟩
  · exact (c.2 i).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
  · exact ((memLp_pi_iff.mp hmem.snd) i).fst

/-- The source's notion back: the one-form of a configuration is of Sobolev class `L²_1`. -/
theorem configuration_memFrameL2Sobolev_oneForm {he : IsLocalFrameOn I E ∞ e univ}
    (c : Configuration he) : MemFrameL2Sobolev he 1 fun x => (c.1 x).1.2 := by
  have hmem : MemLp (fun x => c.1 x) 2 (frameVolume e) := Lp.memLp c.1
  refine ⟨hmem.fst.snd, fun i x => ((c.1 x).2 i).2, fun i => ⟨?_, ?_⟩⟩
  · exact (c.2 i).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  · exact ((memLp_pi_iff.mp hmem.snd) i).snd

/-- Conversely every pair of a spinor and a one-form of Sobolev class `L²_1` is the value of a
configuration: the configuration space is `L²_1 (M, S) × A_1` as in the source. -/
theorem exists_configuration_of_memFrameL2Sobolev {he : IsLocalFrameOn I E ∞ e univ}
    {ψ : M → ℍ[ℝ]} {a : M → Fin 3 → ℝ} (hψ : MemFrameL2Sobolev he 1 ψ)
    (ha : MemFrameL2Sobolev he 1 a) :
    ∃ c : Configuration he, ∀ᵐ x ∂frameVolume e, (c.1 x).1 = (ψ x, a x) := by
  obtain ⟨hψ2, gψ, hgψ⟩ := hψ
  obtain ⟨ha2, ga, hga⟩ := ha
  have hmem : MemLp (fun x => ((ψ x, a x), fun i => (gψ i x, ga i x))) 2 (frameVolume e) :=
    memLp_prod_iff.mpr ⟨memLp_prod_iff.mpr ⟨hψ2, ha2⟩,
      memLp_pi_iff.mpr fun i => memLp_prod_iff.mpr ⟨(hgψ i).2, (hga i).2⟩⟩
  have hae := hmem.coeFn_toLp
  have hw : ∀ i, IsWeakFrameDeriv he i (fun x => (ψ x, a x)) (fun x => (gψ i x, ga i x)) := by
    intro i
    have h1 := ((hgψ i).1.clm_comp (ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ))).add
      ((hga i).1.clm_comp (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)))
    refine h1.congr (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · simp
    · simp
  refine ⟨⟨hmem.toLp _, fun i => ?_⟩, ?_⟩
  · refine (hw i).congr ?_ ?_
    · filter_upwards [hae] with x hx
      rw [hx]
    · filter_upwards [hae] with x hx
      rw [hx]
  · filter_upwards [hae] with x hx
    rw [hx]

/-- A configuration is determined by its spinor and its one-form: on a Hausdorff, σ-compact
manifold the weak derivatives, which are kept as data, are unique almost everywhere. -/
theorem configuration_eq_of_ae_eq [T2Space M] [SigmaCompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} (c c' : Configuration he)
    (h : ∀ᵐ x ∂frameVolume e, (c.1 x).1 = (c'.1 x).1) : c = c' := by
  apply Subtype.ext
  apply Lp.ext
  have h2 : ∀ i, (fun x => (c.1 x).2 i) =ᵐ[frameVolume e] fun x => (c'.1 x).2 i := fun i =>
    (c.2 i).ae_eq ((c'.2 i).congr (h.mono fun x hx => hx.symm) (ae_eq_refl _))
  filter_upwards [h, ae_all_iff.mpr h2] with x hx1 hx2
  exact Prod.ext hx1 (funext hx2)

/-- The norm of the configuration space is equivalent to the Hilbert norm of `L²_1`.  The
square of the norm of a configuration `(ψ, A₀ + i a)` is the integral of the square of the norm
of its jet (`SeibergWitten.configuration_norm_sq`); it is at most the square of the Hilbert
norm, the integral of `|ψ|² + |a|² + ∑ i, (|∂_i ψ|² + |∂_i a|²)` for the Euclidean norms of the
spinor, of the one-form and of their derivatives along the frame, which is at most sixteen times
it. -/
theorem configuration_norm_sq_le_integral_and_le {he : IsLocalFrameOn I E ∞ e univ}
    (c : Configuration he) :
    ‖c‖ ^ 2 ≤ ∫ x, (‖(c.1 x).1.1‖ ^ 2 + ∑ j, (c.1 x).1.2 j ^ 2 +
        ∑ i, (‖((c.1 x).2 i).1‖ ^ 2 + ∑ j, ((c.1 x).2 i).2 j ^ 2)) ∂frameVolume e ∧
      ∫ x, (‖(c.1 x).1.1‖ ^ 2 + ∑ j, (c.1 x).1.2 j ^ 2 +
        ∑ i, (‖((c.1 x).2 i).1‖ ^ 2 + ∑ j, ((c.1 x).2 i).2 j ^ 2)) ∂frameVolume e ≤
        16 * ‖c‖ ^ 2 := by
  have hmem : MemLp (fun x => c.1 x) 2 (frameVolume e) := Lp.memLp c.1
  have hint : Integrable (fun x => ‖c.1 x‖ ^ 2) (frameVolume e) :=
    (show MemLp (fun x => c.1 x) ((2 : ℕ) : ENNReal) (frameVolume e) by
      exact_mod_cast hmem).integrable_norm_pow two_ne_zero
  have hcont : Continuous fun J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) =>
      ‖J.1.1‖ ^ 2 + ∑ j, J.1.2 j ^ 2 + ∑ i, (‖(J.2 i).1‖ ^ 2 + ∑ j, (J.2 i).2 j ^ 2) := by
    fun_prop
  have hQ : Integrable (fun x => ‖(c.1 x).1.1‖ ^ 2 + ∑ j, (c.1 x).1.2 j ^ 2 +
      ∑ i, (‖((c.1 x).2 i).1‖ ^ 2 + ∑ j, ((c.1 x).2 i).2 j ^ 2)) (frameVolume e) := by
    refine (hint.const_mul 16).mono' (hcont.comp_aestronglyMeasurable hmem.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg ((sq_nonneg _).trans (norm_sq_le_sum_sq_jet (c.1 x)))]
    exact sum_sq_jet_le_norm_sq (c.1 x)
  rw [configuration_norm_sq]
  refine ⟨integral_mono hint hQ fun x => norm_sq_le_sum_sq_jet (c.1 x), ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hQ (hint.const_mul 16) fun x => sum_sq_jet_le_norm_sq (c.1 x)

/-- The two equations of the source: a configuration is a monopole exactly when, almost
everywhere, `D_A ψ = 0` and `∗(F_A + i η) = (1/2) q(ψ)`, the second one in its three components
in the frame. -/
theorem isMonopole_iff (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) :
    IsMonopole he u η c ↔ ∀ᵐ x ∂frameVolume e,
      dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun i => ((c.1 x).2 i).1) = 0 ∧
      ∀ k, curvature he u x (c.1 x).1.2 (fun i => ((c.1 x).2 i).2) (k + 1) (k + 2)
          + η x ![e (k + 1) x, e (k + 2) x] =
        (1 / 2) * (quadratic (direction he u x) (c.1 x).1.1 (Pi.single k 1)).im := by
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [seibergWittenAt, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff,
    Pi.zero_apply, sub_eq_zero]
  exact and_congr Iff.rfl (forall_congr' fun k => eq_comm)

/-- A monopole for the perturbations `i η` and `i η'` at once forces `∗η = ∗η'` almost
everywhere: the perturbation is determined by the solution. -/
theorem IsMonopole.perturbation_unique {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {c : Configuration he} (h : IsMonopole he u η c) (h' : IsMonopole he u η' c) :
    ∀ᵐ x ∂frameVolume e, ∀ k,
      η x ![e (k + 1) x, e (k + 2) x] = η' x ![e (k + 1) x, e (k + 2) x] := by
  filter_upwards [(isMonopole_iff he u η c).mp h, (isMonopole_iff he u η' c).mp h'] with x hx hx' k
  linarith [hx.2 k, hx'.2 k]

/-- Being a monopole depends on the perturbation only through the components of its Hodge star,
almost everywhere. -/
theorem isMonopole_congr (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (c : Configuration he)
    (h : ∀ᵐ x ∂frameVolume e, ∀ k,
      η x ![e (k + 1) x, e (k + 2) x] = η' x ![e (k + 1) x, e (k + 2) x]) :
    IsMonopole he u η c ↔ IsMonopole he u η' c := by
  rw [isMonopole_iff, isMonopole_iff]
  refine Filter.eventually_congr ?_
  filter_upwards [h] with x hx
  simp only [hx]

/-- The pointwise identity `|F_A + i η| = (1/4) |ψ|²` for a monopole, for a nowhere vanishing
vector field: it comes from the second equation and `|q(ψ)| = (1/2) |ψ|²`. -/
theorem IsMonopole.sum_sq_curvature {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} (hu : ∀ y, u y ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {c : Configuration he}
    (h : IsMonopole he u η c) :
    ∀ᵐ x ∂frameVolume e,
      ∑ k : Fin 3, (curvature he u x (c.1 x).1.2 (fun i => ((c.1 x).2 i).2) (k + 1) (k + 2)
          + η x ![e (k + 1) x, e (k + 2) x]) ^ 2 = (1 / 16) * normSq (c.1 x).1.1 ^ 2 := by
  filter_upwards [(isMonopole_iff he u η c).mp h] with x hx
  have hn : direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 := by
    have h := direction_dotProduct_self he u x (hu x)
    simp only [dotProduct, Fin.sum_univ_three] at h
    linarith
  have hq := quadratic_norm_sq (direction he u x) hn (c.1 x).1.1
  rw [Finset.sum_congr rfl fun k _ => by rw [hx.2 k]]
  simp only [mul_pow, ← Finset.mul_sum, hq]
  ring

/-- **The Seiberg-Witten map is equivariant under smooth gauge transformations, on every
three-manifold**, Lemma (I, 2.5) of the source.  Let `M` be a Hausdorff, σ-compact
three-manifold without boundary with a smooth frame, `u` a nowhere vanishing vector field whose
direction is smooth, and `γ` a smooth function of modulus one.  If `γ` carries the configuration
`c = (ψ, A)` of class `L²_1` to `c'`, that is `c' = (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)`, then almost
everywhere the Seiberg-Witten map at `c'` is the one at `c` with its spinor component multiplied
by `γ⁻¹` and its one-form component unchanged, which is the linear action (I, 6) of `γ` on the
target of the map. -/
theorem GaugeCarries.ae_seibergWittenAt_of_contMDiff [T2Space M] [SigmaCompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) {c c' : Configuration he}
    (h : GaugeCarries he u γ c c') :
    ∀ᵐ x ∂frameVolume e, seibergWittenAt he u η x (c'.1 x) =
      (spinorSMul (direction he u x) (γ x)⁻¹ (seibergWittenAt he u η x (c.1 x)).1,
        (seibergWittenAt he u η x (c.1 x)).2) := by
  obtain ⟨θ, dθ, hcl, hj⟩ := h.2.2.exists_ae_jet_of_contMDiff hdir hγ hγ1
  filter_upwards [hj] with x hc
  have hinv : (γ x)⁻¹ = starRingEnd ℂ (γ x) := Complex.inv_eq_conj (hγ1 x)
  have hz : (starRingEnd ℂ (γ x)).re ^ 2 + (starRingEnd ℂ (γ x)).im ^ 2 = 1 := by
    have h2 := Complex.sq_norm (γ x)
    rw [hγ1 x, Complex.normSq_apply] at h2
    simp only [Complex.conj_re, Complex.conj_im]
    nlinarith [h2]
  have hG := seibergWittenAt_gauge he u hu η x (starRingEnd ℂ (γ x)) hz (θ x) (dθ x) (hcl x)
    (c.1 x).1.1 (c.1 x).1.2 (fun j => ((c.1 x).2 j).1) (fun j => ((c.1 x).2 j).2)
  rw [hc, hinv]
  exact hG

/-- **The set of monopoles is invariant under smooth gauge transformations, on every
three-manifold**, Lemma (I, 2.5) of the source.  Let `M` be a Hausdorff, σ-compact
three-manifold without boundary with a smooth frame, `u` a nowhere vanishing vector field whose
direction is smooth, and `γ` a smooth function of modulus one.  If `γ` carries the configuration
`c` of class `L²_1` to `c'`, then `c'` is a monopole for the perturbation `i η` exactly when `c`
is: the Seiberg-Witten map of `c'` is that of `c` with its spinor component multiplied by
`γ⁻¹`. -/
theorem isMonopole_iff_of_gaugeCarries_of_contMDiff [T2Space M] [SigmaCompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) {c c' : Configuration he}
    (h : GaugeCarries he u γ c c') :
    IsMonopole he u η c' ↔ IsMonopole he u η c := by
  have key := h.ae_seibergWittenAt_of_contMDiff hu hdir η hγ hγ1
  unfold IsMonopole
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · filter_upwards [hm, key] with x hx hk
    rw [hk] at hx
    have h1 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hne : γ x ≠ 0 := by
      intro h0
      have h3 := hγ1 x
      rw [h0, norm_zero] at h3
      exact zero_ne_one h3
    have h3 := spinorSMul_mul (direction he u x) (direction_sq_add_sq_add_sq he u (hu x))
      (γ x) (γ x)⁻¹ (seibergWittenAt he u η x (c.1 x)).1
    rw [mul_inv_cancel₀ hne, spinorSMul_one, h1] at h3
    refine Prod.ext ?_ h2
    rw [h3]
    simp [spinorSMul]
  · filter_upwards [hm, key] with x hx hk
    rw [hk, hx]
    refine Prod.ext ?_ rfl
    simp [spinorSMul]

/-- The zero configuration is a monopole for the spin-c structure of a frame field exactly when
the Hodge star of the perturbation vanishes almost everywhere. -/
theorem isMonopole_zero_iff (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 3)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    IsMonopole he (e j) η 0 ↔
      ∀ᵐ x ∂frameVolume e, ∀ k, η x ![e (k + 1) x, e (k + 2) x] = 0 := by
  have h0 : ∀ᵐ x ∂frameVolume e, ((0 : Configuration he).1 x) = 0 :=
    Lp.coeFn_zero _ _ _
  refine Filter.eventually_congr ?_
  filter_upwards [h0] with x hx
  rw [hx]
  have h1 := seibergWittenAt_reducible he (e j) η x 0 0
  have h2 : (((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ)),
      fun i : Fin 3 => ((0 : ℍ[ℝ]), (0 : Fin 3 → Fin 3 → ℝ) i)) = 0 := rfl
  rw [h2] at h1
  rw [h1]
  simp [Prod.ext_iff, funext_iff, curvature_frame_zero]

/-- The zero configuration solves the unperturbed equations for the spin-c structure of a frame
field: the reducible solution with the flat base gauge field. -/
theorem isMonopole_zero (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 3) :
    IsMonopole he (e j) 0 0 :=
  (isMonopole_zero_iff he j 0).mpr (Filter.Eventually.of_forall fun _ _ => rfl)

/-- The perturbed Chern-Simons-Dirac functional of the source, Definitions (I, 2.6) and
(III, 2.1), in the frame model:
`csd_η (ψ, A) = (1/2) ∫ (⟨ψ, D_A ψ⟩ dv + (A - A₀) ∧ (F_A + F_{A₀} + 2 i η))`
for the configuration with spinor `ψ` and gauge field `A = A₀ + i a`.  The real part of the
inner product is taken, and `(i a) ∧ (i ω) = -(∑ k, a k * ω (e (k + 1), e (k + 2))) dv` for a
real two-form `ω`; the derivative components of the configuration enter the Dirac operator and
the curvature `F_A / i`, and `F_{A₀} / i` is the curvature at zero.  The value is `0` when the
integrand is not integrable. -/
noncomputable def chernSimonsDirac (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (c : Configuration he) : ℝ :=
  (1 / 2) * ∫ x,
    ((spinorInner (direction he u x) (c.1 x).1.1
        (dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun i => ((c.1 x).2 i).1))).re
      - ∑ k, (c.1 x).1.2 k *
          (curvature he u x (c.1 x).1.2 (fun i => ((c.1 x).2 i).2) (k + 1) (k + 2)
            + curvature he u x 0 0 (k + 1) (k + 2) + 2 * η x ![e (k + 1) x, e (k + 2) x]))
    ∂frameVolume e

/-- The configuration `c` is continuously differentiable: almost everywhere for the volume of
the frame its value is a continuously differentiable pair `f` of a spinor and a one-form, and
its derivative components are the derivatives of `f` along the fields of the frame. -/
def Configuration.IsContDiff {he : IsLocalFrameOn I E ∞ e univ} (c : Configuration he) : Prop :=
  ∃ f : M → ℍ[ℝ] × (Fin 3 → ℝ), ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 f ∧
    ∀ᵐ x ∂frameVolume e, c.1 x = (f x, fun i => frameDeriv e i f x)

open scoped Matrix in
/-- The `L²` scalar product of the source on pairs of a spinor and a one-form, before
Proposition (I, 2.7), for the volume of the frame:
`(v, w) = ∫ (Re ⟨v.1, w.1⟩ + ⟨v.2, w.2⟩) dv`.  The value is `0` when the integrand is not
integrable. -/
noncomputable def l2Pairing (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (v w : M → ℍ[ℝ] × (Fin 3 → ℝ)) : ℝ :=
  ∫ x, ((spinorInner (direction he u x) (v x).1 (w x).1).re + (v x).2 ⬝ᵥ (w x).2) ∂frameVolume e

/-- The infinitesimal gauge direction at the configuration `c = (ψ, A₀ + i a)` of the real
function `w`, Proposition (I, 2.8) of the source for the infinitesimal gauge transformation
`i w`: the pair `G_c (i w) = (-i w ψ, 2 i dw)` of a spinor and a one-form, the one-form `2 dw`
given by its components in the frame. -/
noncomputable def gaugeDirection (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : Configuration he) (w : M → ℝ) (x : M) :
    ℍ[ℝ] × (Fin 3 → ℝ) :=
  (-w x • spinorSMul (direction he u x) Complex.I (c.1 x).1.1, fun k => 2 * frameDeriv e k w x)

/-- The integral of `dw ∧ η` for a function `w` and a two-form `η`, for the volume of the frame:
`(dw ∧ η) (e 0, e 1, e 2) = ∑ k, (e k w) * η (e (k + 1), e (k + 2))`, indices modulo three.  The
form `η` is closed in the weak sense when this integral vanishes for every smooth `w` with
compact support.  The value is `0` when the integrand is not integrable. -/
noncomputable def wedgeIntegral (e : Fin 3 → (x : M) → TangentSpace I x) (w : M → ℝ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  ∫ x, ∑ k, frameDeriv e k w x * η x ![e (k + 1) x, e (k + 2) x] ∂frameVolume e

/-- **Monopoles are the critical points of the perturbed Chern-Simons-Dirac functional, whose
`L²` gradient is the Seiberg-Witten map**: Definition (III, 2.2), Proposition (I, 2.7) and
formula (III, 5) of the source, on every compact Hausdorff three-manifold without boundary with
a smooth frame, for the spin-c structure of a nowhere vanishing field `u` whose direction is
continuously differentiable and a perturbation `i η` with integrable components.  Let `c` be a
continuously differentiable configuration.  For every continuously differentiable configuration
`d = (φ, b)` the derivative of `csd_η (c + t d)` at `t = 0` is the `L²` product
`∫ (Re ⟨SW_η c, φ⟩ + ⟨SW_η c, b⟩) dv` of the Seiberg-Witten map of `c` with `d`; and `c` is a
monopole exactly when all these derivatives vanish.  The functional is a cubic polynomial in
`t`; the Dirac operator is moved from `φ` to the spinor of `c` and the exterior derivative from
`b` to the one-form of `c` by the divergence theorem for the frame, where the spin connection
accounts for the divergences of the frame fields and the term `-(1/2) ψ (e_i n) n` of the
connection on spinors cancels the derivative of the complex structure, and the quadratic term
`(1/2) q(ψ)` comes from the Clifford multiplication by `b`.  For the converse the Seiberg-Witten
map of `c` is continuous and `L²` orthogonal to all smooth pairs, so it vanishes. -/
theorem isMonopole_iff_hasDerivAt_chernSimonsDirac [T2Space M] [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k, Integrable (fun x => η x ![e (k + 1) x, e (k + 2) x]) (frameVolume e))
    {c : Configuration he} (hc : c.IsContDiff) :
    (∀ d : Configuration he, d.IsContDiff →
      HasDerivAt (fun t : ℝ => chernSimonsDirac he u η (c + t • d))
        (l2Pairing he u (fun x => seibergWittenAt he u η x (c.1 x)) fun x => (d.1 x).1) 0) ∧
      (IsMonopole he u η c ↔ ∀ d : Configuration he, d.IsContDiff →
        HasDerivAt (fun t : ℝ => chernSimonsDirac he u η (c + t • d)) 0 0) := by
  obtain ⟨f, hf, hcf⟩ := hc
  have hk : ∀ i x, direction he u x ⬝ᵥ frameDeriv e i (direction he u) x = 0 :=
    fun i x => direction_dotProduct_frameDeriv he u hu x i
  -- the pairing with a configuration given by a continuously differentiable pair
  have hval : ∀ (d : Configuration he) (g : M → ℍ[ℝ] × (Fin 3 → ℝ)),
      (∀ᵐ x ∂frameVolume e, d.1 x = (g x, fun i => frameDeriv e i g x)) →
      l2Pairing he u (fun x => seibergWittenAt he u η x (c.1 x)) (fun x => (d.1 x).1) =
      ∫ x, configurationPairing
        (seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)) (g x) ∂frameVolume e := by
    intro d g hd
    unfold l2Pairing
    refine integral_congr_ae ?_
    filter_upwards [hcf, hd] with x hx2 hx3
    rw [hx2, hx3]
    rfl
  -- the gradient
  have grad : ∀ (d : Configuration he) (g : M → ℍ[ℝ] × (Fin 3 → ℝ)),
      ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 g →
      (∀ᵐ x ∂frameVolume e, d.1 x = (g x, fun i => frameDeriv e i g x)) →
      HasDerivAt (fun t : ℝ => chernSimonsDirac he u η (c + t • d))
        (l2Pairing he u (fun x => seibergWittenAt he u η x (c.1 x)) fun x => (d.1 x).1) 0 := by
    intro d g hg hd
    have key := hasDerivAt_integral_chernSimonsDiracDensity (η := η) he hdir hk hη hf hg
    have hfun : (fun t : ℝ => chernSimonsDirac he u η (c + t • d)) =
        fun t : ℝ => (1 / 2 : ℝ) * ∫ x, chernSimonsDiracDensity he u η x
          ((f x, fun i => frameDeriv e i f x) + t • (g x, fun i => frameDeriv e i g x))
          ∂frameVolume e := by
      funext t
      unfold chernSimonsDirac
      congr 1
      refine integral_congr_ae ?_
      have h1 : ∀ᵐ x ∂frameVolume e, (c + t • d).1 x = c.1 x + t • d.1 x := by
        filter_upwards [Lp.coeFn_add c.1 (t • d.1), Lp.coeFn_smul t d.1] with x hx1 hx2
        have e1 : ((c + t • d : Configuration he).1) = c.1 + t • d.1 := rfl
        rw [e1, hx1, Pi.add_apply, hx2, Pi.smul_apply]
      filter_upwards [h1, hcf, hd] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      rfl
    rw [hfun, hval d g hd]
    exact key
  have grad' : ∀ d : Configuration he, d.IsContDiff →
      HasDerivAt (fun t : ℝ => chernSimonsDirac he u η (c + t • d))
        (l2Pairing he u (fun x => seibergWittenAt he u η x (c.1 x)) fun x => (d.1 x).1) 0 := by
    rintro d ⟨g, hg, hd⟩
    exact grad d g hg hd
  refine ⟨grad', ⟨fun hmon d hd => ?_, fun hcrit => ?_⟩⟩
  · have h := grad' d hd
    have hz : l2Pairing he u (fun x => seibergWittenAt he u η x (c.1 x))
        (fun x => (d.1 x).1) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hmon] with x hx
      rw [hx]
      simp [spinorInner]
    rwa [hz] at h
  · have hJ : Continuous fun x => (f x, fun i => frameDeriv e i f x) :=
      hf.continuous.prodMk (continuous_pi fun i => continuous_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hf le_rfl)
    have hzero := ae_seibergWittenAt_eq_zero_of_integral_configurationPairing_eq_zero (η := η)
      he hdir hη hJ (fun g hg => by
        have hg1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 g := hg.of_le (by simp)
        obtain ⟨J, hJm, hd⟩ := exists_mem_frameSobolevJets_of_contMDiff he hg1
        have hd' : Configuration.IsContDiff (⟨J, hJm⟩ : Configuration he) := ⟨g, hg1, hd⟩
        have h0 := (grad ⟨J, hJm⟩ g hg1 hd).unique (hcrit _ hd')
        rw [← h0, hval ⟨J, hJm⟩ g hd])
    change ∀ᵐ x ∂frameVolume e, _ = 0
    filter_upwards [hzero, hcf] with x hx h2
    rw [h2]
    exact hx

/-- **A perturbation with a monopole is closed**, and the Seiberg-Witten map is orthogonal to the
gauge orbits up to its exterior derivative: the remark after Definition (III, 2.2) of the source,
`G^* ∘ SW_η = G^* ∘ SW - 2 d^* (∗η)` with `G^* ∘ SW = 0`, in weak form, on every compact
Hausdorff three-manifold without boundary with a smooth frame, for the spin-c structure of a
nowhere vanishing field `u` with smooth direction.  For a continuously differentiable
configuration `c = (ψ, A₀ + i a)`, a perturbation `i η` with integrable components and a smooth
real function `w`, the `L²` product of `SW_η c` with the infinitesimal gauge direction
`G_c (i w) = (-i w ψ, 2 i dw)` is `-2 ∫ dw ∧ η`.  So the unperturbed map is orthogonal to the
gauge orbits, and if `c` is a monopole for `i η` then `∫ dw ∧ η = 0`: the equations force the
perturbation to be closed, which is why the source perturbs by closed forms.  The proof uses the
factor `1/2` between `q(ψ)` and the Dirac operator a second time, the commutators of the
derivatives along the frame, and the closedness of the curvature `-n · (e i n × e j n)` of the
base gauge field. -/
theorem l2Pairing_seibergWittenAt_gaugeDirection [T2Space M] [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k, Integrable (fun x => η x ![e (k + 1) x, e (k + 2) x]) (frameVolume e))
    {c : Configuration he} (hc : c.IsContDiff) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
    l2Pairing he u (fun x => seibergWittenAt he u η x (c.1 x)) (gaugeDirection he u c w) =
      -2 * wedgeIntegral e w η ∧
    (IsMonopole he u η c → wedgeIntegral e w η = 0) := by
  have hpair : l2Pairing he u (fun x => seibergWittenAt he u η x (c.1 x))
      (gaugeDirection he u c w) = -2 * wedgeIntegral e w η := by
    obtain ⟨f, hf, hcf⟩ := hc
    have key := integral_configurationPairing_seibergWittenAt_gaugeDirectionField (η := η) he
      hdir (fun x => direction_sq_add_sq_add_sq _ u (hu x))
      (fun i x => direction_dotProduct_frameDeriv he u hu x i) hη hf hw
    unfold l2Pairing wedgeIntegral
    rw [← key]
    refine integral_congr_ae ?_
    filter_upwards [hcf] with x hx
    simp only [gaugeDirection]
    rw [hx]
    simp only [gaugeDirectionField, configurationPairing, spinorInner, spinorSMul]
    simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    simp
  refine ⟨hpair, fun hmon => ?_⟩
  have hz : l2Pairing he u (fun x => seibergWittenAt he u η x (c.1 x))
      (gaugeDirection he u c w) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hmon] with x hx
    rw [hx]
    simp [spinorInner]
  rw [hz] at hpair
  linarith

/-- **The monopoles do not depend on the orthonormal frame.**  Let `e` be a smooth frame of a
compact Hausdorff three-manifold without boundary, and let `e' i = ∑ j, A i j • e j` be a second
smooth frame, with `A` a map into the rotation group `SO(3)`: the two frames are orthonormal for
one metric and define one orientation.  Let `u` be a smooth vector field without zeros.  Every
configuration `c = (ψ, A₀ + i a)` of `e` has a configuration `c'` of `e'` whose spinor is the
rotation of `ψ` by `A` (`SeibergWitten.rotQ`: `A` acts on the imaginary part of the quaternion)
and whose one-form has the components `∑ j, A i j (a j - β j)`, where `β` is the difference of
the two base gauge fields (`SeibergWitten.frameRotationForm`); and `c` is a monopole of `e` if
and only if `c'` is a monopole of `e'`, for every perturbation `η`.  So the equations of the
frame model are those of the metric and the orientation, not of the frame. -/
theorem exists_configuration_isMonopole_iff_of_frames_of_specialOrthogonalGroup [T2Space M]
    [CompactSpace M] {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (c : Configuration he) :
    ∃ c' : Configuration he',
      (∀ᵐ x ∂frameVolume e', (c'.1 x).1.1 = rotQ (A x) (c.1 x).1.1 ∧
        ∀ i, (c'.1 x).1.2 i = ∑ j, A x i j * ((c.1 x).1.2 j - frameRotationForm he e' u j x)) ∧
      (IsMonopole he u η c ↔ IsMonopole he' u η c') := by
  obtain ⟨hM, hO, hdet⟩ := frameMatrix_of_specialOrthogonalGroup he hA hAe
  obtain ⟨c', hc', h⟩ :=
    exists_configuration_isMonopole_iff_of_rotation he he' hO hdet hu hu0 η c
  refine ⟨c', ?_, h⟩
  filter_upwards [hc'] with x hx
  rw [hx, ← hM x]
  exact ⟨rfl, fun i => rfl⟩

/-- **Existence of monopoles does not depend on the orthonormal frame**: for two smooth frames
of a compact Hausdorff three-manifold without boundary which differ by a map into the rotation
group `SO(3)`, and a smooth vector field `u` without zeros, there is an `η`-monopole for one
frame if and only if there is one for the other. -/
theorem exists_isMonopole_iff_of_frames_of_specialOrthogonalGroup [T2Space M] [CompactSpace M]
    {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (∃ c : Configuration he, IsMonopole he u η c) ↔
      ∃ c' : Configuration he', IsMonopole he' u η c' := by
  obtain ⟨-, hO, hdet⟩ := frameMatrix_of_specialOrthogonalGroup he hA hAe
  exact exists_isMonopole_iff_of_rotation he he' hO hdet hu hu0 η

/-- **The rotation of configurations is a bijection.**  For two smooth frames of a compact
Hausdorff three-manifold without boundary which differ by a rotation at every point, and a
smooth vector field `u` without zeros, there is a bijection from the configurations of `e` to
those of `e'` which carries every configuration to one with the rotated jet
(`SeibergWitten.rotatedJet`) almost everywhere: the rotation back undoes it, and a configuration
is determined by its spinor and its one-form. -/
theorem exists_equiv_configuration_rotatedJet [T2Space M] [CompactSpace M]
    {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x).transpose = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ R : Configuration he ≃ Configuration he',
      ∀ c, ∀ᵐ x ∂frameVolume e', (R c).1 x = rotatedJet he e' u x (c.1 x) := by
  have hT : ∀ x, frameMatrix he' e x = (frameMatrix he e' x).transpose :=
    fun x => frameMatrix_eq_transpose he he' (hA x)
  have hA' : ∀ x, frameMatrix he' e x * (frameMatrix he' e x).transpose = 1 := by
    intro x
    rw [hT x, Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp (hA x)
  have hdet' : ∀ x, (frameMatrix he' e x).det = 1 := by
    intro x
    rw [hT x, Matrix.det_transpose]
    exact hdet x
  choose F hF using exists_configuration_rotatedJet he he' hA hu hu0
  choose G hG using exists_configuration_rotatedJet he' he hA' hu hu0
  refine ⟨⟨F, G, fun c => ?_, fun c' => ?_⟩, hF⟩
  · refine configuration_eq_of_ae_eq _ _ ?_
    filter_upwards [hG (F c),
      (frameVolume_absolutelyContinuous_of_frames he' he).ae_le (hF c)] with x hx1 hx2
    rw [hx1, hx2, fst_rotatedJet_rotatedJet he he' hA hdet]
  · refine configuration_eq_of_ae_eq _ _ ?_
    filter_upwards [hF (G c'),
      (frameVolume_absolutelyContinuous_of_frames he he').ae_le (hG c')] with x hx1 hx2
    rw [hx1, hx2, fst_rotatedJet_rotatedJet he' he hA' hdet']

/-- **The configuration spaces and the monopoles of two orthonormal frames correspond.**  Let
`e` and `e' i = ∑ j, A i j • e j` be smooth frames of a compact Hausdorff three-manifold
without boundary, with `A` a map into the rotation group `SO(3)`, and let `u` be a smooth vector
field without zeros.  There is a bijection `R` from the configurations of `e` to those of `e'`
such that `R (ψ, A₀ + i a)` has the spinor `rotQ A ψ` and the one-form with the components
`∑ j, A i j (a j - β j)`, and `c` is an `η`-monopole of `e` if and only if `R c` is an
`η`-monopole of `e'`, for every perturbation `η`. -/
theorem exists_equiv_configuration_isMonopole_iff_of_frames_of_specialOrthogonalGroup
    [T2Space M] [CompactSpace M] {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ R : Configuration he ≃ Configuration he', ∀ c : Configuration he,
      (∀ᵐ x ∂frameVolume e', ((R c).1 x).1.1 = rotQ (A x) (c.1 x).1.1 ∧
        ∀ i, ((R c).1 x).1.2 i
          = ∑ j, A x i j * ((c.1 x).1.2 j - frameRotationForm he e' u j x)) ∧
      ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
        IsMonopole he u η c ↔ IsMonopole he' u η (R c) := by
  obtain ⟨hM, hO, hdet⟩ := frameMatrix_of_specialOrthogonalGroup he hA hAe
  obtain ⟨R, hR⟩ := exists_equiv_configuration_rotatedJet he he' hO hdet hu hu0
  refine ⟨R, fun c => ⟨?_, fun η => isMonopole_iff_of_rotatedJet he he' hO hdet hu hu0 η (hR c)⟩⟩
  filter_upwards [hR c] with x hx
  rw [hx, ← hM x]
  exact ⟨rfl, fun i => rfl⟩

/-- **The monopoles depend only on the spin-c structure of the field.**  Let `u` be a smooth
vector field without zeros on a compact Hausdorff three-manifold without boundary with a frame,
and `g` a smooth map to the unit quaternions which conjugates the direction `n` of `u` into that
of a second field `u'`, `n' = star g * n * g`: right multiplication by `g` is then an
isomorphism of the two spin-c structures.  There is a bijection `R` of the configurations such
that `R (ψ, A₀ + i a)` has the spinor `ψ g` and the one-form `a + θ`
(`SeibergWitten.conjugationForm`), and `c` is an `η`-monopole for `u` if and only if `R c` is one
for `u'`, for every perturbation `η`. -/
theorem exists_equiv_configuration_isMonopole_iff_of_conjugation [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {u u' : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {g : M → ℍ[ℝ]} (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x) :
    ∃ R : Configuration he ≃ Configuration he, ∀ c : Configuration he,
      (∀ᵐ x ∂frameVolume e,
        ((R c).1 x).1 = ((c.1 x).1.1 * g x, (c.1 x).1.2 + conjugationForm he u g x)) ∧
      ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
        IsMonopole he u η c ↔ IsMonopole he u' η (R c) := by
  have hdir := contMDiff_direction he u hu hu0
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    direction_dotProduct_self he u x (hu0 x)
  have hone : ∀ x, g x * star (g x) = 1 := fun x => by
    rw [Quaternion.self_mul_star, hg1, Quaternion.coe_one]
  have hone' : ∀ x, star (g x) * g x = 1 := fun x => by
    rw [Quaternion.star_mul_self, hg1, Quaternion.coe_one]
  have hne : ∀ x, g x ≠ 0 := fun x h0 => by simpa [h0] using hg1 x
  have hdir' := contMDiff_direction_conj hdir hg h
  choose F hF using exists_configuration_conjugationJet (he := he) (u := u) hdir hg
  choose G hG using exists_configuration_conjugationJet (he := he) (u := u') hdir'
    (contMDiff_star_quaternion hg)
  have hform := conjugationForm_star hg hg1 h
  refine ⟨⟨F, G, fun c => ?_, fun c => ?_⟩, fun c => ⟨?_, fun η => ?_⟩⟩
  · refine configuration_eq_of_ae_eq _ _ ?_
    filter_upwards [hG (F c), hF c] with x hx1 hx2
    rw [hx1, hx2]
    simp only [conjugationJet, mul_assoc, hone, mul_one, hform, add_neg_cancel_right]
  · refine configuration_eq_of_ae_eq _ _ ?_
    filter_upwards [hF (G c), hG c] with x hx1 hx2
    rw [hx1, hx2]
    simp only [conjugationJet, mul_assoc, hone', mul_one, hform, neg_add_cancel_right]
  · filter_upwards [hF c] with x hx
    show ((F c).1 x).1 = _
    rw [hx]
    rfl
  · show IsMonopole he u η c ↔ IsMonopole he u' η (F c)
    have key : ∀ᵐ x ∂frameVolume e, seibergWittenAt he u' η x ((F c).1 x) =
        ((seibergWittenAt he u η x (c.1 x)).1 * g x, (seibergWittenAt he u η x (c.1 x)).2) := by
      filter_upwards [hF c] with x hx
      rw [hx]
      exact seibergWittenAt_conjugationJet hdir hn hg hg1 h η x (c.1 x)
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · filter_upwards [hm, key] with x hx hk
      rw [hk, hx]
      exact Prod.ext (zero_mul _) rfl
    · filter_upwards [hm, key] with x hx hk
      rw [hk] at hx
      have h1 := congrArg Prod.fst hx
      have h2 := congrArg Prod.snd hx
      simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
      exact Prod.ext ((mul_eq_zero.1 h1).resolve_right (hne x)) h2

/-- **Existence of monopoles depends only on the spin-c structure of the field**: two fields
whose directions are conjugate by a smooth map to the unit quaternions have an `η`-monopole
together, for every perturbation `η`. -/
theorem exists_isMonopole_iff_of_conjugation [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {u u' : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {g : M → ℍ[ℝ]} (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (∃ c, IsMonopole he u η c) ↔ ∃ c, IsMonopole he u' η c := by
  obtain ⟨R, hR⟩ :=
    exists_equiv_configuration_isMonopole_iff_of_conjugation he hu hu0 hg hg1 h
  refine ⟨fun ⟨c, hc⟩ => ⟨R c, ((hR c).2 η).1 hc⟩, fun ⟨c, hc⟩ => ⟨R.symm c, ?_⟩⟩
  refine ((hR (R.symm c)).2 η).2 ?_
  rwa [R.apply_symm_apply]

/-- **The monopoles depend on the field only through its spin-c structure**, which is the class
of the field for the relation `SmoothEulerStructure.Homologous`.  For homologous smooth fields
`u`, `u'` without zeros on a compact Hausdorff three-manifold without boundary with a frame there
are a smooth map `g` to the unit quaternions with `n' = star g * n * g` for the two directions and
a bijection `R` of the configurations with `R (ψ, A₀ + i a) = (ψ g, A₀' + i (a + θ))` such that
`c` is an `η`-monopole for `u` if and only if `R c` is one for `u'`, for every perturbation
`η`. -/
theorem exists_equiv_configuration_isMonopole_iff_of_homologous [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {u u' : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)))
    (hu'0 : ∀ x, u' x ≠ 0) (h : SmoothEulerStructure.Homologous I u u') :
    ∃ g : M → ℍ[ℝ], (∀ x, normSq (g x) = 1 ∧
        imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x) ∧
      ∃ R : Configuration he ≃ Configuration he, ∀ c : Configuration he,
        (∀ᵐ x ∂frameVolume e,
          ((R c).1 x).1 = ((c.1 x).1.1 * g x, (c.1 x).1.2 + conjugationForm he u g x)) ∧
        ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
          IsMonopole he u η c ↔ IsMonopole he u' η (R c) := by
  obtain ⟨g, hg, hg1, hgc⟩ := exists_conjugating_of_homologous he hu hu0 hu' hu'0 h
  exact ⟨g, fun x => ⟨hg1 x, hgc x⟩,
    exists_equiv_configuration_isMonopole_iff_of_conjugation he hu hu0 hg hg1 hgc⟩

/-- **Existence of monopoles depends only on the spin-c structure**: homologous fields have an
`η`-monopole together, for every perturbation `η`. -/
theorem exists_isMonopole_iff_of_homologous [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {u u' : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)))
    (hu'0 : ∀ x, u' x ≠ 0) (h : SmoothEulerStructure.Homologous I u u')
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (∃ c, IsMonopole he u η c) ↔ ∃ c, IsMonopole he u' η c := by
  obtain ⟨g, hg, hg1, hgc⟩ := exists_conjugating_of_homologous he hu hu0 hu' hu'0 h
  exact exists_isMonopole_iff_of_conjugation he hu hu0 hg hg1 hgc η

end General

section ClosedManifold

/-- **The moduli space is well defined**, the remark after Definition (III, 2.2) of the source: on a
closed three-manifold with a frame, gauge equivalent configurations are `η`-monopoles together. -/
theorem isMonopole_iff_of_gaugeEquivalent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hE : Module.finrank ℝ E = 3)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {c c' : Configuration he} (h : GaugeEquivalent he u c c') :
    IsMonopole he u η c ↔ IsMonopole he u η c' :=
  h.isMonopole_iff hE

/-- **The key estimate**, Propositions (II, 3.6) and (III, 2.5) of the source: on a closed
three-manifold let `s` be a lower bound of the scalar curvature of the metric of the frame
(`SeibergWitten.frameScalarCurvature`) and `B` an upper bound of the norm of a smooth perturbation
`η`.  Then every `η`-monopole `(ψ, A)` has `|ψ|² ≤ max 0 (-2 s + 4 B)`.  The source prints `2 B`;
`SeibergWitten.exists_isMonopole_torusFrame_norm_sq_eq` shows that the factor `4` is needed. -/
theorem IsMonopole.norm_sq_le_max {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hE : Module.finrank ℝ E = 3)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {c : Configuration he}
    (hc : IsMonopole he u η c) {s B : ℝ} (hs : ∀ x, s ≤ frameScalarCurvature he x)
    (hB : ∀ x, √(∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2) ≤ B) :
    ∀ᵐ x ∂frameVolume e, ‖(c.1 x).1.1‖ ^ 2 ≤ max 0 (-2 * s + 4 * B) :=
  hc.norm_sq_le_max_of_contMDiff hE ⟨hu, hu0⟩ hη hs hB

open AlgebraicTopology CategoryTheory in
/-- **Reducible monopoles exist for the perturbations of one cohomology class**, Proposition
(III, 2.7) of the source.  On a closed three-manifold `M` with orientation `o` let `g ∈ H₁(M)` be
the class of the spin-c structure of the field `u` (`SeibergWitten.IsTuraevClass`): twice `g` is
dual to the canonical class `c(σ)`.  For a closed two-form `η` of class `L²_k` there is an
`η`-monopole whose spinor vanishes exactly when `[i η] = 2 π i c(σ)`, formula (III, 13): for every
smooth map `θ` from `M` to the circle, with class `α`, the integral of `(dθ / 2 π) ∧ η` is
`4 π α g`. -/
theorem exists_isMonopole_reducible_iff_class.{v} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type v} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    {e : Fin 3 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {u : (x : M) → TangentSpace I x}
    (o : Manifold.Orientation I M) {g : ((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of M)} (hg : IsTuraevClass o he u g) {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : η ∈ closedTwoForms he k) :
    (∃ c : Configuration he, IsMonopole he u η c ∧ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) ↔
      ∀ (θ : M → ℂ) (α : (((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of M)) →+ ℤ),
        ContMDiff I 𝓘(ℝ, ℂ) ∞ θ → IsWindingHom θ α →
          Manifold.integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) η) =
            4 * Real.pi * α g :=
  exists_isMonopole_ae_eq_zero_iff_of_isTuraevClass o hg hη

end ClosedManifold

section HilbertSpace

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The configuration space is complete: on every three-manifold without boundary with a smooth
frame the configurations form a closed subspace of the space `L²` of jets. -/
theorem completeSpace_configuration (he : IsLocalFrameOn I E ∞ e univ) :
    CompleteSpace (Configuration he) :=
  completeSpace_frameSobolevJets he

/-- The configuration space is a real Hilbert space up to an equivalent norm, as in the source:
on every three-manifold without boundary with a smooth frame it is linearly homeomorphic to a
complete real inner product space. -/
theorem exists_hilbert_continuousLinearEquiv_configuration (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ (H : Type uM) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (Configuration he ≃L[ℝ] H) :=
  exists_hilbert_continuousLinearEquiv_frameSobolevJets he

end HilbertSpace

section FlatConfiguration

/-- Almost everywhere for the volume of the coordinate frame means almost everywhere for
Lebesgue measure. -/
theorem ae_frameVolume_stdFrame :
    ae (frameVolume stdFrame) = ae (volume : Measure (Fin 3 → ℝ)) := by
  rw [frameVolume_stdFrame]

/-- The weak derivatives of a configuration on flat space are weak partial derivatives in the
classical sense: `∫ w (∂c/∂(x i)) = -∫ (∂w/∂(x i)) c` for every test function `w`. -/
theorem configuration_integral_smul_stdFrame (c : Configuration isLocalFrameOn_stdFrame)
    (i : Fin 3) {w : (Fin 3 → ℝ) → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ∫ x, w x • (c.1 x).2 i = -∫ x, fderiv ℝ w x (Pi.single i 1) • (c.1 x).1 :=
  (isWeakFrameDeriv_stdFrame_iff.mp (c.2 i) w hw hwc).2.2

/-- A real example: on flat space every continuously differentiable pair of a spinor and a
one-form with compact support is a configuration, with its partial derivatives as derivative
components. -/
theorem exists_configuration_stdFrame {f : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ c : Configuration isLocalFrameOn_stdFrame, ∀ᵐ x ∂(volume : Measure (Fin 3 → ℝ)),
      c.1 x = (f x, fun i => fderiv ℝ f x (Pi.single i 1)) := by
  set J : (Fin 3 → ℝ) → (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :=
    fun x => (f x, fun i => fderiv ℝ f x (Pi.single i 1)) with hJ
  have hJc : Continuous J := hf.continuous.prodMk
    (continuous_pi fun i => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hJs : HasCompactSupport J := by
    refine HasCompactSupport.intro hc fun x hx => ?_
    have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h2 : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hx
    simp only [hJ, h1, h2]
    rfl
  have hL : MemLp J 2 (frameVolume stdFrame) := by
    rw [frameVolume_stdFrame]
    exact hJc.memLp_of_hasCompactSupport hJs
  have hae : ∀ᵐ x ∂frameVolume stdFrame, hL.toLp J x = J x := hL.coeFn_toLp
  refine ⟨⟨hL.toLp J, fun i => ?_⟩, ?_⟩
  · refine (isWeakFrameDeriv_stdFrame_of_contDiff hf i).congr ?_ ?_
    · filter_upwards [hae] with x hx
      rw [hx]
    · filter_upwards [hae] with x hx
      rw [hx]
  · rw [← ae_frameVolume_stdFrame]
    exact hae

/-- On flat space a configuration is determined by its value: the derivative components, which
are kept as data, are unique almost everywhere. -/
theorem configuration_eq_of_fst_ae_eq (c c' : Configuration isLocalFrameOn_stdFrame)
    (h : ∀ᵐ x ∂(volume : Measure (Fin 3 → ℝ)), (c.1 x).1 = (c'.1 x).1) : c = c' := by
  refine configuration_eq_of_ae_eq c c' ?_
  rw [ae_frameVolume_stdFrame]
  exact h

/-- Jets which are not configurations: on flat space a configuration whose spinor and one-form
vanish almost everywhere is zero, so a square integrable jet with value zero and a derivative
component which is not zero almost everywhere is not a configuration. -/
theorem configuration_ae_eq_zero_of_fst (c : Configuration isLocalFrameOn_stdFrame)
    (h : ∀ᵐ x ∂(volume : Measure (Fin 3 → ℝ)), (c.1 x).1 = 0) :
    ∀ᵐ x ∂(volume : Measure (Fin 3 → ℝ)), c.1 x = 0 := by
  have h0 : ∀ᵐ x ∂(volume : Measure (Fin 3 → ℝ)),
      ((0 : Configuration isLocalFrameOn_stdFrame).1 x) = 0 := by
    rw [← ae_frameVolume_stdFrame]
    exact Lp.coeFn_zero _ _ _
  have hc : c = 0 := by
    refine configuration_eq_of_fst_ae_eq c 0 ?_
    filter_upwards [h, h0] with x hx hx0
    rw [hx, hx0]
    rfl
  rw [hc]
  exact h0

end FlatConfiguration

section FlatMonopole

/-- A real example: reducible monopoles on flat space.  For a continuously differentiable
one-form `a` with compact support, the configuration `(0, A₀ + i a)` is a monopole for every
perturbation with `∗η = -curl a`, that is with `F_A + i η = 0`. -/
theorem exists_isMonopole_reducible_stdFrame {a : (Fin 3 → ℝ) → Fin 3 → ℝ} (ha : ContDiff ℝ 1 a)
    (hc : HasCompactSupport a)
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
      -(fderiv ℝ a x (Pi.single (k + 1) 1) (k + 2) - fderiv ℝ a x (Pi.single (k + 2) 1) (k + 1))) :
    ∃ c : Configuration isLocalFrameOn_stdFrame,
      (∀ᵐ x ∂(volume : Measure (Fin 3 → ℝ)), (c.1 x).1 = (0, a x)) ∧
        IsMonopole isLocalFrameOn_stdFrame (stdFrame 2) η c := by
  have hf : ContDiff ℝ 1 fun x => ((0 : ℍ[ℝ]), a x) := contDiff_const.prodMk ha
  have hfc : HasCompactSupport fun x => ((0 : ℍ[ℝ]), a x) := by
    refine HasCompactSupport.intro hc fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx]
    rfl
  obtain ⟨c, hcJ⟩ := exists_configuration_stdFrame hf hfc
  have hd : ∀ (x v : Fin 3 → ℝ),
      fderiv ℝ (fun x => ((0 : ℍ[ℝ]), a x)) x v = (0, fderiv ℝ a x v) := by
    intro x v
    rw [((hasFDerivAt_const (0 : ℍ[ℝ]) x).prodMk
      (ha.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    rfl
  refine ⟨c, ?_, ?_⟩
  · filter_upwards [hcJ] with x hx
    rw [hx]
  · unfold IsMonopole
    rw [ae_frameVolume_stdFrame]
    filter_upwards [hcJ] with x hx
    rw [hx]
    simp only [hd]
    rw [seibergWittenAt_stdFrame_reducible]
    simp only [hη, add_neg_cancel, neg_zero]
    rfl

/-- Something that is not a monopole: on flat space the zero configuration does not solve the
equations perturbed by a two-form with `η (e 0, e 1) = 1` everywhere. -/
theorem not_isMonopole_zero_stdFrame
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x, η x ![stdFrame 0 x, stdFrame 1 x] = 1) :
    ¬ IsMonopole isLocalFrameOn_stdFrame (stdFrame 2) η 0 := by
  rw [isMonopole_zero_iff isLocalFrameOn_stdFrame 2 η, ae_frameVolume_stdFrame]
  intro h
  have h2 : ∀ᵐ _ : Fin 3 → ℝ ∂(volume : Measure (Fin 3 → ℝ)), False := by
    filter_upwards [h] with x hx
    have h3 := hx 2
    rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hη] at h3
    exact one_ne_zero h3
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h2
  exact NeZero.ne (volume : Measure (Fin 3 → ℝ)) h2

/-- The equations have solutions other than the zero configuration: on flat space there are a
perturbation and a monopole for it which is not zero. -/
theorem exists_isMonopole_ne_zero_stdFrame :
    ∃ (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ)
      (c : Configuration isLocalFrameOn_stdFrame),
      IsMonopole isLocalFrameOn_stdFrame (stdFrame 2) η c ∧ c ≠ 0 := by
  let φ : ContDiffBump (0 : Fin 3 → ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let a : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x => φ x • Pi.single 0 1
  have ha : ContDiff ℝ 1 a := φ.contDiff.smul contDiff_const
  have hac : HasCompactSupport a := φ.hasCompactSupport.smul_right
  obtain ⟨η, hη⟩ := exists_twoForm isLocalFrameOn_stdFrame fun x k =>
    -(fderiv ℝ a x (Pi.single (k + 1) 1) (k + 2) - fderiv ℝ a x (Pi.single (k + 2) 1) (k + 1))
  obtain ⟨c, hc1, hc2⟩ := exists_isMonopole_reducible_stdFrame ha hac hη
  refine ⟨η, c, hc2, fun h0 => ?_⟩
  have h1 : ∀ᵐ x ∂(volume : Measure (Fin 3 → ℝ)),
      ((0 : Configuration isLocalFrameOn_stdFrame).1 x) = 0 := by
    rw [← ae_frameVolume_stdFrame]
    exact Lp.coeFn_zero _ _ _
  have h2 : a =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hc1, h1] with x hx hx0
    rw [h0, hx0] at hx
    exact (congrArg Prod.snd hx).symm
  have h3 := congrFun ((ha.continuous.ae_eq_iff_eq volume continuous_const).mp h2) 0
  have h4 : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have h5 := congrFun h3 0
  simp [a, h4] at h5

end FlatMonopole

section Closed

/-- The perturbation of a configuration on flat space which is a monopole for a spin-c structure
and for the conjugate one, that of the opposite vector field, is weakly closed: the integral of
`dw ∧ η` vanishes for every test function `w`.  Such a configuration has `F_A + i η = 0`, and the
curvature is computed from the weak derivatives of the one-form, whose second derivatives
commute. -/
theorem integral_fderiv_mul_perturbation_eq_zero
    (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ)
    (c : Configuration isLocalFrameOn_stdFrame)
    (h : IsMonopole isLocalFrameOn_stdFrame (stdFrame 2) η c)
    (h' : IsMonopole isLocalFrameOn_stdFrame (fun x => -stdFrame 2 x) η c)
    (w : (Fin 3 → ℝ) → ℝ) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ∫ x, ∑ k, fderiv ℝ w x (Pi.single k 1) * η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
      0 := by
  -- the curvature components and the components of the one-form
  set A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ := fun i j x => ((c.1 x).2 i).2 j with hA
  set a : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j x => (c.1 x).1.2 j with ha
  -- step 1: `F_A + i η = 0` almost everywhere
  have hdn : direction isLocalFrameOn_stdFrame (fun y => -stdFrame 2 y) =
      fun _ => -Pi.single 2 1 := funext fun y => direction_neg_stdFrame_two y
  have key : ∀ᵐ x ∂(volume : Measure (Fin 3 → ℝ)), ∀ k,
      η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
        -(A (k + 1) (k + 2) x - A (k + 2) (k + 1) x) := by
    rw [← ae_frameVolume_stdFrame]
    filter_upwards [(isMonopole_iff _ _ η c).mp h, (isMonopole_iff _ _ η c).mp h'] with x hx hx' k
    have h1 := hx.2 k
    have h2 := hx'.2 k
    have hc : curvature isLocalFrameOn_stdFrame (fun y => -stdFrame 2 y) x (c.1 x).1.2
        (fun i => ((c.1 x).2 i).2) (k + 1) (k + 2) =
        ((c.1 x).2 (k + 1)).2 (k + 2) - ((c.1 x).2 (k + 2)).2 (k + 1) := by
      simp [curvature, hdn, frameDeriv_const, structureFunction_stdFrame]
    simp only [curvature_stdFrame, direction_stdFrame_two] at h1
    simp only [hc, hdn, quadratic_im_neg] at h2
    simp only [hA]
    linarith
  -- step 2: integration by parts against the derivatives of the test function
  have hint : ∀ k i j : Fin 3,
      Integrable (fun x => fderiv ℝ w x (Pi.single k 1) * A i j x) ∧
        ∫ x, fderiv ℝ w x (Pi.single k 1) * A i j x =
          -∫ x, fderiv ℝ (fun y => fderiv ℝ w y (Pi.single k 1)) x (Pi.single i 1) * a j x := by
    intro k i j
    have hL := (c.2 i).clm_comp ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)))
    obtain ⟨h1, -, h3⟩ := isWeakFrameDeriv_stdFrame_iff.mp hL
      (fun x => fderiv ℝ w x (Pi.single k 1))
      ((hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      (hwc.fderiv_apply (𝕜 := ℝ) (Pi.single k 1))
    exact ⟨h1, h3⟩
  have hcongr : ∫ x, ∑ k, fderiv ℝ w x (Pi.single k 1) *
        η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
      ∫ x, ∑ k, -(fderiv ℝ w x (Pi.single k 1) * A (k + 1) (k + 2) x
        - fderiv ℝ w x (Pi.single k 1) * A (k + 2) (k + 1) x) := by
    refine integral_congr_ae ?_
    filter_upwards [key] with x hx
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx k]
    ring
  have hI : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => -(fderiv ℝ w x (Pi.single k 1) * A (k + 1) (k + 2) x
        - fderiv ℝ w x (Pi.single k 1) * A (k + 2) (k + 1) x)) :=
    fun k _ => ((hint k _ _).1.sub (hint k _ _).1).neg
  rw [hcongr, integral_finsetSum _ hI]
  simp only [integral_neg, integral_sub (hint _ _ _).1 (hint _ _ _).1, (hint _ _ _).2,
    Fin.sum_univ_three]
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [e01, e02, e11, e12, e21, e22]
  simp only [fderiv_fderiv_single_comm hw 1 0, fderiv_fderiv_single_comm hw 2 0,
    fderiv_fderiv_single_comm hw 2 1]
  ring

end Closed

section Tilt

/-- The derivatives of the direction of the field `x 0 ∂/∂(x 0) + x 1 ∂/∂(x 1) + ∂/∂(x 2)`
along the coordinate fields, at every point: with `r = 1 / √((x 0)² + (x 1)² + 1)` the
derivative along `e i` of `r • (x 0, x 1, 1)` is `r • e i - r³ (x i) • (x 0, x 1, 1)` for
`i = 0, 1` and zero for `i = 2`. -/
theorem frameDeriv_direction_tiltField_eq (i : Fin 3) (x : Fin 3 → ℝ) :
    frameDeriv stdFrame i (direction isLocalFrameOn_stdFrame tiltField) x =
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + 1))⁻¹ •
          ![if i = 0 then 1 else 0, if i = 1 then 1 else 0, 0]
        - ((Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + 1))⁻¹ ^ 3 *
            (if i = 0 then x 0 else if i = 1 then x 1 else 0)) • ![x 0, x 1, 1] := by
  have hqpos : 0 < x 0 ^ 2 + x 1 ^ 2 + 1 := by positivity
  have hρ : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0)
      (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 0 x
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 1)
      (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 1 x
  have hq := ((h0.pow 2).add (h1.pow 2)).add_const 1
  have hs : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹)
      (-(1 / (2 * √(x 0 ^ 2 + x 1 ^ 2 + 1))) / √(x 0 ^ 2 + x 1 ^ 2 + 1) ^ 2)
      (x 0 ^ 2 + x 1 ^ 2 + 1) :=
    HasDerivAt.inv (Real.hasDerivAt_sqrt hqpos.ne') hρ
  have hφ := hs.comp_hasFDerivAt x hq
  have hv := ((h0.smul_const (Pi.single 0 1 : Fin 3 → ℝ)).add
    (h1.smul_const (Pi.single 1 1 : Fin 3 → ℝ))).add_const (Pi.single 2 1 : Fin 3 → ℝ)
  have hF := hφ.smul hv
  have hfun : direction isLocalFrameOn_stdFrame tiltField = fun y : Fin 3 → ℝ =>
      (Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + 1))⁻¹ •
        (y 0 • (Pi.single 0 1 : Fin 3 → ℝ) + y 1 • (Pi.single 1 1 : Fin 3 → ℝ)
          + (Pi.single 2 1 : Fin 3 → ℝ)) := by
    funext y
    rw [direction_tiltField]
    congr 1
    funext j
    fin_cases j <;> simp
  have hF' : HasFDerivAt (fun y : Fin 3 → ℝ => (Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + 1))⁻¹ •
      (y 0 • (Pi.single 0 1 : Fin 3 → ℝ) + y 1 • (Pi.single 1 1 : Fin 3 → ℝ)
        + (Pi.single 2 1 : Fin 3 → ℝ))) _ x := hF
  rw [frameDeriv_stdFrame_apply, hfun, hF'.fderiv]
  funext j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- The curvature of the base gauge field of the spin-c structure of the field
`x 0 ∂/∂(x 0) + x 1 ∂/∂(x 1) + ∂/∂(x 2)` on flat space: on `e 0, e 1` it is
`-((x 0)² + (x 1)² + 1) ^ (-3/2)`, minus the density of the solid angle under which the plane
`x 2 = 1` is seen from the origin, and it vanishes on the other two pairs. -/
theorem curvature_tiltField_eq (x : Fin 3 → ℝ) (k : Fin 3) :
    curvature isLocalFrameOn_stdFrame tiltField x 0 0 (k + 1) (k + 2) =
      -![0, 0, (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-3 / 2 : ℝ)] k := by
  have hqpos : 0 < x 0 ^ 2 + x 1 ^ 2 + 1 := by positivity
  have hpow : ∀ q : ℝ, 0 < q → q ^ (-3 / 2 : ℝ) = (Real.sqrt q)⁻¹ ^ 3 := by
    intro q hq
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq.le, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num
  rw [hpow _ hqpos]
  generalize hr : (Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + 1))⁻¹ = r
  fin_cases k
  · simp [curvature, structureFunction_stdFrame, frameDeriv_direction_tiltField_eq,
      direction_tiltField, crossProduct, hr]
  · simp [curvature, structureFunction_stdFrame, frameDeriv_direction_tiltField_eq,
      direction_tiltField, crossProduct, hr]
  · simp [curvature, structureFunction_stdFrame, frameDeriv_direction_tiltField_eq,
      direction_tiltField, crossProduct, hr]
    ring

/-- **The curvature of the base gauge field.**  On flat space, for the spin-c structure of the
nowhere zero field `u = x 0 ∂/∂(x 0) + x 1 ∂/∂(x 1) + ∂/∂(x 2)`, whose direction is not
constant, the zero configuration `(0, A₀)` is a monopole exactly for the perturbations with
`η (e 0, e 1) = ((x 0)² + (x 1)² + 1) ^ (-3/2)` and `η (e 1, e 2) = η (e 2, e 0) = 0` almost
everywhere: `F_{A₀} = -i n^* ω` with `n = u / |u|` and `ω` the area form of the unit sphere,
and `n` is the central projection of the plane `x 2 = 1` onto the upper hemisphere. -/
theorem isMonopole_zero_tiltField_iff
    (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ)
    {u : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x}
    (hu : ∀ y, u y = (![y 0, y 1, 1] : Fin 3 → ℝ)) :
    IsMonopole isLocalFrameOn_stdFrame u η 0 ↔
      ∀ᵐ x : Fin 3 → ℝ, ∀ k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
        ![0, 0, (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-3 / 2 : ℝ)] k := by
  obtain rfl : u = tiltField := funext hu
  rw [← ae_frameVolume_stdFrame]
  have h0 : ∀ᵐ x ∂frameVolume stdFrame,
      ((0 : Configuration isLocalFrameOn_stdFrame).1 x) = 0 := Lp.coeFn_zero _ _ _
  refine Filter.eventually_congr ?_
  filter_upwards [h0] with x hx
  rw [hx]
  have h1 := seibergWittenAt_reducible isLocalFrameOn_stdFrame tiltField η x 0 0
  have h2 : (((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ)),
      fun i : Fin 3 => ((0 : ℍ[ℝ]), (0 : Fin 3 → Fin 3 → ℝ) i)) = 0 := rfl
  rw [h2] at h1
  rw [h1]
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, true_and, funext_iff, Pi.zero_apply,
    neg_eq_zero]
  refine forall_congr' fun k => ?_
  have h3 : curvature isLocalFrameOn_stdFrame tiltField x 0 (fun i => (0 : Fin 3 → Fin 3 → ℝ) i)
      (k + 1) (k + 2) = -![0, 0, (x 0 ^ 2 + x 1 ^ 2 + 1) ^ (-3 / 2 : ℝ)] k :=
    curvature_tiltField_eq x k
  rw [h3]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    ring

end Tilt

section Cube

/-- Constant configurations on the flat cube, a frame of finite volume whose fields commute: the
pair of the constant spinor `ψ₀` and of the gauge field `A₀ + i a₀`, with `a₀` constant in the
frame, is a monopole exactly when `c(a₀) ψ₀ = 0` and `∗η = (1/4) ψ₀ k star ψ₀` almost
everywhere. -/
theorem isMonopole_cubeConfiguration_iff
    (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ) (ψ₀ : ℍ[ℝ])
    (a₀ : Fin 3 → ℝ) :
    IsMonopole isLocalFrameOn_cubeFrame (cubeFrame 2) η (cubeConfiguration ψ₀ a₀) ↔
      clifford a₀ ψ₀ = 0 ∧
        ∀ᵐ x ∂frameVolume cubeFrame, ∀ k,
          η x ![cubeFrame (k + 1) x, cubeFrame (k + 2) x] =
            (1 / 4) * ![(ψ₀ * imQ (Pi.single 2 1) * star ψ₀).imI,
              (ψ₀ * imQ (Pi.single 2 1) * star ψ₀).imJ,
              (ψ₀ * imQ (Pi.single 2 1) * star ψ₀).imK] k := by
  have : (ae (frameVolume cubeFrame)).NeBot := ae_neBot.mpr frameVolume_cubeFrame_ne_zero
  rw [← Filter.eventually_const (f := ae (frameVolume cubeFrame))
    (p := clifford a₀ ψ₀ = 0), ← Filter.eventually_and]
  refine Filter.eventually_congr ?_
  filter_upwards [cubeConfiguration_ae ψ₀ a₀] with x hx
  rw [hx]
  have h0 : (((ψ₀, a₀), 0) : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) =
      ((ψ₀, a₀), fun i => ((0 : Fin 3 → ℍ[ℝ]) i, (0 : Fin 3 → Fin 3 → ℝ) i)) := rfl
  rw [h0, seibergWittenAt_of_structureFunction_eq_zero isLocalFrameOn_cubeFrame η x
    (fun i j k => structureFunction_cubeFrame i j k x)]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, sub_self, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, funext_iff, sub_eq_zero, smul_eq_zero]
  refine and_congr ?_ (forall_congr' fun k => eq_comm)
  rw [spinorSMul_single_I_eq_zero_iff]
  norm_num

/-- A real example with a spinor which vanishes nowhere: on the flat cube the constant spinor
`1` with the base gauge field solves the equations for every perturbation with
`η (e 0, e 1) = 1/4` and `η (e 1, e 2) = η (e 2, e 0) = 0`, that is with `∗η = (1/2) q(1)`. -/
theorem isMonopole_cubeConfiguration_one
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x k, η x ![cubeFrame (k + 1) x, cubeFrame (k + 2) x] = ![0, 0, 1 / 4] k) :
    IsMonopole isLocalFrameOn_cubeFrame (cubeFrame 2) η (cubeConfiguration 1 0) := by
  rw [isMonopole_cubeConfiguration_iff]
  refine ⟨?_, ae_of_all _ fun x k => ?_⟩
  · ext <;> simp [clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
  rw [hη]
  fin_cases k <;> simp [imI_imQ, imJ_imQ, imK_imQ]

/-- Such a perturbation exists, so the equations have a solution with a spinor which vanishes
nowhere. -/
theorem exists_isMonopole_cubeConfiguration_one :
    ∃ η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
      IsMonopole isLocalFrameOn_cubeFrame (cubeFrame 2) η (cubeConfiguration 1 0) := by
  obtain ⟨η, hη⟩ := exists_twoForm isLocalFrameOn_cubeFrame fun _ => ![0, 0, 1 / 4]
  exact ⟨η, isMonopole_cubeConfiguration_one hη⟩

/-- Something that is not a monopole: a constant configuration on the flat cube solves the
unperturbed equations only if its spinor is zero, because `|q(ψ)| = (1/2) |ψ|²`. -/
theorem isMonopole_zero_cubeConfiguration_iff (ψ₀ : ℍ[ℝ]) (a₀ : Fin 3 → ℝ) :
    IsMonopole isLocalFrameOn_cubeFrame (cubeFrame 2) 0 (cubeConfiguration ψ₀ a₀) ↔ ψ₀ = 0 := by
  have : (ae (frameVolume cubeFrame)).NeBot := ae_neBot.mpr frameVolume_cubeFrame_ne_zero
  rw [isMonopole_cubeConfiguration_iff]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨x, hx⟩ := h.exists
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp [imI_imQ, imJ_imQ, imK_imQ, re_imQ] at h0 h1 h2
    have hsq : (ψ₀.re ^ 2 + ψ₀.imI ^ 2 + ψ₀.imJ ^ 2 + ψ₀.imK ^ 2) ^ 2 = 0 := by
      nlinarith [h0, h1, h2]
    have hn : normSq ψ₀ = 0 := by
      rw [normSq_def']
      exact pow_eq_zero_iff (two_ne_zero) |>.mp hsq
    exact normSq_eq_zero.mp hn
  · rintro rfl
    refine ⟨by simp [clifford], ae_of_all _ fun x k => ?_⟩
    fin_cases k <;> simp

/-- The set of monopoles is invariant under gauge transformations, on the flat cube: the phase
`γ = exp (i k θ)` carries the configuration `(ψ, A₀ + i a)` to
`(γ⁻¹ ψ, A₀ + i a + 2 γ⁻¹ dγ) = (exp (-i k θ) ψ, A₀ + i (a + 2 k dθ))`, formula (I, 5) of the
source, and one of the two is a monopole exactly when the other is.  The weak derivatives of the
second configuration are given by the Leibniz rule. -/
theorem isMonopole_cubePhase_iff
    (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ) (k : ℝ)
    (c c' : Configuration isLocalFrameOn_cubeFrame)
    (h : ∀ᵐ x ∂frameVolume cubeFrame,
      (c'.1 x).1.1 = spinorSMul (Pi.single 2 1) (cubePhase (-k) x) (c.1 x).1.1 ∧
        ∀ i, (c'.1 x).1.2 i = (c.1 x).1.2 i + if i = 0 then 2 * k else 0) :
    IsMonopole isLocalFrameOn_cubeFrame (cubeFrame 2) η c ↔
      IsMonopole isLocalFrameOn_cubeFrame (cubeFrame 2) η c' := by
  have hu : ∀ y, cubeFrame 2 y ≠ 0 := by
    intro y hy
    have h2 : ((1 + y 2 ^ 2) • (Pi.single 2 1 : Fin 3 → ℝ)) 2 = 0 := congrFun hy 2
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h2
    nlinarith [sq_nonneg (y 2)]
  have hs : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞
      (fun x => (⟨x, cubeFrame 2 x⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) :=
    contMDiffOn_univ.1 (isLocalFrameOn_cubeFrame.contMDiffOn 2)
  refine (isMonopole_iff_of_gaugeCarries_of_contMDiff hu
    (contMDiff_direction isLocalFrameOn_cubeFrame _ hs hu) η (contDiff_cubePhase k).contMDiff
    (norm_cubePhase k) ⟨⟨by simpa using memFrameL2Sobolev_cubePhase 2 k 1,
      ae_of_all _ (norm_cubePhase k)⟩, ⟨hs, hu⟩, _,
      isWeakFrameDeriv_cubeFrame ((contDiff_cubePhase k).of_le (by simp)), ?_⟩).symm
  filter_upwards [h] with x hx
  refine ⟨by rw [hx.1, cubePhase_inv, direction_frame], fun i => ?_⟩
  rw [hx.2 i, im_inv_mul_frameDeriv_cubePhase, mul_ite, mul_zero]

/-- A monopole which is not constant: on the flat cube, for a perturbation with
`∗η = (1/2) q(1)`, the gauge transform `(exp (-i k θ), A₀ + 2 i k dθ)` of the constant monopole
`(1, A₀)` by the phase `exp (i k θ)` is a configuration of class `L²_1` and a monopole. -/
theorem exists_isMonopole_cubePhase (k : ℝ)
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x j, η x ![cubeFrame (j + 1) x, cubeFrame (j + 2) x] = ![0, 0, 1 / 4] j) :
    ∃ c : Configuration isLocalFrameOn_cubeFrame,
      (∀ᵐ x ∂frameVolume cubeFrame, (c.1 x).1 =
        (spinorSMul (Pi.single 2 1) (cubePhase (-k) x) 1, fun i => if i = 0 then 2 * k else 0)) ∧
      IsMonopole isLocalFrameOn_cubeFrame (cubeFrame 2) η c := by
  set L : ℂ →L[ℝ] ℍ[ℝ] := Complex.reCLM.smulRight (1 : ℍ[ℝ])
    - Complex.imCLM.smulRight (imQ (Pi.single 2 1)) with hL
  have hψ : MemFrameL2Sobolev isLocalFrameOn_cubeFrame 1
      fun x => spinorSMul (Pi.single 2 1) (cubePhase (-k) x) 1 := by
    have h := (memFrameL2Sobolev_cubePhase 1 (-k) 1).clm_comp L
    have e : (fun x => L (1 * cubePhase (-k) x)) =
        fun x => spinorSMul (Pi.single 2 1) (cubePhase (-k) x) 1 := by
      funext x
      simp only [hL, spinorSMul, one_mul, sub_apply,
        ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply]
      congr 1
      ext <;> simp
    rwa [e] at h
  obtain ⟨c, hc⟩ := exists_configuration_of_memFrameL2Sobolev hψ
    (memFrameL2Sobolev_cubeFrame_const 1 (fun i : Fin 3 => if i = 0 then 2 * k else 0))
  refine ⟨c, hc, (isMonopole_cubePhase_iff η k (cubeConfiguration 1 0) c ?_).mp
    (isMonopole_cubeConfiguration_one hη)⟩
  filter_upwards [hc, cubeConfiguration_ae 1 0] with x hx h0
  rw [hx, h0]
  simp

/-- A reducible monopole with curvature: on the flat cube the pair of the zero spinor and the
gauge field `A₀ + i θ₀ dθ₁`, `θ₀ = arctan (x 0)` the first flat coordinate, is a configuration
of Sobolev class `L²_1` with curvature `F_A = i dθ₀ ∧ dθ₁`, and it is a monopole exactly for the
perturbations with `∗η = -∗(F_A / i)`, that is with `η (e 0, e 1) = -1` and
`η (e 1, e 2) = η (e 2, e 0) = 0` almost everywhere. -/
theorem exists_isMonopole_cube_curl :
    ∃ c : Configuration isLocalFrameOn_cubeFrame,
      (∀ᵐ x ∂frameVolume cubeFrame, (c.1 x).1 = (0, ![0, Real.arctan (x 0), 0])) ∧
      ∀ η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
        IsMonopole isLocalFrameOn_cubeFrame (cubeFrame 2) η c ↔
          ∀ᵐ x ∂frameVolume cubeFrame, ∀ k,
            η x ![cubeFrame (k + 1) x, cubeFrame (k + 2) x] = ![0, 0, -1] k := by
  have hC : ∀ x : Fin 3 → ℝ,
      ‖(((0 : ℍ[ℝ]), (![0, Real.arctan (x 0), 0] : Fin 3 → ℝ)) : ℍ[ℝ] × (Fin 3 → ℝ))‖ ≤ 2 := by
    intro x
    have h1 := Real.arctan_lt_pi_div_two (x 0)
    have h2 := Real.neg_pi_div_two_lt_arctan (x 0)
    have h3 := Real.pi_le_four
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    fin_cases j
    · simp
    · simp only [Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> simp <;> linarith
    · simp
  have hC' : ∀ (i : Fin 3) (x : Fin 3 → ℝ),
      ‖frameDeriv cubeFrame i (fun y : Fin 3 → ℝ =>
        ((0 : ℍ[ℝ]), (![0, Real.arctan (y 0), 0] : Fin 3 → ℝ))) x‖ ≤ 2 := by
    intro i x
    rw [frameDeriv_cubeFrame_arctan, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    fin_cases j
    · simp
    · by_cases hi : i = 0 <;> simp [hi]
    · simp
  have hc := cubeJet_ae _ contDiff_cubeFrame_arctan 2 hC hC'
  refine ⟨cubeJet _ contDiff_cubeFrame_arctan 2 hC hC', ?_, fun η => ?_⟩
  · filter_upwards [hc] with x hx
    rw [hx]
  unfold IsMonopole
  refine Filter.eventually_congr ?_
  filter_upwards [hc] with x hx
  rw [hx]
  simp only [frameDeriv_cubeFrame_arctan]
  have h0 : ((((0 : ℍ[ℝ]), (![0, Real.arctan (x 0), 0] : Fin 3 → ℝ)),
      fun i : Fin 3 => ((0 : ℍ[ℝ]), (![0, if i = 0 then 1 else 0, 0] : Fin 3 → ℝ))) :
        (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) =
      (((0 : ℍ[ℝ]), (![0, Real.arctan (x 0), 0] : Fin 3 → ℝ)),
        fun i : Fin 3 => ((fun _ : Fin 3 => (0 : ℍ[ℝ])) i,
          (fun i : Fin 3 => (![0, if i = 0 then 1 else 0, 0] : Fin 3 → ℝ)) i)) := rfl
  rw [h0, seibergWittenAt_of_structureFunction_eq_zero isLocalFrameOn_cubeFrame η x
    (fun i j k => structureFunction_cubeFrame i j k x)]
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.zero_apply]
  have hfst : ∑ i, imQ (Pi.single i 1) * (0 : ℍ[ℝ]) +
      (1 / 2 : ℝ) • spinorSMul (Pi.single 2 1) Complex.I
        (clifford ![0, Real.arctan (x 0), 0] 0) = 0 := by
    simp [clifford, spinorSMul]
  rw [and_iff_right hfst]
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  constructor
  · intro h k
    have hk := h k
    fin_cases k
    · simp [e01, e02] at hk ⊢
      linarith
    · simp [e11, e12] at hk ⊢
      linarith
    · simp [e21, e22] at hk ⊢
      linarith
  · intro h k
    have hk := h k
    fin_cases k
    · simp [e01, e02] at hk ⊢
      linarith
    · simp [e11, e12] at hk ⊢
      linarith
    · simp [e21, e22] at hk ⊢
      linarith

end Cube

section ExpCube

variable {e : Fin 3 → (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x}

/-- On the exponential frame on the cube, the frame of the fields `(1 + (x 0)²) ∂/∂(x 0)`,
`exp (arctan (x 0)) (1 + (x 1)²) ∂/∂(x 1)`, `(1 + (x 2)²) ∂/∂(x 2)`, a frame of finite volume
with `[e 0, e 1] = e 1`, every constant pair of a spinor and a one-form with constant components
is a configuration, with vanishing derivative components. -/
theorem exists_configuration_expCubeFrame_const
    (hfr : ∀ i x, e i x = (![1 + x 0 ^ 2, Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2),
      1 + x 2 ^ 2] i • Pi.single i 1 : Fin 3 → ℝ))
    (he : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ e univ) (ψ₀ : ℍ[ℝ]) (a₀ : Fin 3 → ℝ) :
    ∃ c : Configuration he, ∀ᵐ x ∂frameVolume e, c.1 x = ((ψ₀, a₀), 0) := by
  obtain rfl := eq_expCubeFrame hfr
  have hL := memLp_const (μ := frameVolume expCubeFrame) (p := 2)
    (((ψ₀, a₀), 0) : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)))
  refine ⟨⟨hL.toLp _, fun i => ?_⟩, hL.coeFn_toLp⟩
  refine (isWeakFrameDeriv_expCubeFrame_const ((ψ₀, a₀) : ℍ[ℝ] × (Fin 3 → ℝ)) i).congr ?_ ?_
  · filter_upwards [hL.coeFn_toLp] with x hx
    rw [hx]
  · filter_upwards [hL.coeFn_toLp] with x hx
    rw [hx]
    rfl

/-- **Constant monopoles for a frame whose fields do not commute.**  On the exponential frame on
the cube, orthonormal for the metric of the hyperbolic plane times a line, with the spin-c
structure of the third field, a configuration with constant spinor `ψ₀` and constant components
`a₀` of the one-form is a monopole exactly when `i c(a₀) ψ₀ = c(e 0) ψ₀`, the Dirac equation
with the term `-(1/2) c(e 0) ψ₀` of the Levi-Civita connection, and
`∗η = (1/4) ψ₀ k star ψ₀ + a₀ 1 • e 2` almost everywhere, where `a₀ 1` is minus the curvature
of the gauge field on `e 0, e 1`, which comes from the bracket `[e 0, e 1] = e 1`. -/
theorem isMonopole_expCubeFrame_const_iff
    (hfr : ∀ i x, e i x = (![1 + x 0 ^ 2, Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2),
      1 + x 2 ^ 2] i • Pi.single i 1 : Fin 3 → ℝ))
    {he : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ e univ}
    (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ) {ψ₀ : ℍ[ℝ]}
    {a₀ : Fin 3 → ℝ} {c : Configuration he}
    (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1 = (ψ₀, a₀)) :
    IsMonopole he (e 2) η c ↔
      spinorSMul (Pi.single 2 1) Complex.I (clifford a₀ ψ₀) = imQ (Pi.single 0 1) * ψ₀ ∧
        ∀ᵐ x ∂frameVolume e, ∀ k,
          η x ![e (k + 1) x, e (k + 2) x] =
            (1 / 4) * ![(ψ₀ * imQ (Pi.single 2 1) * star ψ₀).imI,
              (ψ₀ * imQ (Pi.single 2 1) * star ψ₀).imJ,
              (ψ₀ * imQ (Pi.single 2 1) * star ψ₀).imK] k + ![0, 0, a₀ 1] k := by
  have hfr' := hfr
  obtain rfl := eq_expCubeFrame hfr
  have hne : (ae (frameVolume expCubeFrame)).NeBot :=
    ae_neBot.mpr frameVolume_expCubeFrame_ne_zero
  obtain ⟨c₀, hc₀⟩ := exists_configuration_expCubeFrame_const hfr' he ψ₀ a₀
  have hcc : c = c₀ := by
    refine configuration_eq_of_ae_eq c c₀ ?_
    filter_upwards [hc, hc₀] with x hx hx₀
    rw [hx, hx₀]
  rw [← Filter.eventually_const (f := ae (frameVolume expCubeFrame))
    (p := spinorSMul (Pi.single 2 1) Complex.I (clifford a₀ ψ₀) = imQ (Pi.single 0 1) * ψ₀),
    ← Filter.eventually_and, IsMonopole, hcc]
  refine Filter.eventually_congr ?_
  filter_upwards [hc₀] with x hx
  rw [hx]
  have h0 : (((ψ₀, a₀), 0) : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) =
      ((ψ₀, a₀), fun i => ((0 : Fin 3 → ℍ[ℝ]) i, (0 : Fin 3 → Fin 3 → ℝ) i)) := rfl
  rw [h0, seibergWittenAt_of_structureFunction_exp he η x
    (fun i j k => structureFunction_expCubeFrame i j k x)]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, sub_self, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, funext_iff]
  refine and_congr ?_ (forall_congr' fun k => ?_)
  · constructor
    · intro h
      have h2 : (2 : ℝ) • (-((1 / 2 : ℝ) • (imQ (Pi.single 0 1) * ψ₀)) +
          (1 / 2 : ℝ) • spinorSMul (Pi.single 2 1) Complex.I (clifford a₀ ψ₀)) = 0 := by
        rw [h, smul_zero]
      rw [smul_add, smul_neg, smul_smul, smul_smul] at h2
      norm_num at h2
      exact (neg_add_eq_zero.mp h2).symm
    · intro h
      rw [h]
      simp
  · constructor
    · intro h
      linarith
    · intro h
      rw [h]
      ring

/-- **A monopole for a metric which is not flat.**  On the exponential frame on the cube the
constant spinor `1` with the gauge field `A₀ - i θ¹`, `θ¹` dual to the second field, is a
monopole exactly for the perturbations with `η (e 0, e 1) = -3/4` and
`η (e 1, e 2) = η (e 2, e 0) = 0` almost everywhere.  The spinor is parallel, the term
`(1/2) Γ ψ` of the Levi-Civita connection cancelling `(1/2) i a ψ`, and `-3/4 = 1/4 + K` with
`1/4` from `(1/2) q(1)` and `K = -1` the curvature of the hyperbolic plane, which enters through
the curvature `-i K θ⁰ ∧ θ¹` of the gauge field. -/
theorem isMonopole_expCubeFrame_one_iff
    (hfr : ∀ i x, e i x = (![1 + x 0 ^ 2, Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2),
      1 + x 2 ^ 2] i • Pi.single i 1 : Fin 3 → ℝ))
    {he : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ e univ}
    (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ)
    {c : Configuration he}
    (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1 = (1, -Pi.single 1 1)) :
    IsMonopole he (e 2) η c ↔
      ∀ᵐ x ∂frameVolume e, ∀ k, η x ![e (k + 1) x, e (k + 2) x] = ![0, 0, -3 / 4] k := by
  rw [isMonopole_expCubeFrame_const_iff hfr η hc]
  have hD : spinorSMul (Pi.single 2 1) Complex.I
      (clifford (-Pi.single 1 1 : Fin 3 → ℝ) (1 : ℍ[ℝ])) = imQ (Pi.single 0 1) * 1 := by
    ext <;> simp [spinorSMul, clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
  rw [and_iff_right hD]
  refine Filter.eventually_congr (ae_of_all _ fun x => forall_congr' fun k => ?_)
  have hv : (1 / 4 : ℝ) * ![((1 : ℍ[ℝ]) * imQ (Pi.single 2 1) * star (1 : ℍ[ℝ])).imI,
      ((1 : ℍ[ℝ]) * imQ (Pi.single 2 1) * star (1 : ℍ[ℝ])).imJ,
      ((1 : ℍ[ℝ]) * imQ (Pi.single 2 1) * star (1 : ℍ[ℝ])).imK] k +
      ![0, 0, (-Pi.single 1 1 : Fin 3 → ℝ) 1] k = ![0, 0, -3 / 4] k := by
    fin_cases k
    · simp [imI_imQ]
    · simp [imJ_imQ]
    · simp [imK_imQ]
      norm_num
  rw [hv]

/-- A real example on a metric which is not flat, with a spinor which vanishes nowhere: such a
perturbation and such a configuration exist. -/
theorem exists_isMonopole_expCubeFrame_one
    (hfr : ∀ i x, e i x = (![1 + x 0 ^ 2, Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2),
      1 + x 2 ^ 2] i • Pi.single i 1 : Fin 3 → ℝ))
    (he : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ e univ) :
    ∃ (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ)
      (c : Configuration he),
      (∀ x k, η x ![e (k + 1) x, e (k + 2) x] = ![0, 0, -3 / 4] k) ∧
      IsMonopole he (e 2) η c ∧ ∀ᵐ x ∂frameVolume e, (c.1 x).1 = (1, -Pi.single 1 1) := by
  obtain ⟨η, hη⟩ := exists_twoForm he fun _ => ![0, 0, -3 / 4]
  obtain ⟨c, hc⟩ := exists_configuration_expCubeFrame_const hfr he 1 (-Pi.single 1 1)
  have hc' : ∀ᵐ x ∂frameVolume e, (c.1 x).1 = (1, -Pi.single 1 1) :=
    hc.mono fun x hx => by rw [hx]
  exact ⟨η, c, hη,
    (isMonopole_expCubeFrame_one_iff hfr η hc').mpr (ae_of_all _ fun x k => hη x k), hc'⟩

/-- The Levi-Civita connection is seen by the equations.  On the exponential frame on the cube a
constant spinor with the base gauge field `A₀` is a monopole for no perturbation unless it is
zero, because `D_{A₀} ψ₀ = -(1/2) c(e 0) ψ₀`; on the flat cube the constant spinor `1` with the
base gauge field is a monopole. -/
theorem not_isMonopole_expCubeFrame_const
    (hfr : ∀ i x, e i x = (![1 + x 0 ^ 2, Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2),
      1 + x 2 ^ 2] i • Pi.single i 1 : Fin 3 → ℝ))
    {he : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ e univ}
    (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ) {ψ₀ : ℍ[ℝ]}
    (hψ : ψ₀ ≠ 0) {c : Configuration he}
    (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1 = (ψ₀, 0)) :
    ¬IsMonopole he (e 2) η c := by
  rw [isMonopole_expCubeFrame_const_iff hfr η hc]
  rintro ⟨h, -⟩
  rw [clifford_zero_left] at h
  have h2 : imQ (Pi.single 0 1) * ψ₀ = 0 := by
    rw [← h]
    simp [spinorSMul]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have h4 := congrArg (fun q : ℍ[ℝ] => q.imI) h3
    simp [imI_imQ] at h4
  · exact hψ h3

/-- The example on the exponential frame on the cube with nothing assumed: there are a frame
with the fields `(1 + (x 0)²) ∂/∂(x 0)`, `exp (arctan (x 0)) (1 + (x 1)²) ∂/∂(x 1)`,
`(1 + (x 2)²) ∂/∂(x 2)`, a perturbation with `η (e 0, e 1) = -3/4` and the other two components
zero, and a monopole for the spin-c structure of the third field with constant spinor `1` and
gauge field `A₀ - i θ¹`. -/
theorem exists_frame_isMonopole_expCubeFrame_one :
    ∃ (e : Fin 3 → (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)
      (he : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ e univ)
      (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ)
      (c : Configuration he),
      (∀ i x, e i x = (![1 + x 0 ^ 2, Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2),
        1 + x 2 ^ 2] i • Pi.single i 1 : Fin 3 → ℝ)) ∧
      (∀ x k, η x ![e (k + 1) x, e (k + 2) x] = ![0, 0, -3 / 4] k) ∧
      IsMonopole he (e 2) η c ∧ ∀ᵐ x ∂frameVolume e, (c.1 x).1 = (1, -Pi.single 1 1) := by
  have hfr : ∀ i x, expCubeFrame i x = (![1 + x 0 ^ 2,
      Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2), 1 + x 2 ^ 2] i • Pi.single i 1 : Fin 3 → ℝ) :=
    fun i x => by fin_cases i <;> rfl
  obtain ⟨η, c, h⟩ := exists_isMonopole_expCubeFrame_one hfr isLocalFrameOn_expCubeFrame
  exact ⟨expCubeFrame, isLocalFrameOn_expCubeFrame, η, c, hfr, h⟩

end ExpCube

section ExpSpace

/-- **The equations on a frame which does not commute.**  On `Fin 3 → ℝ` with the frame
`e 0 = ∂/∂(x 0)`, `e 1 = exp (x 0) ∂/∂(x 1)`, `e 2 = ∂/∂(x 2)`, orthonormal for the product of
the hyperbolic plane with a line and with the one bracket `[e 0, e 1] = e 1`, and the spin-c
structure of `e 2`: a configuration `(ψ, A₀ + i a)` is a monopole for `i η` exactly when, almost
everywhere, the Dirac equation holds with the term `-(1/2) c(e 0) ψ` of the Levi-Civita
connection, and the three curvature equations hold, the one on `e 0, e 1` with the bracket term
`-a ([e 0, e 1]) = -a 1` of the exterior derivative. -/
theorem isMonopole_expFrame_iff
    (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ)
    (c : Configuration isLocalFrameOn_expFrame) :
    IsMonopole isLocalFrameOn_expFrame (expFrame 2) η c ↔ ∀ᵐ x ∂frameVolume expFrame,
      (∑ i, imQ (Pi.single i 1) * ((c.1 x).2 i).1
          - (1 / 2 : ℝ) • (imQ (Pi.single 0 1) * (c.1 x).1.1)
          + (1 / 2 : ℝ) • spinorSMul (Pi.single 2 1) Complex.I
              (clifford (c.1 x).1.2 (c.1 x).1.1) = 0) ∧
      (((c.1 x).2 1).2 2 - ((c.1 x).2 2).2 1 + η x ![expFrame 1 x, expFrame 2 x] =
        (1 / 2) * (quadratic (Pi.single 2 1) (c.1 x).1.1 (Pi.single 0 1)).im) ∧
      (((c.1 x).2 2).2 0 - ((c.1 x).2 0).2 2 + η x ![expFrame 2 x, expFrame 0 x] =
        (1 / 2) * (quadratic (Pi.single 2 1) (c.1 x).1.1 (Pi.single 1 1)).im) ∧
      (((c.1 x).2 0).2 1 - ((c.1 x).2 1).2 0 - (c.1 x).1.2 1
          + η x ![expFrame 0 x, expFrame 1 x] =
        (1 / 2) * (quadratic (Pi.single 2 1) (c.1 x).1.1 (Pi.single 2 1)).im) := by
  rw [isMonopole_iff]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
  have hD := dirac_add_oneForm isLocalFrameOn_expFrame (expFrame 2) x 0 (c.1 x).1.2
    (c.1 x).1.1 (fun i => ((c.1 x).2 i).1)
  rw [zero_add, dirac_expFrame, direction_expFrame_two] at hD
  rw [hD, direction_expFrame_two]
  refine and_congr Iff.rfl ?_
  have hcurv : ∀ i j, curvature isLocalFrameOn_expFrame (expFrame 2) x (c.1 x).1.2
      (fun i => ((c.1 x).2 i).2) i j =
      ((c.1 x).2 i).2 j - ((c.1 x).2 j).2 i
        - ∑ k, structureFunction isLocalFrameOn_expFrame i j k x * (c.1 x).1.2 k := by
    intro i j
    simp [curvature, direction_expFrame_two, frameDeriv_const]
  simp only [hcurv, Fin.forall_fin_succ, Fin.sum_univ_three, structureFunction_expFrame]
  simp

/-- A real example on the frame which does not commute: every continuously differentiable pair
of a spinor and a one-form with compact support is a configuration, with its derivatives along
the frame as derivative components. -/
theorem exists_configuration_expFrame {f : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ c : Configuration isLocalFrameOn_expFrame, ∀ᵐ x ∂frameVolume expFrame,
      c.1 x = (f x, fun i => frameDeriv expFrame i f x) := by
  set J : (Fin 3 → ℝ) → (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :=
    fun x => (f x, fun i => frameDeriv expFrame i f x) with hJ
  have hJc : Continuous J := by
    refine hf.continuous.prodMk (continuous_pi fun i => ?_)
    simp only [frameDeriv_expFrame_apply]
    have h1 : Continuous fun x : Fin 3 → ℝ => (if i = 1 then Real.exp (x 0) else 1 : ℝ) := by
      by_cases hi : i = 1
      · simp only [hi, if_true]
        exact Real.continuous_exp.comp (continuous_apply 0)
      · simp only [hi, if_false]
        exact continuous_const
    exact h1.smul ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hJs : HasCompactSupport J := by
    refine HasCompactSupport.intro hc fun x hx => ?_
    have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h2 : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hx
    simp only [hJ, h1, frameDeriv_expFrame_apply, h2]
    refine Prod.ext rfl (funext fun i => ?_)
    simp
  have := isLocallyFiniteMeasure_frameVolume isLocalFrameOn_expFrame
  have hL : MemLp J 2 (frameVolume expFrame) := hJc.memLp_of_hasCompactSupport hJs
  have hae : ∀ᵐ x ∂frameVolume expFrame, hL.toLp J x = J x := hL.coeFn_toLp
  refine ⟨⟨hL.toLp J, fun i => ?_⟩, hae⟩
  refine (isWeakFrameDeriv_expFrame hf i).congr ?_ ?_
  · filter_upwards [hae] with x hx
    rw [hx]
  · filter_upwards [hae] with x hx
    rw [hx]

/-- **Reducible monopoles on the frame which does not commute.**  For a continuously
differentiable one-form `a` with compact support, given by its components in the frame
`∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, the configuration `(0, A₀ + i a)` is a monopole
exactly for the perturbations with `F_A + i η = 0` almost everywhere, where
`F_A / i = d a` has the components `e 1 (a 2) - e 2 (a 1)`, `e 2 (a 0) - e 0 (a 2)` and
`e 0 (a 1) - e 1 (a 0) - a 1`: the last one contains `-a ([e 0, e 1])`. -/
theorem exists_isMonopole_reducible_expFrame_iff {a : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) :
    ∃ c : Configuration isLocalFrameOn_expFrame,
      (∀ᵐ x ∂frameVolume expFrame, (c.1 x).1 = (0, a x)) ∧
      ∀ η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
        IsMonopole isLocalFrameOn_expFrame (expFrame 2) η c ↔ ∀ᵐ x ∂frameVolume expFrame,
          η x ![expFrame 1 x, expFrame 2 x] =
            -(Real.exp (x 0) * fderiv ℝ a x (Pi.single 1 1) 2
              - fderiv ℝ a x (Pi.single 2 1) 1) ∧
          η x ![expFrame 2 x, expFrame 0 x] =
            -(fderiv ℝ a x (Pi.single 2 1) 0 - fderiv ℝ a x (Pi.single 0 1) 2) ∧
          η x ![expFrame 0 x, expFrame 1 x] =
            -(fderiv ℝ a x (Pi.single 0 1) 1
              - Real.exp (x 0) * fderiv ℝ a x (Pi.single 1 1) 0 - a x 1) := by
  have hf : ContDiff ℝ 1 fun x => ((0 : ℍ[ℝ]), a x) := contDiff_const.prodMk ha
  have hfc : HasCompactSupport fun x => ((0 : ℍ[ℝ]), a x) := by
    refine HasCompactSupport.intro hc fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx]
    rfl
  obtain ⟨c, hcJ⟩ := exists_configuration_expFrame hf hfc
  have hd : ∀ (x v : Fin 3 → ℝ),
      fderiv ℝ (fun x => ((0 : ℍ[ℝ]), a x)) x v = (0, fderiv ℝ a x v) := by
    intro x v
    rw [((hasFDerivAt_const (0 : ℍ[ℝ]) x).prodMk
      (ha.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    rfl
  refine ⟨c, ?_, fun η => ?_⟩
  · filter_upwards [hcJ] with x hx
    rw [hx]
  · unfold IsMonopole
    refine Filter.eventually_congr ?_
    filter_upwards [hcJ] with x hx
    have hJ : ((((0 : ℍ[ℝ]), a x), fun i => frameDeriv expFrame i (fun y => ((0 : ℍ[ℝ]), a y)) x) :
        (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) =
        ((0, a x), fun i =>
          (0, (if i = 1 then Real.exp (x 0) else 1) • fderiv ℝ a x (Pi.single i 1))) := by
      refine Prod.ext rfl (funext fun i => ?_)
      show frameDeriv expFrame i (fun y => ((0 : ℍ[ℝ]), a y)) x = _
      rw [frameDeriv_expFrame_apply, hd]
      exact Prod.ext (smul_zero _) rfl
    have hcurv : ∀ i j, curvature isLocalFrameOn_expFrame (expFrame 2) x (a x)
        (fun i => (if i = 1 then Real.exp (x 0) else 1) • fderiv ℝ a x (Pi.single i 1)) i j =
        (if i = 1 then Real.exp (x 0) else 1) * fderiv ℝ a x (Pi.single i 1) j
          - (if j = 1 then Real.exp (x 0) else 1) * fderiv ℝ a x (Pi.single j 1) i
          - ∑ k, structureFunction isLocalFrameOn_expFrame i j k x * a x k := by
      intro i j
      simp [curvature, direction_expFrame_two, frameDeriv_const]
    rw [hx, hJ, seibergWittenAt_reducible, Prod.mk_eq_zero]
    simp only [true_and, funext_iff, Pi.zero_apply, neg_eq_zero, Fin.forall_fin_succ, hcurv,
      Fin.sum_univ_three, structureFunction_expFrame]
    simp
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A real example: on the frame which does not commute, every continuously differentiable
one-form `a` with compact support gives a reducible monopole `(0, A₀ + i a)`, for a perturbation
with `F_A + i η = 0`. -/
theorem exists_isMonopole_reducible_expFrame {a : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) :
    ∃ (η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ)
      (c : Configuration isLocalFrameOn_expFrame),
      (∀ᵐ x ∂frameVolume expFrame, (c.1 x).1 = (0, a x)) ∧
        IsMonopole isLocalFrameOn_expFrame (expFrame 2) η c := by
  obtain ⟨c, hc1, hc2⟩ := exists_isMonopole_reducible_expFrame_iff ha hc
  obtain ⟨η, hη⟩ := exists_twoForm isLocalFrameOn_expFrame fun x k =>
    ![-(Real.exp (x 0) * fderiv ℝ a x (Pi.single 1 1) 2 - fderiv ℝ a x (Pi.single 2 1) 1),
      -(fderiv ℝ a x (Pi.single 2 1) 0 - fderiv ℝ a x (Pi.single 0 1) 2),
      -(fderiv ℝ a x (Pi.single 0 1) 1 - Real.exp (x 0) * fderiv ℝ a x (Pi.single 1 1) 0
        - a x 1)] k
  exact ⟨η, c, hc1, (hc2 η).2 (Filter.Eventually.of_forall fun x => ⟨hη x 0, hη x 1, hη x 2⟩)⟩

end ExpSpace

section Torus

open Manifold.FlatTorus

/-- Almost everywhere for the volume of the coordinate frame of the flat torus means almost
everywhere for its Haar measure. -/
theorem ae_frameVolume_torusFrame :
    ae (frameVolume (torusFrame (d := 3))) = ae (haar 3) := by
  rw [frameVolume_torusFrame_eq_haar]

/-- A real example on a closed manifold: on the flat three-torus every continuously
differentiable pair of a spinor and a one-form is a configuration, with its derivatives along
the coordinate fields as derivative components. -/
theorem exists_configuration_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {f : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ)} (hf : ContDiff ℝ 1 (f ∘ proj)) :
    ∃ c : Configuration he, ∀ᵐ q ∂haar 3,
      c.1 q = (f q, fun i => frameDeriv torusFrame i f q) := by
  set J : FlatTorus 3 → (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :=
    fun q => (f q, fun i => frameDeriv torusFrame i f q) with hJ
  have hcf : Continuous f := isQuotientMap_proj.continuous_iff.2 hf.continuous
  have hJc : Continuous J :=
    hcf.prodMk (continuous_pi fun i => continuous_frameDeriv_torusFrame hf i)
  have hL : MemLp J 2 (frameVolume (torusFrame (d := 3))) := by
    rw [frameVolume_torusFrame_eq_haar]
    exact memLp_haar_of_continuous hJc 2
  have hae : ∀ᵐ q ∂frameVolume (torusFrame (d := 3)), hL.toLp J q = J q := hL.coeFn_toLp
  refine ⟨⟨hL.toLp J, fun i => ?_⟩, ?_⟩
  · refine (isWeakFrameDeriv_torusFrame hf i).congr ?_ ?_
    · filter_upwards [hae] with q hq
      rw [hq]
    · filter_upwards [hae] with q hq
      rw [hq]
  · rw [← ae_frameVolume_torusFrame]
    exact hae

/-- **The configuration space of the flat three-torus in Fourier coefficients.**  A pair
`F = (ψ, a)` of a spinor and a one-form on the flat three-torus is the value of a configuration
if and only if it is square integrable and the family `|n|² (|c n|² + |s n|²)` is summable over
`n ∈ ℤ³`, where `c n` and `s n` are the integrals of `F` against the real and the imaginary part
`cos (2 π n · x)` and `sin (2 π n · x)` of the character with frequency `n`: the classical
description of the Sobolev space `L²_1` of the torus by Fourier series. -/
theorem exists_configuration_torusFrame_iff_summable
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (F : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :
    (∃ c : Configuration he, ∀ᵐ q ∂haar 3, (c.1 q).1 = F q) ↔
      MemLp F 2 (haar 3) ∧ Summable fun n : Fin 3 → ℤ => (∑ j, (n j : ℝ) ^ 2) *
        (‖∫ q, (torusPhase n q).re • F q ∂haar 3‖ ^ 2 +
          ‖∫ q, (torusPhase n q).im • F q ∂haar 3‖ ^ 2) := by
  have hiff := memFrameL2Sobolev_one_torusFrame_iff_summable_coeff (d := 3) (F := F)
  constructor
  · rintro ⟨c, hc⟩
    rw [← ae_frameVolume_torusFrame] at hc
    exact hiff.1 ((memFrameL2Sobolev_one_of_mem_frameSobolevJets c.2).congr_ae hc)
  · intro h
    obtain ⟨J, hJ, hJF⟩ :=
      exists_mem_frameSobolevJets_of_memFrameL2Sobolev_one (he := he) (hiff.2 h)
    refine ⟨⟨J, hJ⟩, ?_⟩
    rw [← ae_frameVolume_torusFrame]
    exact hJF

/-- **A one-form with a jump is not a configuration.**  On the flat three-torus let `t ∈ [0, 1)`
be the representative of the first coordinate.  The one-form with components
`(cos (π t), sin (π t), 0)` in the coordinate frame has length one everywhere, but it jumps
across the two-torus `t = 0`: it is not of class `L²_1`, and no configuration has this one-form,
whatever its spinor. -/
theorem not_exists_configuration_torusFrame_jump
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (ψ : FlatTorus 3 → ℍ[ℝ]) :
    ¬ ∃ c : Configuration he, ∀ᵐ q ∂haar 3,
      (c.1 q).1 = (ψ q, ![Real.cos (Real.pi * lift q 0), Real.sin (Real.pi * lift q 0), 0]) := by
  rintro ⟨c, hc⟩
  rw [← ae_frameVolume_torusFrame] at hc
  have h1 : MemFrameL2Sobolev he 1 fun q : FlatTorus 3 =>
      ![Real.cos (Real.pi * lift q 0), Real.sin (Real.pi * lift q 0), 0] :=
    (configuration_memFrameL2Sobolev_oneForm c).congr_ae
      (hc.mono fun q hq => congrArg Prod.snd hq)
  set L : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight (1 : ℂ) +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight Complex.I
    with hL
  have h2 := h1.clm_comp L
  have h3 : (fun q : FlatTorus 3 =>
      L ![Real.cos (Real.pi * lift q 0), Real.sin (Real.pi * lift q 0), 0]) =
      fun q : FlatTorus 3 => Complex.exp (Real.pi * Complex.I * (lift q 0 : ℝ)) := by
    funext q
    have harg : (Real.pi * Complex.I * (lift q 0 : ℝ) : ℂ) =
        ((Real.pi * lift q 0 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [hL]
  rw [h3] at h2
  exact not_memFrameL2Sobolev_succ_exp_pi_I_lift 0 0 h2

/-- On the flat three-torus a configuration is determined by its value: the derivative
components, which are kept as data, are unique almost everywhere. -/
theorem configuration_torusFrame_eq_of_ae_eq
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    (c c' : Configuration he)
    (h : ∀ᵐ q ∂haar 3, (c.1 q).1 = (c'.1 q).1) : c = c' := by
  refine configuration_eq_of_ae_eq c c' ?_
  rw [ae_frameVolume_torusFrame]
  exact h

/-- The configuration space of a closed manifold is a Hilbert space: on the flat three-torus the
configurations form a closed subspace of the space `L²` of jets, so the configuration space is
complete for the norm of a spinor and a one-form together with their derivatives, the norm of
`L²_1`. -/
theorem completeSpace_configuration_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) :
    CompleteSpace (Configuration he) :=
  completeSpace_coe_iff_isComplete.mpr isComplete_setOf_mem_frameSobolevJets_torusFrame

/-- Constant configurations on the flat three-torus: a configuration whose spinor and one-form
are constant almost everywhere has vanishing derivative components, and such a configuration
exists for every constant. -/
theorem configuration_torusFrame_const
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (ψ₀ : ℍ[ℝ]) (a₀ : Fin 3 → ℝ) :
    (∃ c : Configuration he, ∀ᵐ q ∂haar 3, (c.1 q).1 = (ψ₀, a₀)) ∧
      ∀ c : Configuration he,
        (∀ᵐ q ∂haar 3, (c.1 q).1 = (ψ₀, a₀)) → ∀ᵐ q ∂haar 3, c.1 q = ((ψ₀, a₀), 0) := by
  obtain ⟨c₀, hc₀⟩ := exists_configuration_torusFrame he
    (f := fun _ : FlatTorus 3 => ((ψ₀, a₀) : ℍ[ℝ] × (Fin 3 → ℝ))) contDiff_const
  have hc₀' : ∀ᵐ q ∂haar 3, c₀.1 q = ((ψ₀, a₀), 0) := by
    filter_upwards [hc₀] with q hq
    rw [hq]
    exact Prod.ext rfl (funext fun i => frameDeriv_const (e := torusFrame) (i := i) _ q)
  refine ⟨⟨c₀, hc₀'.mono fun q hq => by rw [hq]⟩, fun c hc => ?_⟩
  have h : c = c₀ := by
    refine configuration_torusFrame_eq_of_ae_eq c c₀ ?_
    filter_upwards [hc, hc₀'] with q hq hq'
    rw [hq, hq']
  rw [h]
  exact hc₀'

/-- Conversely, the torus being connected, a configuration of the flat three-torus whose
derivative components vanish almost everywhere is constant almost everywhere. -/
theorem configuration_torusFrame_ae_const
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    (c : Configuration he)
    (h : ∀ᵐ q ∂haar 3, (c.1 q).2 = 0) :
    ∃ (ψ₀ : ℍ[ℝ]) (a₀ : Fin 3 → ℝ), ∀ᵐ q ∂haar 3, (c.1 q).1 = (ψ₀, a₀) := by
  have hmem : MemLp (fun q => (c.1 q).1) 2 (haar 3) := by
    have h1 : MemLp (fun q => c.1 q) 2 (frameVolume (torusFrame (d := 3))) := Lp.memLp c.1
    exact h1.fst.mono_measure frameVolume_torusFrame_eq_haar.ge
  have hw : ∀ i : Fin 3, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
      (fun q => (c.1 q).1) fun _ => 0 := by
    intro i
    refine (c.2 i).congr (ae_eq_refl _) ?_
    rw [ae_frameVolume_torusFrame]
    filter_upwards [h] with q hq
    rw [hq]
    rfl
  have hconst := ae_eq_const_of_isWeakFrameDeriv_zero hmem hw
  exact ⟨(∫ q, (c.1 q).1 ∂haar 3).1, (∫ q, (c.1 q).1 ∂haar 3).2, hconst⟩

/-- Constant monopoles on a closed manifold.  On the flat three-torus, with the spin-c structure
of the third coordinate field, a configuration whose spinor `ψ₀` and one-form `a₀` are constant
is a monopole exactly when `c(a₀) ψ₀ = 0` and `∗η = (1/4) ψ₀ k star ψ₀` almost everywhere. -/
theorem isMonopole_torusFrame_const_iff
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) {ψ₀ : ℍ[ℝ]}
    {a₀ : Fin 3 → ℝ} {c : Configuration he}
    (hc : ∀ᵐ q ∂haar 3, (c.1 q).1 = (ψ₀, a₀)) :
    IsMonopole he (torusFrame 2) η c ↔
      clifford a₀ ψ₀ = 0 ∧
        ∀ᵐ q ∂haar 3, ∀ k,
          η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] =
            (1 / 4) * ![(ψ₀ * imQ (Pi.single 2 1) * star ψ₀).imI,
              (ψ₀ * imQ (Pi.single 2 1) * star ψ₀).imJ,
              (ψ₀ * imQ (Pi.single 2 1) * star ψ₀).imK] k := by
  have hne : (ae (haar 3)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  rw [← Filter.eventually_const (f := ae (haar 3)) (p := clifford a₀ ψ₀ = 0),
    ← Filter.eventually_and, IsMonopole, ae_frameVolume_torusFrame]
  refine Filter.eventually_congr ?_
  filter_upwards [(configuration_torusFrame_const he ψ₀ a₀).2 c hc] with q hq
  rw [hq]
  have h0 : (((ψ₀, a₀), 0) : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) =
      ((ψ₀, a₀), fun i => ((0 : Fin 3 → ℍ[ℝ]) i, (0 : Fin 3 → Fin 3 → ℝ) i)) := rfl
  rw [h0, seibergWittenAt_of_structureFunction_eq_zero he η q
    (fun i j k => structureFunction_torusFrame i j k q)]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, sub_self, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, funext_iff, sub_eq_zero, smul_eq_zero]
  refine and_congr ?_ (forall_congr' fun k => eq_comm)
  rw [spinorSMul_single_I_eq_zero_iff]
  norm_num

/-- A real example on a closed manifold, with a spinor which vanishes nowhere: on the flat
three-torus there is a perturbation `η`, with `η (e 0, e 1) = 1/4` and
`η (e 1, e 2) = η (e 2, e 0) = 0`, and a monopole for it with constant spinor `1` and the base
gauge field. -/
theorem exists_isMonopole_torusFrame_one
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) :
    ∃ (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ)
      (c : Configuration he),
      (∀ q k, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] = ![0, 0, 1 / 4] k) ∧
      IsMonopole he (torusFrame 2) η c ∧
      ∀ᵐ q ∂haar 3, (c.1 q).1 = (1, 0) := by
  obtain ⟨η, hη⟩ := exists_twoForm he fun _ => ![0, 0, 1 / 4]
  obtain ⟨c, hc⟩ := (configuration_torusFrame_const he 1 0).1
  refine ⟨η, c, hη, (isMonopole_torusFrame_const_iff η hc).mpr
    ⟨?_, ae_of_all _ fun q k => ?_⟩, hc⟩
  · ext <;> simp [clifford, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
  rw [hη]
  fin_cases k <;> simp [imI_imQ, imJ_imQ, imK_imQ]

/-- **The key estimate is sharp.**  The flat three-torus has scalar curvature zero, and a
perturbation of norm `1/4` at every point has a monopole with `|ψ|² = 1`, four times this norm. -/
theorem exists_isMonopole_torusFrame_norm_sq_eq
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) :
    (∀ q, frameScalarCurvature he q = 0) ∧
      ∃ (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he),
        (∀ q, √(∑ k, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] ^ 2) = 1 / 4) ∧
          IsMonopole he (torusFrame 2) η c ∧ ∀ᵐ q ∂haar 3, ‖(c.1 q).1.1‖ ^ 2 = 1 := by
  obtain ⟨η, c, hη, hm, hc⟩ := exists_isMonopole_torusFrame_one he
  refine ⟨fun q => ?_, η, c, fun q => ?_, hm, hc.mono fun q hq => by rw [hq]; simp⟩
  · have h0 : ∀ i j k, frameLeviCivitaCoeff he i j k = fun _ => 0 := fun i j k =>
      funext fun x => by simp [frameLeviCivitaCoeff, structureFunction_torusFrame]
    have h1 : ∀ i, frameDeriv torusFrame i (fun _ : FlatTorus 3 => (0 : ℝ)) q = 0 := fun i => by
      rw [frameDeriv, mfderiv_const]
      rfl
    simp [frameScalarCurvature, frameRiemannCoeff, h0, h1]
  · simp [hη, Fin.sum_univ_three]

/-- Something that is not a monopole on a closed manifold: a configuration with constant spinor
and one-form on the flat three-torus solves the unperturbed equations only if its spinor is
zero, because `|q(ψ)| = (1/2) |ψ|²`. -/
theorem isMonopole_zero_torusFrame_const_iff
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {ψ₀ : ℍ[ℝ]} {a₀ : Fin 3 → ℝ} {c : Configuration he}
    (hc : ∀ᵐ q ∂haar 3, (c.1 q).1 = (ψ₀, a₀)) :
    IsMonopole he (torusFrame 2) 0 c ↔ ψ₀ = 0 := by
  have hne : (ae (haar 3)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  rw [isMonopole_torusFrame_const_iff 0 hc]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨x, hx⟩ := h.exists
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp [imI_imQ, imJ_imQ, imK_imQ, re_imQ] at h0 h1 h2
    have hsq : (ψ₀.re ^ 2 + ψ₀.imI ^ 2 + ψ₀.imJ ^ 2 + ψ₀.imK ^ 2) ^ 2 = 0 := by
      nlinarith [h0, h1, h2]
    have hn : normSq ψ₀ = 0 := by
      rw [normSq_def']
      exact pow_eq_zero_iff (two_ne_zero) |>.mp hsq
    exact normSq_eq_zero.mp hn
  · rintro rfl
    refine ⟨by simp [clifford], ae_of_all _ fun x k => ?_⟩
    fin_cases k <;> simp

/-- A phenomenon of closed manifolds.  For a monopole on the flat three-torus the integral of
each component of `(1/2) q(ψ) / i - ∗η` vanishes: by the second equation this one-form is
`∗F_A / i`, here the curl of the one-form `a`, and the integral of a weak derivative over a
closed manifold is zero. -/
theorem IsMonopole.integral_torusFrame
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    {c : Configuration he}
    (h : IsMonopole he (torusFrame 2) η c) (k : Fin 3) :
    ∫ q, ((1 / 2) * (quadratic (Pi.single 2 1) (c.1 q).1.1 (Pi.single k 1)).im
      - η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) ∂haar 3 = 0 := by
  have hw : ∀ i j : Fin 3, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
      (fun q => (c.1 q).1.2 j) (fun q => ((c.1 q).2 i).2 j) := fun i j =>
    (c.2 i).clm_comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)))
  have hae : (fun q => (1 / 2) * (quadratic (Pi.single 2 1) (c.1 q).1.1 (Pi.single k 1)).im
      - η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) =ᵐ[haar 3]
      fun q => ((c.1 q).2 (k + 1)).2 (k + 2) - ((c.1 q).2 (k + 2)).2 (k + 1) := by
    have h1 := (isMonopole_iff _ _ η c).mp h
    rw [ae_frameVolume_torusFrame] at h1
    filter_upwards [h1] with q hq
    have h2 := hq.2 k
    rw [direction_frame] at h2
    have hd : direction he (torusFrame 2) =
        fun _ => Pi.single 2 1 := funext fun y => direction_frame _ 2 y
    have hcurv : curvature he (torusFrame 2) q (c.1 q).1.2
        (fun i => ((c.1 q).2 i).2) (k + 1) (k + 2) =
        ((c.1 q).2 (k + 1)).2 (k + 2) - ((c.1 q).2 (k + 2)).2 (k + 1) := by
      simp [curvature, hd, frameDeriv_const, structureFunction_torusFrame]
    rw [← h2, hcurv]
    ring
  rw [integral_congr_ae hae, integral_sub (integrable_of_isWeakFrameDeriv (hw _ _))
    (integrable_of_isWeakFrameDeriv (hw _ _)), integral_eq_zero_of_isWeakFrameDeriv (hw _ _),
    integral_eq_zero_of_isWeakFrameDeriv (hw _ _), sub_zero]

/-- The wall on a closed manifold: if the flat three-torus carries a reducible monopole for the
perturbation `i η`, then the integral over the torus of each component of `∗η` vanishes. -/
theorem IsMonopole.integral_perturbation_torusFrame
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    {c : Configuration he}
    (h : IsMonopole he (torusFrame 2) η c)
    (h0 : ∀ᵐ q ∂haar 3, (c.1 q).1.1 = 0) (k : Fin 3) :
    ∫ q, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] ∂haar 3 = 0 := by
  have h1 := h.integral_torusFrame k
  have hae : (fun q => (1 / 2) * (quadratic (Pi.single 2 1) (c.1 q).1.1 (Pi.single k 1)).im
      - η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) =ᵐ[haar 3]
      fun q => -η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] := by
    filter_upwards [h0] with q hq
    rw [hq, quadratic_zero]
    simp
  rw [integral_congr_ae hae, integral_neg, neg_eq_zero] at h1
  exact h1

/-- Monopoles which are not reducible: for a perturbation with `η (e 0, e 1) = 1/4` and
`η (e 1, e 2) = η (e 2, e 0) = 0` on the flat three-torus, whose integral is not zero, no monopole
has a spinor which vanishes almost everywhere. -/
theorem not_isMonopole_torusFrame_of_reducible
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ}
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ q k, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] = ![0, 0, 1 / 4] k)
    {c : Configuration he}
    (h0 : ∀ᵐ q ∂haar 3, (c.1 q).1.1 = 0) :
    ¬IsMonopole he (torusFrame 2) η c := by
  intro h
  have h1 := h.integral_perturbation_torusFrame h0 2
  simp only [hη] at h1
  simp at h1

/-- The direction of the field `cos (2 π q₀) e 0 + sin (2 π q₀) e 1` on the flat three-torus, a
field of unit vectors which turns once in the plane of the first two coordinate fields. -/
theorem direction_torusFrame_winding
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ∀ q, u q = (torusPhase (Pi.single 0 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 0 1) q).im • torusFrame 1 q) (q : FlatTorus 3) :
    direction he u q =
      ![(torusPhase (Pi.single 0 1) q).re, (torusPhase (Pi.single 0 1) q).im, 0] := by
  have hx : q ∈ (univ : Set (FlatTorus 3)) := mem_univ q
  have hn : (torusPhase (Pi.single 0 1 : Fin 3 → ℤ) q).re ^ 2 +
      (torusPhase (Pi.single 0 1 : Fin 3 → ℤ) q).im ^ 2 = 1 := by
    have h := norm_torusPhase (Pi.single 0 1 : Fin 3 → ℤ) q
    have h2 := Complex.sq_norm (torusPhase (Pi.single 0 1 : Fin 3 → ℤ) q)
    rw [h, Complex.normSq_apply] at h2
    linarith
  have hcoef : ∀ j, he.coeff j q (u q) =
      ![(torusPhase (Pi.single 0 1) q).re, (torusPhase (Pi.single 0 1) q).im, 0] j := by
    intro j
    rw [hu, map_add, map_smul, map_smul, he.coeff_self hx, he.coeff_self hx]
    fin_cases j <;> simp
  unfold direction
  simp only [hcoef, Fin.sum_univ_three]
  simp [hn]

/-- The derivatives of the direction of the field `cos (2 π q₀) e 0 + sin (2 π q₀) e 1` along
the coordinate fields: `2 π (-sin (2 π q₀), cos (2 π q₀), 0)` along `e 0` and zero along the
other two. -/
theorem frameDeriv_direction_torusFrame_winding
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ∀ q, u q = (torusPhase (Pi.single 0 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 0 1) q).im • torusFrame 1 q) (i : Fin 3) (q : FlatTorus 3) :
    frameDeriv torusFrame i (direction he u) q =
      (if i = 0 then 2 * Real.pi else 0) •
        ![-(torusPhase (Pi.single 0 1) q).im, (torusPhase (Pi.single 0 1) q).re, 0] := by
  set L : ℂ →L[ℝ] (Fin 3 → ℝ) :=
    Complex.reCLM.smulRight (Pi.single 0 1 : Fin 3 → ℝ) +
      Complex.imCLM.smulRight (Pi.single 1 1 : Fin 3 → ℝ) with hL
  have hLz : ∀ z : ℂ, L z = ![z.re, z.im, 0] := by
    intro z
    funext j
    fin_cases j <;> simp [hL]
  have hfun : direction he u = fun q => L (torusPhase (Pi.single 0 1) q) := by
    funext q
    rw [direction_torusFrame_winding he hu, hLz]
  have hph : ContDiff ℝ 1 (torusPhase (Pi.single 0 1 : Fin 3 → ℤ) ∘ proj) :=
    (contDiff_torusPhase _).of_le (by simp)
  rw [hfun, frameDeriv_torusFrame_clm_comp L hph, frameDeriv_torusPhase, hLz]
  funext j
  fin_cases i <;> fin_cases j <;> simp

/-- **A monopole for a vector field which is not a frame field, on a closed manifold.**  On the
flat three-torus take the field `u = cos (2 π q₀) e 0 + sin (2 π q₀) e 1`, of unit length, which
turns once in the plane of the first two coordinate fields, and a perturbation with
`η (e 1, e 2) = 1/4` and `η (e 2, e 0) = η (e 0, e 1) = 0`.  The spinor
`ψ = exp (-π q₀ i) exp (-π q₀ k)`, which in terms of `cos (2 π q₀)` and `sin (2 π q₀)` is
`(1 + cos)/2 - (sin/2) i - ((1 - cos)/2) j - (sin/2) k`, with the gauge field
`A₀ - 2 π i θ⁰`, is a monopole.  The spinor has norm one and is parallel: it turns by half the
angle of `u`, the term `-(1/2) ψ (e 0 n) n` of the connection, with `n = u / |u|`, cancelling
the derivative of `ψ` together with the gauge field. -/
theorem exists_isMonopole_torusFrame_winding
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ∀ q, u q = (torusPhase (Pi.single 0 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 0 1) q).im • torusFrame 1 q)
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ q k, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] = ![1 / 4, 0, 0] k) :
    ∃ c : Configuration he, IsMonopole he u η c ∧
      ∀ᵐ q ∂haar 3, (c.1 q).1 =
        ((⟨(1 + (torusPhase (Pi.single 0 1) q).re) / 2, -(torusPhase (Pi.single 0 1) q).im / 2,
            -(1 - (torusPhase (Pi.single 0 1) q).re) / 2,
            -(torusPhase (Pi.single 0 1) q).im / 2⟩ : ℍ[ℝ]),
          ![-(2 * Real.pi), 0, 0]) := by
  set n : Fin 3 → ℤ := Pi.single 0 1 with hn
  set Kψ : ℂ × ℝ →L[ℝ] ℍ[ℝ] :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight
        ((1 / 2 : ℝ) • ((1 : ℍ[ℝ]) + imQ (Pi.single 1 1)))
      + (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight
        (-(1 / 2 : ℝ) • (imQ (Pi.single 0 1) + imQ (Pi.single 2 1)))
      + (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight
        ((1 / 2 : ℝ) • ((1 : ℍ[ℝ]) - imQ (Pi.single 1 1))) with hKψ
  set Ka : ℂ × ℝ →L[ℝ] (Fin 3 → ℝ) :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight ![-(2 * Real.pi), 0, 0] with hKa
  set g : FlatTorus 3 → ℂ × ℝ := fun q => (torusPhase n q, 1) with hg
  have hph : ContDiff ℝ 1 (torusPhase n ∘ proj) := (contDiff_torusPhase n).of_le (by simp)
  have hgc : ContDiff ℝ 1 (g ∘ proj) := hph.prodMk contDiff_const
  have hfc : ContDiff ℝ 1 ((fun q => (Kψ.prod Ka) (g q)) ∘ proj) :=
    (Kψ.prod Ka).contDiff.comp hgc
  obtain ⟨c, hc⟩ := exists_configuration_torusFrame he hfc
  have hKre : ∀ (z : ℂ) (t : ℝ), (Kψ (z, t)).re = (t + z.re) / 2 := by
    intro z t
    simp [hKψ, re_imQ]
    ring
  have hKi : ∀ (z : ℂ) (t : ℝ), (Kψ (z, t)).imI = -z.im / 2 := by
    intro z t
    simp [hKψ, imI_imQ]
    ring
  have hKj : ∀ (z : ℂ) (t : ℝ), (Kψ (z, t)).imJ = -(t - z.re) / 2 := by
    intro z t
    simp [hKψ, imJ_imQ]
    ring
  have hKk : ∀ (z : ℂ) (t : ℝ), (Kψ (z, t)).imK = -z.im / 2 := by
    intro z t
    simp [hKψ, imK_imQ]
    ring
  have hdg : ∀ i q, frameDeriv torusFrame i g q =
      ((2 * Real.pi * (n i) * Complex.I) * torusPhase n q, 0) := by
    intro i q
    have h1 := frameDeriv_torusFrame_clm_comp (ContinuousLinearMap.fst ℝ ℂ ℝ) hgc i q
    have h2 := frameDeriv_torusFrame_clm_comp (ContinuousLinearMap.snd ℝ ℂ ℝ) hgc i q
    exact Prod.ext (h1.symm.trans (frameDeriv_torusPhase n i q))
      (h2.symm.trans (frameDeriv_torusFrame_const i (1 : ℝ) q))
  have hdf : ∀ i q, frameDeriv torusFrame i (fun q => (Kψ.prod Ka) (g q)) q =
      ((if i = 0 then 2 * Real.pi else 0) • Kψ (Complex.I * torusPhase n q, 0), 0) := by
    intro i q
    rw [frameDeriv_torusFrame_clm_comp (Kψ.prod Ka) hgc, hdg]
    have h3 : ((2 * Real.pi * (n i) * Complex.I) * torusPhase n q, (0 : ℝ)) =
        (if i = 0 then 2 * Real.pi else 0 : ℝ) • (Complex.I * torusPhase n q, (0 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · fin_cases i
        · simp [hn]
          ring
        · simp [hn]
        · simp [hn]
      · fin_cases i <;> simp
    rw [h3, map_smul, ContinuousLinearMap.prod_apply, Prod.smul_mk]
    generalize (if i = 0 then 2 * Real.pi else 0 : ℝ) = r
    refine Prod.ext rfl ?_
    simp [hKa]
  refine ⟨c, ?_, ?_⟩
  · rw [IsMonopole, ae_frameVolume_torusFrame]
    filter_upwards [hc] with q hq
    rw [hq]
    have hcs : (torusPhase n q).re ^ 2 + (torusPhase n q).im ^ 2 = 1 := by
      have h := norm_torusPhase n q
      have h2 := Complex.sq_norm (torusPhase n q)
      rw [h, Complex.normSq_apply] at h2
      linarith
    have key := seibergWittenAt_winding he u η q (torusPhase n q).re (torusPhase n q).im
      (2 * Real.pi) hcs (fun i j k => structureFunction_torusFrame i j k q)
      (direction_torusFrame_winding he hu q)
      (fun i => frameDeriv_direction_torusFrame_winding he hu i q) (hη q)
      (Kψ (torusPhase n q, 1)) (Kψ (Complex.I * torusPhase n q, 0))
      ⟨hKre _ _, hKi _ _, hKj _ _, hKk _ _⟩
      ⟨by rw [hKre]; simp, by rw [hKi]; simp, by rw [hKj]; simp, by rw [hKk]; simp⟩
    have hjet : (((Kψ.prod Ka) (g q)), fun i =>
        frameDeriv torusFrame i (fun q => (Kψ.prod Ka) (g q)) q) =
        ((Kψ (torusPhase n q, 1), ![-(2 * Real.pi), 0, 0]), fun i =>
          ((if i = 0 then 2 * Real.pi else 0) • Kψ (Complex.I * torusPhase n q, 0), 0)) := by
      refine Prod.ext (Prod.ext rfl ?_) (funext fun i => hdf i q)
      simp [hKa, hg]
    rw [hjet]
    exact key
  · filter_upwards [hc] with q hq
    rw [hq]
    refine Prod.ext ?_ ?_
    · ext
      · simp only [ContinuousLinearMap.prod_apply, hg, hKre]
      · simp only [ContinuousLinearMap.prod_apply, hg, hKi]
      · simp only [ContinuousLinearMap.prod_apply, hg, hKj]
      · simp only [ContinuousLinearMap.prod_apply, hg, hKk]
    · simp [hKa, hg]

/-- **The set of monopoles is invariant under the gauge group**, Lemma (I, 2.5) of the source, on
the flat three-torus with the spin-c structure of a nowhere vanishing vector field `u` whose
direction is continuously differentiable: if a gauge transformation `γ` of class `L²_2` carries
the configuration `c` of class `L²_1` to `c'`, then `c'` is a monopole for the perturbation
`i η` exactly when `c` is. -/
theorem isMonopole_iff_of_gaugeCarries_torusFrame
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q} (hu : ∀ q, u q ≠ 0)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) 1
      (direction (isLocalFrameOn_torusFrame (d := 3)) u))
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) {γ : FlatTorus 3 → ℂ}
    {c c' : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hγ : IsGaugeTransformation isLocalFrameOn_torusFrame γ)
    (h : GaugeCarries isLocalFrameOn_torusFrame u γ c c') :
    IsMonopole isLocalFrameOn_torusFrame u η c' ↔ IsMonopole isLocalFrameOn_torusFrame u η c := by
  obtain ⟨θ, dθ, hj⟩ :=
    h.2.2.exists_ae_jet_torusFrame ((contMDiff_iff_contDiff_comp_proj _).1 hdir) hγ
  have key : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), γ x ≠ 0 ∧
      seibergWittenAt isLocalFrameOn_torusFrame u η x (c'.1 x) =
        (spinorSMul (direction isLocalFrameOn_torusFrame u x) (starRingEnd ℂ (γ x))
            (seibergWittenAt isLocalFrameOn_torusFrame u η x (c.1 x)).1,
          (seibergWittenAt isLocalFrameOn_torusFrame u η x (c.1 x)).2) := by
    filter_upwards [hj] with x hx
    obtain ⟨hn, hs, hc⟩ := hx
    have hne : γ x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    refine ⟨hne, ?_⟩
    have hz : (starRingEnd ℂ (γ x)).re ^ 2 + (starRingEnd ℂ (γ x)).im ^ 2 = 1 := by
      have h2 := Complex.sq_norm (γ x)
      rw [hn, Complex.normSq_apply] at h2
      simp only [Complex.conj_re, Complex.conj_im]
      nlinarith [h2]
    have hG := seibergWittenAt_gauge isLocalFrameOn_torusFrame u hu η x
      (starRingEnd ℂ (γ x)) hz (θ x) (dθ x)
      (fun i j => by simp [structureFunction_torusFrame, hs i j])
      (c.1 x).1.1 (c.1 x).1.2 (fun j => ((c.1 x).2 j).1) (fun j => ((c.1 x).2 j).2)
    rw [hc]
    exact hG
  unfold IsMonopole
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · filter_upwards [hm, key] with x hx hk
    rw [hk.2] at hx
    have h1 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have h3 := spinorSMul_mul (direction isLocalFrameOn_torusFrame u x)
      (direction_sq_add_sq_add_sq _ u (hu x)) (starRingEnd ℂ (γ x))⁻¹ (starRingEnd ℂ (γ x))
      (seibergWittenAt isLocalFrameOn_torusFrame u η x (c.1 x)).1
    rw [inv_mul_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hk.1), spinorSMul_one, h1] at h3
    refine Prod.ext ?_ h2
    rw [h3]
    simp [spinorSMul]
  · filter_upwards [hm, key] with x hx hk
    rw [hk.2, hx]
    refine Prod.ext ?_ rfl
    simp [spinorSMul]

/-- **Isomorphic spin-c structures have the same monopoles**: the change of the frame of the
spinor bundle by a map to the unit quaternions, on the flat three-torus.  Let `g` be a smooth map
to the unit quaternions and `u` a field with direction `n = g⁻¹ k g`, the third coordinate field
rotated by `g`.  Right multiplication by `g` commutes with Clifford multiplication and carries
the complex structure of the third coordinate field to that of `u`, and the gauge field
`A₀ + i a` of the first spin-c structure to `A₀ + i (a + 2 (dg g⁻¹)_k)` of the second.  So a
configuration `c'` of class `L²_1` with spinor `ψ g` and one-form `a + 2 (dg g⁻¹)_k` is a monopole
for the spin-c structure of `u` exactly when the configuration `c = (ψ, a)` is a monopole for
that of the third coordinate field, with the same perturbation.  The equivalence uses the term
`-(1/2) ψ (e i n) n` of the connection on spinors and the curvature `-n · (e i n × e j n)` of the
base gauge field of `u`, which is the exterior derivative of `-2 (dg g⁻¹)_k`. -/
theorem isMonopole_mul_rotation_torusFrame_iff {g : FlatTorus 3 → ℍ[ℝ]}
    (hg : ContDiff ℝ ∞ (g ∘ proj)) (hg1 : ∀ q, ‖g q‖ = 1)
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ∀ q, imQ (direction (isLocalFrameOn_torusFrame (d := 3)) u q) =
      star (g q) * imQ (Pi.single 2 1) * g q)
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ)
    {c c' : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (h : ∀ᵐ q ∂haar 3, (c'.1 q).1 = ((c.1 q).1.1 * g q,
      fun i => (c.1 q).1.2 i + 2 * (frameDeriv torusFrame i g q * star (g q)).imK)) :
    IsMonopole isLocalFrameOn_torusFrame u η c' ↔
      IsMonopole isLocalFrameOn_torusFrame (torusFrame 2) η c := by
  have hn : ∀ q, normSq (g q) = 1 := fun q => by
    rw [Quaternion.normSq_eq_norm_mul_self, hg1, mul_one]
  rw [← ae_frameVolume_torusFrame] at h
  have key := ae_seibergWittenAt_mul_rotation_torusFrame hg hn hu η h
  have hne : ∀ q, g q ≠ 0 := fun q h0 => by
    have := hg1 q
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  unfold IsMonopole
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · filter_upwards [hm, key] with q hq hk
    rw [hk] at hq
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_right (hne q)) h2
  · filter_upwards [hm, key] with q hq hk
    rw [hk, hq]
    refine Prod.ext ?_ rfl
    simp

/-- A real example in which the base gauge field is not flat, with nothing assumed: on the flat
three-torus there are a nowhere vanishing field `u`, whose base gauge field has curvature
`-16 π²` on the coordinate fields `e 0, e 1` at the origin, a perturbation `η` with
`η (e 0, e 1) = 1/4` and the other two components zero, and a monopole for the spin-c structure
of `u` whose spinor has length one everywhere. -/
theorem exists_isMonopole_torusFrame_rotation :
    ∃ (u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q)
      (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ)
      (c : Configuration (isLocalFrameOn_torusFrame (d := 3))),
      (∀ q, u q ≠ 0) ∧
      curvature (isLocalFrameOn_torusFrame (d := 3)) u 0 0 0 0 1 = -(16 * Real.pi ^ 2) ∧
      (∀ q k, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] = ![0, 0, 1 / 4] k) ∧
      IsMonopole isLocalFrameOn_torusFrame u η c ∧
      ∀ᵐ q ∂haar 3, ‖(c.1 q).1.1‖ = 1 := by
  obtain ⟨η, c₀, hη, hm, hc₀⟩ := exists_isMonopole_torusFrame_one
    (isLocalFrameOn_torusFrame (d := 3))
  have hg := contDiff_rotationExample
  have hn := normSq_rotationExample
  have hg1 : ∀ q, ‖rotationExample q‖ = 1 := fun q => by
    have h := hn q
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    nlinarith [norm_nonneg (rotationExample q)]
  have hu : ∀ q, imQ (direction (isLocalFrameOn_torusFrame (d := 3))
      (rotatedField rotationExample) q) =
      star (rotationExample q) * imQ (Pi.single 2 1) * rotationExample q :=
    fun q => imQ_direction_rotatedField q (hn q)
  have hf : ContDiff ℝ 1 ((fun q => (rotationExample q, fun i : Fin 3 =>
      2 * (frameDeriv torusFrame i rotationExample q * star (rotationExample q)).imK)) ∘ proj) :=
    (hg.of_le (by simp)).prodMk (contDiff_pi.2 fun l =>
      ((2 : ℝ) • quaternionCoord 3).contDiff.comp (contDiff_frameDeriv_mul_star hg l))
  obtain ⟨c, hc⟩ := exists_configuration_torusFrame (isLocalFrameOn_torusFrame (d := 3)) hf
  have h : ∀ᵐ q ∂haar 3, (c.1 q).1 = ((c₀.1 q).1.1 * rotationExample q,
      fun i => (c₀.1 q).1.2 i +
        2 * (frameDeriv torusFrame i rotationExample q * star (rotationExample q)).imK) := by
    filter_upwards [hc, hc₀] with q hq hq₀
    rw [hq, hq₀]
    simp
  refine ⟨rotatedField rotationExample, η, c, fun q h0 => ?_,
    curvature_rotatedField_rotationExample_zero, hη,
    (isMonopole_mul_rotation_torusFrame_iff hg hg1 hu η h).2 hm, ?_⟩
  · have h1 := hu q
    have hd0 : direction (isLocalFrameOn_torusFrame (d := 3)) (rotatedField rotationExample) q
        = 0 := by
      funext i
      simp [direction, h0]
    rw [hd0] at h1
    have h2 := congrArg normSq h1
    rw [map_mul, map_mul, Quaternion.normSq_star, hn q] at h2
    simp [Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h2
  · filter_upwards [hc] with q hq
    rw [hq]
    exact hg1 q

/-- The examples on the flat three-torus with nothing assumed: the coordinate fields form a
frame, and for it there are a perturbation with `η (e 0, e 1) = 1/4` and the other two
components zero and a monopole for the spin-c structure of the third field with constant spinor
`1` and the base gauge field. -/
theorem exists_frame_isMonopole_torusFrame_one :
    ∃ (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
      (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he),
      (∀ q k, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] = ![0, 0, 1 / 4] k) ∧
      IsMonopole he (torusFrame 2) η c ∧ ∀ᵐ q ∂haar 3, (c.1 q).1 = (1, 0) :=
  ⟨isLocalFrameOn_torusFrame, exists_isMonopole_torusFrame_one isLocalFrameOn_torusFrame⟩

/-- The monopole of the winding field with nothing assumed: on the flat three-torus there are
the field `u = cos (2 π q₀) e 0 + sin (2 π q₀) e 1`, a perturbation with `η (e 1, e 2) = 1/4`
and the other two components zero, and a monopole for the spin-c structure of `u` whose spinor
is `exp (-π q₀ i) exp (-π q₀ k)` and whose gauge field is `A₀ - 2 π i θ⁰`. -/
theorem exists_frame_isMonopole_torusFrame_winding :
    ∃ (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
      (u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q)
      (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he),
      (∀ q, u q = (torusPhase (Pi.single 0 1) q).re • torusFrame 0 q +
        (torusPhase (Pi.single 0 1) q).im • torusFrame 1 q) ∧
      (∀ q k, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] = ![1 / 4, 0, 0] k) ∧
      IsMonopole he u η c ∧
      ∀ᵐ q ∂haar 3, (c.1 q).1 =
        ((⟨(1 + (torusPhase (Pi.single 0 1) q).re) / 2, -(torusPhase (Pi.single 0 1) q).im / 2,
            -(1 - (torusPhase (Pi.single 0 1) q).re) / 2,
            -(torusPhase (Pi.single 0 1) q).im / 2⟩ : ℍ[ℝ]),
          ![-(2 * Real.pi), 0, 0]) := by
  have he := isLocalFrameOn_torusFrame (d := 3)
  obtain ⟨η, hη⟩ := exists_twoForm he fun _ => ![1 / 4, 0, 0]
  obtain ⟨c, hc⟩ := exists_isMonopole_torusFrame_winding he
    (u := fun q => (torusPhase (Pi.single 0 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 0 1) q).im • torusFrame 1 q) (fun _ => rfl) hη
  exact ⟨he, _, η, c, fun _ => rfl, hη, hc⟩

/-- On the flat three-torus with the spin-c structure of the third coordinate field, the
Chern-Simons-Dirac functional of the frame model is the integral over the torus of
`(1/2) (⟨ψ, D_A ψ⟩ - a ∧ (da + 2 η))` on the jets of the configuration
(`SeibergWitten.torusCsd`, `SeibergWitten.csdDensity`): the base gauge field is flat, the
coordinate fields commute and the volume of the frame is the Haar measure. -/
theorem chernSimonsDirac_torusFrame_two
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ)
    (c : Configuration (isLocalFrameOn_torusFrame (d := 3))) :
    chernSimonsDirac isLocalFrameOn_torusFrame (torusFrame 2) η c = torusCsd η c := by
  have hμ : ∀ F : FlatTorus 3 → ℝ,
      ∫ x, F x ∂frameVolume (torusFrame (d := 3)) = ∫ x, F x ∂haar 3 := fun F => by
    rw [frameVolume_torusFrame_eq_haar]
  rw [torusCsd_eq]
  unfold chernSimonsDirac
  rw [hμ]
  simp only [Quaternion.inner_def]
  rfl

/-- **The gradient of the Chern-Simons-Dirac functional and its critical points on the whole
configuration space**, Proposition (I, 2.7), formula (III, 5) and Definition (III, 2.2) of the
source, on the flat three-torus with the spin-c structure of the third coordinate field and a
perturbation `i η` with square integrable components.  For every configuration `c` of class
`L²_1`, with no further regularity: the derivative of `csd_η (c + t d)` at `t = 0` is the `L²`
product of the Seiberg-Witten map of `c` with `d`, for every configuration `d` of class `L²_1`;
and `c` is a monopole exactly when this derivative vanishes for every `d`.  The integration by
parts is done for functions of class `L²_1` on the torus (`SeibergWitten.hasDerivAt_torusCsd`);
for the converse the Seiberg-Witten map of `c` is square integrable and orthogonal to the
characters of the torus. -/
theorem hasDerivAt_chernSimonsDirac_and_isMonopole_iff_torusFrame_two
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k : Fin 3,
      MemLp (fun q => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) 2 (haar 3))
    (c : Configuration he) :
    (∀ d : Configuration he,
      HasDerivAt (fun t : ℝ => chernSimonsDirac he (torusFrame 2) η (c + t • d))
        (l2Pairing he (torusFrame 2) (fun q => seibergWittenAt he (torusFrame 2) η q (c.1 q))
          fun q => (d.1 q).1) 0) ∧
    (IsMonopole he (torusFrame 2) η c ↔ ∀ d : Configuration he,
      HasDerivAt (fun t : ℝ => chernSimonsDirac he (torusFrame 2) η (c + t • d)) 0 0) := by
  obtain rfl : he = isLocalFrameOn_torusFrame := rfl
  refine ⟨fun d => ?_, ?_⟩
  · have h := hasDerivAt_torusCsd η hη c d
    have hfun : (fun t : ℝ => chernSimonsDirac (isLocalFrameOn_torusFrame (d := 3))
        (torusFrame 2) η (c + t • d)) = fun t : ℝ => torusCsd η (c + t • d) := by
      funext t
      rw [chernSimonsDirac_torusFrame_two]
    have hval : l2Pairing (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (fun q => seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η q
          (c.1 q)) (fun q => (d.1 q).1) =
        ∫ q, (inner ℝ (seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η q
              (c.1 q)).1 (d.1 q).1.1
            + ∑ k, (seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η q
              (c.1 q)).2 k * (d.1 q).1.2 k) ∂haar 3 := by
      have hμ : ∀ F : FlatTorus 3 → ℝ,
          ∫ x, F x ∂frameVolume (torusFrame (d := 3)) = ∫ x, F x ∂haar 3 := fun F => by
        rw [frameVolume_torusFrame_eq_haar]
      unfold l2Pairing
      rw [hμ]
      simp only [Quaternion.inner_def]
      rfl
    rw [hfun, hval]
    exact h
  · rw [isMonopole_torusFrame_iff_forall_hasDerivAt_torusCsd η hη c]
    simp only [chernSimonsDirac_torusFrame_two]

end Torus

end SeibergWitten
