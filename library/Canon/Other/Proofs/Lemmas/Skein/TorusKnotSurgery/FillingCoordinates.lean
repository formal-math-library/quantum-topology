import Canon.Other.Proofs.Lemmas.Knot.Tube.SmoothSurgeryTransport
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.ModelTubeSmooth
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.FillingTubes
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.PunctureRotation

/-!
# The circle fibration of the complement of the model torus knot in coordinates

Off the two axes the circles of the fibration of the sphere with weights `(2, 2n + 1)` are
parametrised by a point of the plane without the origin, the knot lying over one of them. A
homography sends the plane without two points to this plane without the point of the knot, with
infinity going to the knot.

## Main definitions

* `Canon.TwoStrandTorusKnot.fibreChange`, `Canon.TwoStrandTorusKnot.fibreCoordinate`
* `Canon.TwoStrandTorusKnot.fibreMap`

## Main results

* `Canon.TwoStrandTorusKnot.fibreMap_spec`, `Canon.TwoStrandTorusKnot.fibreMap_injOn`
-/

noncomputable section

open Set Function
open Canon.LensGluing (phase)
open Canon.Skein.PantsCircle (ambient)
open scoped Manifold ContDiff Topology

namespace Canon

namespace LensGluing

open SolidTorus

/-- Off the core a change of torus preserves the orientation of the solid torus. -/
lemma preservesOrientationAt_torusChange (G : LensGluing) {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    PreservesOrientationAt SolidTorus.orientation SolidTorus.orientation G.torusChange x := by
  obtain ⟨w, rfl⟩ := surjective_cover x
  obtain ⟨u, hu⟩ : ∃ u, polar u = w :=
    ⟨(w.1, Complex.log w.2), Prod.ext rfl (Complex.exp_log hx)⟩
  subst hu
  have hP := contMDiff_cover.comp contMDiff_polar
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ := LinearMap.toContinuousLinearMap G.polarMatrix
  have hA : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) G.polarMatrix u A :=
    A.hasFDerivAt.hasMFDerivAt
  refine PreservesOrientationAt.of_comp_right (f := cover ∘ polar) (x := u)
    (o := coverManifoldOrientation) (preserves_cover_polar u) ?_
    ((G.contMDiffAt_torusChange hx).mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))
  rw [show G.torusChange ∘ (cover ∘ polar) = (cover ∘ polar) ∘ G.polarMatrix from
    funext fun v => cover_polar_polarMatrix G v]
  refine PreservesOrientationAt.comp (o' := coverManifoldOrientation) (preserves_cover_polar _) ?_
    (hP.mdifferentiableAt (by simp)) hA.mdifferentiableAt
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) G.polarMatrix u).toLinearMap
    coverOrientation coverOrientation
  rw [differential, hA.mfderiv]
  exact (preservesOrientation_self_iff_det_pos _ _).2
    (lt_of_lt_of_eq one_pos G.det_polarMatrix.symm)

end LensGluing

/-- Off the core a linear change of coordinates preserves the orientation of the solid torus. -/
lemma preservesOrientationAt_linearExchange {e f p q : ℤ} (h : e * p - q * f = 1)
    {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    PreservesOrientationAt SolidTorus.orientation SolidTorus.orientation
      (linearExchange e f p q) x := by
  set G : LensGluing := ⟨e, -q, f, -p, by linear_combination -h⟩
  set G' : LensGluing := ⟨1, 0, 0, -1, by norm_num⟩
  have h' := G'.torusChange_snd_ne_zero hx
  refine ((G.preservesOrientationAt_torusChange h').comp
    (G'.preservesOrientationAt_torusChange hx)
    ((G.contMDiffAt_torusChange h').mdifferentiableAt (by simp))
    ((G'.contMDiffAt_torusChange hx).mdifferentiableAt (by simp))).congr ?_
  filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hx] with y hy
  simp only [linearExchange, comp_apply, LensGluing.torusChange, G, G', zpow_zero, one_mul,
    mul_one, zpow_one]
  rw [LensGluing.phase_ofReal_mul (inv_pos.2 (norm_pos_iff.2 hy))]
  simp [LensGluing.phase, zpow_neg]

namespace TwoStrandTorusKnot

variable (n : ℕ)

/-- The change of angles `(u, φ) ↦ (u ^ 2 / φ, u ^ (2n + 1) / φ ^ n)`, the distance kept. -/
def fibreChange : Circle × ℂ → Circle × ℂ :=
  linearExchange 2 (2 * n + 1) (-n) (-1)

/-- The change of angles is the stated one. -/
lemma fibreChange_apply (u : Circle) (w : ℂ) :
    fibreChange n (u, w) = (u ^ (2 : ℤ) * phase w ^ (-1 : ℤ),
      (‖w‖ : ℂ) * ((u ^ (2 * n + 1 : ℤ) * phase w ^ (-(n : ℤ)) : Circle) : ℂ)) :=
  rfl

/-- Off the core the change of angles is smooth, preserves the orientation and keeps off the
core. -/
lemma fibreChange_spec {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (fibreChange n) x ∧
      PreservesOrientationAt SolidTorus.orientation SolidTorus.orientation (fibreChange n) x ∧
      (fibreChange n x).2 ≠ 0 :=
  ⟨(contMDiffOn_linearExchange _ _ _ _).contMDiffAt (offCore.isOpen.mem_nhds hx),
    preservesOrientationAt_linearExchange (by ring) hx, linearExchange_snd_ne_zero hx⟩

/-- Off the core the change of angles is injective. -/
lemma fibreChange_injOn : InjOn (fibreChange n) {x | x.2 ≠ 0} := fun x hx y hy e => by
  have h : (2 : ℤ) * (-n) - (-1) * (2 * n + 1) = 1 := by ring
  rw [← linearExchange_linearExchange h hx, ← linearExchange_linearExchange h hy]
  exact congrArg (linearExchange _ _ _ _) e

/-- The homography that takes `-2` and `2` to the axes and infinity to the knot. -/
def fibreCoordinate (z : ℂ) : ℂ := radius * (z + 2) / (z - 2)

/-- Off `2` the homography is smooth. -/
lemma contDiffAt_fibreCoordinate {z : ℂ} (h : z - 2 ≠ 0) :
    ContDiffAt ℝ ∞ fibreCoordinate z :=
  (contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)).mul
    ((contDiffAt_id.sub contDiffAt_const).inv h)

/-- The derivative of the homography. -/
lemma hasDerivAt_fibreCoordinate {z : ℂ} (h : z - 2 ≠ 0) :
    HasDerivAt fibreCoordinate (-4 * radius / (z - 2) ^ 2) z := by
  refine ((((hasDerivAt_id z).add_const 2).const_mul (radius : ℂ)).fun_div
    ((hasDerivAt_id z).sub_const 2) h).congr_deriv ?_
  simp only [id]
  ring

/-- The homography maps the plane without the punctures into that without the origin and the
point of the knot. -/
lemma fibreCoordinate_spec {z : ℂ} (h₁ : z + 2 ≠ 0) (h₂ : z - 2 ≠ 0) :
    fibreCoordinate z ≠ 0 ∧ fibreCoordinate z ≠ radius := by
  have hr : (radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 radius_pos.ne'
  refine ⟨div_ne_zero (mul_ne_zero hr h₁) h₂, fun e => ?_⟩
  rw [fibreCoordinate, div_eq_iff h₂, mul_right_inj' hr] at e
  exact absurd (show (2 : ℂ) = -2 by linear_combination e) (by norm_num)

/-- The homography is injective off the punctures. -/
lemma fibreCoordinate_injOn : InjOn fibreCoordinate {z | z - 2 ≠ 0} := fun x hx y hy e => by
  rw [fibreCoordinate, fibreCoordinate, div_eq_div_iff hx hy] at e
  have : (4 * radius : ℂ) * (y - x) = 0 := by linear_combination e
  have hne : (4 * radius : ℂ) ≠ 0 := by simp [radius_pos.ne']
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hne)).symm

/-- The circle fibration over the plane without the punctures. -/
def fibreMap (x : Circle × ℂ) : SphereThree :=
  standardTubeMap (fibreChange n (x.1, fibreCoordinate x.2))

/-- The fibration is smooth, preserves the orientation and misses the knot. -/
lemma fibreMap_spec {x : Circle × ℂ} (hx : x ∈ ambient) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (fibreMap n) x ∧
      PreservesOrientationAt SolidTorus.orientation (ManifoldOrientation.sphere 3) (fibreMap n) x ∧
      fibreMap n x ∉ knot n := by
  obtain ⟨hw, hwr⟩ := fibreCoordinate_spec hx.1 hx.2
  obtain ⟨s1, o1⟩ := Skein.PantsCircle.contMDiffAt_prodMk_snd_and_preservesOrientationAt (x := x)
    (contDiffAt_fibreCoordinate hx.2) (hasDerivAt_fibreCoordinate hx.2)
    (div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 radius_pos.ne'))
      (pow_ne_zero 2 hx.2))
  obtain ⟨s2, o2, -⟩ := fibreChange_spec n (x := (x.1, fibreCoordinate x.2)) hw
  have s12 := s2.comp x s1
  have s3 := contMDiff_standardTubeMap (fibreChange n (x.1, fibreCoordinate x.2))
  have o12 := PreservesOrientationAt.comp (g := fibreChange n)
    (f := fun p : Circle × ℂ => (p.1, fibreCoordinate p.2)) (x := x) o2 o1
    (s2.mdifferentiableAt (by simp)) (s1.mdifferentiableAt (by simp))
  refine ⟨s3.comp x s12, PreservesOrientationAt.comp (g := standardTubeMap)
    (isOrientationPreserving_standardTubeMap _) o12 (s3.mdifferentiableAt (by simp))
      (s12.mdifferentiableAt (by simp)), fun hm => ?_⟩
  rw [← (isOrientedTube_modelTubeMap n).range_core] at hm
  obtain ⟨v, hv⟩ := hm
  have hknot : modelTubeMap n (v, 0) = standardTubeMap (fibreChange n (v, (radius : ℂ))) := by
    rw [fibreChange_apply n v,
      show phase (radius : ℂ) = 1 by
        simp [phase, Complex.arg_ofReal_of_nonneg radius_pos.le]]
    simp only [modelTubeMap, comp_apply, orbitShear, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk, twoStrandTubeMap, mul_zero, OpenPartialHomeomorph.univBall_apply_zero,
      add_zero, mul_one, one_zpow, Complex.norm_real,
      Real.norm_of_nonneg radius_pos.le]
    norm_cast
  replace hv := hknot.symm.trans hv
  have e := fibreChange_injOn n (x₁ := (v, (radius : ℂ))) (x₂ := (x.1, fibreCoordinate x.2))
    (Complex.ofReal_ne_zero.2 radius_pos.ne') hw (isOpenEmbedding_standardTubeMap.injective hv)
  exact hwr (congrArg Prod.snd e).symm

/-- The fibration is injective. -/
lemma fibreMap_injOn : InjOn (fibreMap n) (ambient : Set (Circle × ℂ)) := fun x hx y hy e => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (fibreChange_injOn n
    (fibreCoordinate_spec hx.1 hx.2).1 (fibreCoordinate_spec hy.1 hy.2).1
    (isOpenEmbedding_standardTubeMap.injective e))
  exact Prod.ext h1 (fibreCoordinate_injOn hx.2 hy.2 h2)

end TwoStrandTorusKnot

end Canon

end
