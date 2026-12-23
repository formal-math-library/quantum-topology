/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.RotationSymmetry
import Canon.Knot.Periodic
import Canon.Knot.Periodic.Proofs.Position
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.RotationSymmetryLift
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The rotation about the vertical axis as a symmetry of the 3-sphere

In the 3-sphere, seen as space with a point added, the rotation about the vertical axis is the
rotation in the first two coordinates of `ℝ⁴`.  It fixes the great circle through the pole, which is
the axis with the pole added and is unknotted.  A rotation invariant link becomes a periodic link.

## Main results

* `StandardForms.PeriodicCongruence.axisTurnBy_iterate_eq_iff`: the order of the rotation.
* `StandardForms.PeriodicCongruence.exists_sphereSymmetry`: the extension to the sphere, its fixed
  circle, and the symmetry of every rotation invariant link.
-/

open scoped Manifold ContDiff
open Metric Real Knot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace StandardForms.PeriodicCongruence

/-- The rotations by the multiples of `2π / p` are the iterates of the rotation of order `p`. -/
theorem axisTurnBy_iterate (p k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    (axisTurnBy p)^[k] x = rotZ (k * (2 * π / p)) x := by
  induction k with
  | zero => simp [rotZ_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, axisTurnBy_eq_rotZ, rotZ_rotZ_eq_add]
    push_cast
    ring_nf

/-- The angle `2πk / p` is not a whole turn for `0 < k < p`. -/
theorem cos_mul_ne_one {p k : ℕ} (hk : 0 < k) (hkp : k < p) :
    cos ((k : ℝ) * (2 * π / p)) ≠ 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast hk.trans hkp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) < p := by exact_mod_cast hkp
  have h1 : 0 < (k : ℝ) * (2 * π / p) := by positivity
  have h2 : (k : ℝ) * (2 * π / p) < 2 * π := by
    rw [mul_div_assoc', div_lt_iff₀ hp]
    nlinarith [pi_pos]
  intro h
  exact h1.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith) h2).1 h)

/-- The rotation of order `p` of space has exact order `p`. -/
theorem axisTurnBy_iterate_eq_iff {p : ℕ} (hp : 0 < p) :
    (axisTurnBy p)^[p] = id ∧ ∀ k, 0 < k → k < p → (axisTurnBy p)^[k] ≠ id := by
  refine ⟨funext fun x => ?_, fun k hk hkp h => ?_⟩
  · have e : (p : ℝ) * (2 * π / p) = 0 + ((1 : ℤ) : ℝ) * (2 * π) := by
      have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      push_cast
      field_simp
      ring
    rw [axisTurnBy_iterate, e, rotZ_add_int_turns, rotZ_zero]
    rfl
  · have h0 := congrArg (fun v => v 0) ((axisTurnBy_iterate p k !₂[1, 0, 0]).symm.trans
      (congrFun h _))
    exact cos_mul_ne_one hk hkp (by simpa [rotZ_apply_zero] using h0)

/-- A rotation of the plane that is no whole turn fixes only the origin. -/
theorem eq_zero_of_turn_eq {θ a b : ℝ} (h : cos θ ≠ 1) (ha : cos θ * a - sin θ * b = a)
    (hb : sin θ * a + cos θ * b = b) : a = 0 ∧ b = 0 := by
  have h0 : 0 < 1 - cos θ := sub_pos.2 (lt_of_le_of_ne (cos_le_one θ) h)
  have hs := sin_sq_add_cos_sq θ
  constructor
  · have : (1 - cos θ) * a = 0 := by
      linear_combination -(1 - cos θ) / 2 * ha + sin θ / 2 * hb - a / 2 * hs
    exact (mul_eq_zero.1 this).resolve_left h0.ne'
  · have : (1 - cos θ) * b = 0 := by
      linear_combination -sin θ / 2 * ha - (1 - cos θ) / 2 * hb - b / 2 * hs
    exact (mul_eq_zero.1 this).resolve_left h0.ne'

/-- The fixed points of the rotation of order `p ≥ 2` of space are the points of the axis. -/
theorem axisTurnBy_eq_self_iff {p : ℕ} (hp : 1 < p) (x : EuclideanSpace ℝ (Fin 3)) :
    axisTurnBy p x = x ↔ IsOnAxis x := by
  constructor
  · intro h
    refine eq_zero_of_turn_eq (θ := 2 * π / p) ?_ ?_ ?_
    · simpa using cos_mul_ne_one (k := 1) Nat.one_pos hp
    · simpa [axisTurnBy] using congrArg (fun v => v 0) h
    · simpa [axisTurnBy] using congrArg (fun v => v 1) h
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [axisTurnBy, h0, h1]

/-- The diffeomorphism of the 3-sphere that turns the first two coordinates by `θ`. -/
def sphereTurn (θ : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv (InnerProductGeometry.coordRotation (0 : Fin 4) 1 (by decide) θ)
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) _).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 3)
    (InnerProductGeometry.coordRotation (0 : Fin 4) 1 (by decide) θ).symm).of_le le_top

/-- The turn of the sphere in coordinates. -/
theorem coe_sphereTurn (θ : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereTurn θ x : EuclideanSpace ℝ (Fin 4)) = fourTurnBy θ x := by
  ext i
  show InnerProductGeometry.coordRotation (0 : Fin 4) 1 _ θ (x : EuclideanSpace ℝ (Fin 4)) i = _
  rw [InnerProductGeometry.coordRotation_apply]
  fin_cases i <;> simp [fourTurnBy]

/-- A turn of the sphere preserves its orientation: it is the square of the turn by half the
angle. -/
theorem preserves_sphereTurn (θ : ℝ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (sphereTurn θ) := by
  refine (Manifold.preserves_sphereEquiv_iff 3 _).2 ?_
  set R := InnerProductGeometry.coordRotation (0 : Fin 4) 1 (by decide) with hR
  have h : ((R θ).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      ((R (θ / 2)).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
        ((R (θ / 2)).toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    refine LinearMap.ext fun x => ?_
    show R θ x = R (θ / 2) (R (θ / 2) x)
    have hc : cos θ = cos (θ / 2) * cos (θ / 2) - sin (θ / 2) * sin (θ / 2) := by
      rw [← cos_add, add_halves]
    have hs : sin θ = sin (θ / 2) * cos (θ / 2) + cos (θ / 2) * sin (θ / 2) := by
      rw [← sin_add, add_halves]
    ext i
    simp only [hR, InnerProductGeometry.coordRotation_apply]
    fin_cases i <;> simp [hc, hs] <;> ring
  rw [h, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

/-- The turn of the sphere extends the rotation of space. -/
theorem sphereTurn_stereoInv (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    sphereTurn (2 * π / p) (stereoInv x) = stereoInv (axisTurnBy p x) :=
  Subtype.ext (by rw [coe_sphereTurn, fourTurnBy_stereoInv, axisTurnBy_eq_rotZ])

/-- The turn of the sphere fixes the pole. -/
theorem sphereTurn_spherePole (θ : ℝ) : sphereTurn θ spherePole = spherePole := by
  refine Subtype.ext ?_
  rw [coe_sphereTurn]
  ext i
  fin_cases i <;> simp [fourTurnBy, spherePole]

/-- Every point of the sphere other than the pole is a point of space. -/
theorem eq_spherePole_or_exists (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y = spherePole ∨ ∃ x, y = stereoInv x := by
  by_cases h : y = spherePole
  · exact Or.inl h
  · exact Or.inr ⟨_, (stereoInv_stereoProj_of_ne_spherePole h).symm⟩

/-- The iterates of the turn of the sphere extend those of the rotation of space. -/
theorem sphereTurn_iterate_stereoInv (p k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    (⇑(sphereTurn (2 * π / p)))^[k] (stereoInv x) = stereoInv ((axisTurnBy p)^[k] x) :=
  ((Function.Semiconj.iterate_right (fun x => (sphereTurn_stereoInv p x).symm) k) x).symm

/-- The fixed points of the turn of order `p` of the sphere are the axis with the pole added. -/
theorem fixed_sphereTurn {p : ℕ} (hp : 1 < p) :
    {y | sphereTurn (2 * π / p) y = y} =
      insert spherePole (stereoInv '' {x | IsOnAxis x}) := by
  ext y
  rcases eq_spherePole_or_exists y with rfl | ⟨x, rfl⟩
  · simp [sphereTurn_spherePole]
  · have hne : stereoInv x ≠ spherePole := fun h =>
      stereoInv_apply_three_ne_one x (by rw [h]; simp [spherePole])
    simp [sphereTurn_stereoInv, stereoInv_injective.eq_iff, axisTurnBy_eq_self_iff hp, hne]

/-- The axis with the pole added is the great circle through the pole. -/
theorem carrier_poleCircle {p : ℕ} (hp : 1 < p) :
    Link.poleCircle.carrier = {y | sphereTurn (2 * π / p) y = y} := by
  ext y
  constructor
  · intro hy
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hy
    refine Subtype.ext ?_
    rw [coe_sphereTurn, Link.coe_poleCircle_apply]
    ext a
    fin_cases a <;> simp [fourTurnBy]
  · intro hy
    have e := (coe_sphereTurn (2 * π / p) y).symm.trans (congrArg Subtype.val hy)
    obtain ⟨h0, h1⟩ := eq_zero_of_turn_eq (θ := 2 * π / p)
      (by simpa using cos_mul_ne_one (k := 1) Nat.one_pos hp)
      (by simpa [fourTurnBy] using congrArg (fun v => v 0) e)
      (by simpa [fourTurnBy] using congrArg (fun v => v 1) e)
    have hy1 : (y : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (y : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
      have := mem_sphere_zero_iff_norm.1 y.2
      have h2 := norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
      rw [this, h0, h1] at h2
      linarith
    set z : ℂ := ⟨(y : EuclideanSpace ℝ (Fin 4)) 3, (y : EuclideanSpace ℝ (Fin 4)) 2⟩ with hz
    have hz1 : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, show
        (y : EuclideanSpace ℝ (Fin 4)) 3 * (y : EuclideanSpace ℝ (Fin 4)) 3 +
          (y : EuclideanSpace ℝ (Fin 4)) 2 * (y : EuclideanSpace ℝ (Fin 4)) 2 = 1 by linarith,
        Real.sqrt_one]
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz1; simp at hz1
    refine Set.mem_iUnion.2 ⟨0, z.arg, Subtype.ext ?_⟩
    rw [Link.coe_poleCircle_apply]
    ext a
    fin_cases a <;> simp [h0, h1, Complex.sin_arg, Complex.cos_arg hz0, hz1] <;> rfl

/-- The velocity of the image in the sphere of a curve of space, as a vector of `ℝ³`. -/
theorem mfderiv_stereoInv_comp {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ}
    (hγ : DifferentiableAt ℝ γ u) :
    @Eq (EuclideanSpace ℝ (Fin 3)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => stereoInv (γ x)) u (1 : ℝ))
      (mfderiv (𝓡 3) (𝓡 3) stereoInv (γ u) (deriv γ u)) := by
  have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (I'' := 𝓡 3) (f := γ) (g := stereoInv) u
    (contMDiff_stereoInv.mdifferentiable (by simp) _)
    (mdifferentiableAt_iff_differentiableAt.2 hγ)
  rw [show (fun x => stereoInv (γ x)) = stereoInv ∘ γ from rfl, hc, mfderiv_eq_fderiv]
  rfl

/-- The differential of the chart of the sphere, at equal points and on proportional vectors. -/
theorem mfderiv_stereoInv_smul {x y v w : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hxy : x = y)
    (hv : v = r • w) :
    @Eq (EuclideanSpace ℝ (Fin 3)) (mfderiv (𝓡 3) (𝓡 3) stereoInv x v)
      (r • (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) stereoInv y w)) := by
  subst hxy hv
  exact map_smul (mfderiv (𝓡 3) (𝓡 3) stereoInv x) r w

/-- Two curves of the sphere that come from curves of space with the same point and proportional
velocities have proportional velocities. -/
theorem mfderiv_eq_smul_of_stereoInv {f g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} {t s r : ℝ} (hf : f = fun u => stereoInv (γ u))
    (hg : g = fun u => stereoInv (δ u)) (hγ : DifferentiableAt ℝ γ t)
    (hδ : DifferentiableAt ℝ δ s) (hpt : γ t = δ s) (hd : deriv γ t = r • deriv δ s) :
    @Eq (EuclideanSpace ℝ (Fin 3)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ))
      (r • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g s (1 : ℝ))) := by
  subst hf hg
  exact (mfderiv_stereoInv_comp hγ).trans
    ((mfderiv_stereoInv_smul hpt hd).trans (congrArg (r • ·) (mfderiv_stereoInv_comp hδ).symm))

/-- A rotation invariant link, seen in the 3-sphere, has the extension of the rotation as a
symmetry that keeps its orientation; the fixed circle is the axis with the pole added. -/
theorem exists_sphereSymmetry {n p : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsRotationInvariant p) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ x, h (stereoInv x) = stereoInv (axisTurnBy p x)) ∧
        {y | h y = y} = insert spherePole (stereoInv '' {x | IsOnAxis x}) ∧
        L.toSphere.IsPeriodicSymmetry p h ∧ L.toSphere.IsPreservedBy h := by
  obtain ⟨hp, hoff, hinv⟩ := hL
  have hp0 : 0 < p := by omega
  obtain ⟨hper, hmin⟩ := axisTurnBy_iterate_eq_iff hp0
  obtain ⟨h, hh⟩ : ∃ h, sphereTurn (2 * π / p) = h := ⟨_, rfl⟩
  have hinf : ∀ x, h (stereoInv x) = stereoInv (axisTurnBy p x) := fun x =>
    hh ▸ sphereTurn_stereoInv p x
  have hpole : h spherePole = spherePole := hh ▸ sphereTurn_spherePole _
  have hit : ∀ k x, (⇑h)^[k] (stereoInv x) = stereoInv ((axisTurnBy p)^[k] x) := fun k x =>
    hh ▸ sphereTurn_iterate_stereoInv p k x
  have hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h :=
    hh ▸ preserves_sphereTurn _
  have hid : (⇑h)^[p] = id := funext fun y => by
    rcases eq_spherePole_or_exists y with rfl | ⟨x, rfl⟩
    · exact Function.iterate_fixed hpole p
    · rw [hit, hper, id_eq, id_eq]
  have hmem : ∀ i t, h (L.toSphere i t) ∈ L.toSphere.carrier := fun i t => by
    obtain ⟨j, s, hs, -⟩ := hinv i t
    exact Set.mem_iUnion.2 ⟨j, s, by rw [Link.toSphere_apply, Link.toSphere_apply,
      hinf, hs]⟩
  have hmaps : Set.MapsTo h L.toSphere.carrier L.toSphere.carrier := fun y hy => by
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hy
    exact hmem i t
  have himg : h '' L.toSphere.carrier = L.toSphere.carrier := by
    refine Set.Subset.antisymm hmaps.image_subset fun y hy => ⟨(⇑h)^[p - 1] y,
      hmaps.iterate (p - 1) hy, ?_⟩
    rw [← Function.iterate_succ_apply' h, Nat.succ_eq_add_one, Nat.sub_add_cancel hp0, hid]
    rfl
  refine ⟨h, hinf, hh ▸ fixed_sphereTurn hp,
    ⟨hp0, hor, hid, fun k hk hkp he => hmin k hk hkp (funext fun x => ?_),
      ⟨Link.poleCircle, Link.poleCircle_isotopic_unknot_toSphere, hh ▸ carrier_poleCircle hp⟩,
      ⟨Diffeomorph.refl _ _ _, 1, ?_, Nat.coprime_one_left p, fun y => ?_⟩, fun y hy hfix => ?_,
      himg⟩,
    himg, fun i t j s hjs => ?_⟩
  · exact stereoInv_injective ((hit k x).symm.trans (congrFun he _))
  · have h0 : sphereTurn 0 = Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ :=
      Diffeomorph.ext fun y => Subtype.ext (by
        rw [coe_sphereTurn]; ext a; fin_cases a <;> simp [fourTurnBy])
    exact h0 ▸ preserves_sphereTurn 0
  · simp only [Diffeomorph.coe_refl, id_eq, Nat.cast_one, mul_one]
    exact hh ▸ coe_sphereTurn _ y
  · obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hy
    rw [Link.toSphere_apply, hinf] at hfix
    exact hoff i t ((axisTurnBy_eq_self_iff hp _).1 (stereoInv_injective hfix))
  · rw [Link.toSphere_apply, Link.toSphere_apply, hinf] at hjs
    obtain ⟨j', s', hs, r, hr, hd⟩ := hinv i t
    have hjs' := stereoInv_injective hjs
    obtain ⟨rfl, k, hk⟩ := L.injective (hs.symm.trans hjs')
    rw [show s' = s + k * (2 * π) by linarith,
      (Link.deriv_periodic_of_periodic (L.periodic j')).int_mul k] at hd
    refine ⟨r, hr, ?_⟩
    have hLd : ∀ i u, DifferentiableAt ℝ (L i) u := fun i u =>
      (L.contDiff i).differentiable (by simp) u
    have hrd : DifferentiableAt ℝ (fun u => axisTurnBy p (L i u)) t := by
      simp only [axisTurnBy_eq_rotZ]
      exact (rotZ _).differentiableAt.comp t (hLd i t)
    exact mfderiv_eq_smul_of_stereoInv (funext fun u => hinf _) (funext fun u => rfl) hrd
      (hLd j' s) hjs' hd

end StandardForms.PeriodicCongruence
