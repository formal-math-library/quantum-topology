import Canon.Lemmas.TangleGeneral.PlaneShear
import Canon.TangleGeneral.Labels.Proofs.PlaneSides.Tracks

/-!
# The band as tilted upright planes

For a unit vector `u` the planes of height one half are the upright planes tilted along a unit
vector `z` of their orthogonal complement, by the shear `x ↦ x + ⟪z, x⟫ u`; the vector is read
back as `u - 2 P u`.  Tilting the paths by shears that run back to the identity makes the starts
of height one half the upright starts with such a vector.

## Main definitions

* `TangleGeneral.PlaneSides.tiltPlane`: a plane pushed along a shear.
* `TangleGeneral.PlaneSides.tiltPath`: a path tilted, running back to its end.
* `TangleGeneral.PlaneSides.bandStartsHomeo`: the band starts as tilted upright starts.

## Main results

* `TangleGeneral.PlaneSides.two_smul_tiltPlane_apply`: the height of a tilted upright plane.
-/

open HigherTangle ContinuousLinearMap unitInterval

noncomputable section

namespace TangleGeneral.PlaneSides

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {u : E}

/-- The vectors along which planes are tilted. -/
abbrev TiltVector (u : E) : Type :=
  {z : E // inner ℝ z u = 0}

/-- The map whose multiples added to the identity are the shears along a vector. -/
def tilt (z : TiltVector u) : E →L[ℝ] E :=
  (innerSL ℝ z.1).smulRight u

omit [FiniteDimensional ℝ E] in
/-- It has square zero. -/
theorem tilt_mul_self (z : TiltVector u) : tilt z * tilt z = 0 := by
  ext v
  simp [tilt, z.2]

omit [FiniteDimensional ℝ E] in
/-- The shears are injective on every subspace. -/
theorem eq_zero_of_shear (z : TiltVector u) (t : ℝ) {K : E →L[ℝ] E} (v : E) (_ : K v = 0)
    (h : (1 + t • tilt z) v = 0) : v = 0 :=
  injective_shear (tilt_mul_self z) t (h.trans (map_zero _).symm)

/-- **Planes pushed along the shears.** -/
def tiltPlane (u : E) : C((TiltVector u × ℝ) × RealGrassmannian d E, RealGrassmannian d E) :=
  ⟨fun w => pushPlane (1 + w.1.2 • tilt w.1.1) w.2 (eq_zero_of_shear w.1.1 w.1.2),
    continuous_pushPlane (L := fun w : (TiltVector u × ℝ) × RealGrassmannian d E =>
        1 + w.1.2 • tilt w.1.1) (P := fun w => w.2)
      (continuous_const.add ((continuous_snd.comp continuous_fst).smul
        (((smulRightL ℝ E E).continuous.comp (((innerSL ℝ (E := E)).continuous.comp
          continuous_subtype_val).comp (continuous_fst.comp continuous_fst))).clm_apply
            (continuous_const (y := u))))) continuous_snd
      fun w => eq_zero_of_shear w.1.1 w.1.2⟩

/-- No tilt keeps a plane. -/
theorem tiltPlane_zero (z : TiltVector u) (P : RealGrassmannian d E) :
    tiltPlane u ((z, 0), P) = P :=
  pushPlane_of_fixed P (eq_zero_of_shear z 0) fun v _ => by simp

/-- Opposite tilts cancel. -/
theorem tiltPlane_tiltPlane (z : TiltVector u) (t : ℝ) (P : RealGrassmannian d E) :
    tiltPlane u ((z, t), tiltPlane u ((z, -t), P)) = P := by
  have hmul := shear_mul_shear_neg (tilt_mul_self z) t
  exact (pushPlane_pushPlane P (eq_zero_of_shear z (-t)) (injective_shear (tilt_mul_self z) t)
    fun v _ hv => (DFunLike.congr_fun hmul v).symm.trans hv).trans
      (pushPlane_of_fixed P _ fun v _ => DFunLike.congr_fun hmul v)

/-- The sheared orthogonal complement is orthogonal to the tilted plane. -/
theorem tiltPlane_apply_shear (z : TiltVector u) (t : ℝ) {P : RealGrassmannian d E} {v : E}
    (hv : P.1 v = 0) : (tiltPlane u ((z, t), P)).1 (v + (t * inner ℝ z.1 v) • u) = 0 := by
  have h := DFunLike.congr_fun (one_sub_pushProj_mul (L := 1 + t • tilt z) P.2.1
    (eq_zero_of_shear z t)) v
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, hv, sub_zero, sub_eq_self] at h
  simpa [tiltPlane, pushPlane, tilt, smul_smul] using h

/-- A vector orthogonal to the sheared orthogonal complement lies in the tilted plane. -/
theorem tiltPlane_apply_eq_self (z : TiltVector u) (t : ℝ) {P : RealGrassmannian d E} {y : E}
    (h : ∀ x, P.1 x = 0 → inner ℝ y (x + (t * inner ℝ z.1 x) • u) = 0) :
    (tiltPlane u ((z, t), P)).1 y = y := by
  have hy : y ∈ (tiltPlane u ((z, t), P)).toSubmodule := by
    rw [show (tiltPlane u ((z, t), P)).toSubmodule =
      (P.toSubmoduleᗮ.map (1 + t • tilt z).toLinearMap)ᗮ from
        toSubmodule_pushPlane P (eq_zero_of_shear z t),
      Submodule.mem_orthogonal]
    rintro _ ⟨x, hx, rfl⟩
    have hP : P.1 x = 0 := by
      have h0 := (Submodule.mem_orthogonal _ _).1 hx (P.1 x) ⟨x, rfl⟩
      rwa [inner_apply_self P.2.1, sq_eq_zero_iff, norm_eq_zero] at h0
    rw [real_inner_comm]
    simpa [tilt, smul_smul] using h x hP
  obtain ⟨w, rfl⟩ := hy
  exact DFunLike.congr_fun (tiltPlane u ((z, t), P)).2.1.isIdempotentElem.eq w

/-- Vectors orthogonal to an upright plane are orthogonal to the vector. -/
theorem inner_eq_zero_of_upright {L : RealGrassmannian d E} (hL : L ∈ upright u) {x : E}
    (hx : L.1 x = 0) : inner ℝ x u = 0 := by
  rw [← show L.1 u = u from hL, ← starProjection_inner_left L.2.1, hx, inner_zero_left]

/-- **An upright plane tilted along a unit vector of its complement has height one half.** -/
theorem two_smul_tiltPlane_apply (hn : ‖u‖ = 1) {L : RealGrassmannian d E} (hL : L ∈ upright u)
    (z : TiltVector u) (hz : ‖z.1‖ = 1) (hLz : L.1 z.1 = 0) :
    (2 : ℝ) • (tiltPlane u ((z, 1), L)).1 u = u - z.1 := by
  have h₁ : (tiltPlane u ((z, 1), L)).1 (z.1 + u) = 0 := by
    simpa [real_inner_self_eq_norm_sq, hz] using tiltPlane_apply_shear z 1 hLz
  have h₂ : (tiltPlane u ((z, 1), L)).1 (u - z.1) = u - z.1 :=
    tiltPlane_apply_eq_self z 1 fun x hx => by
      have hxu : inner ℝ u x = 0 := by rw [real_inner_comm, inner_eq_zero_of_upright hL hx]
      simp [inner_sub_left, inner_add_right, inner_smul_right, hxu, z.2, hn]
  rw [map_add] at h₁
  rw [map_sub] at h₂
  rw [two_smul]
  linear_combination (norm := module) h₂ + h₁

/-- The tilted upright plane is in the band. -/
theorem tiltPlane_mem_band (hn : ‖u‖ = 1) {L : RealGrassmannian d E} (hL : L ∈ upright u)
    (z : TiltVector u) (hz : ‖z.1‖ = 1) (hLz : L.1 z.1 = 0) :
    tiltPlane u ((z, 1), L) ∈ band u := by
  have h := congrArg (fun v => inner ℝ v u) (two_smul_tiltPlane_apply hn hL z hz hLz)
  simp only [inner_smul_left, inner_sub_left, z.2, real_inner_self_eq_norm_sq, hn] at h
  change inner ℝ ((tiltPlane u ((z, 1), L)).1 u) u = 1 / 2
  simp at h
  linarith

/-- The vector of a plane of height one half. -/
def bandVector (hn : ‖u‖ = 1) (Q : band (d := d) u) : TiltVector u :=
  ⟨u - (2 : ℝ) • Q.1.1 u, by
    have h : inner ℝ (Q.1.1 u) u = 1 / 2 := Q.2
    simp [inner_sub_left, inner_smul_left, hn, h]⟩

/-- It is a unit vector. -/
theorem norm_bandVector (hn : ‖u‖ = 1) (Q : band (d := d) u) : ‖(bandVector hn Q).1‖ = 1 := by
  have h : inner ℝ (Q.1.1 u) u = 1 / 2 := Q.2
  have hq : ‖Q.1.1 u‖ ^ 2 = 1 / 2 := (inner_apply_self Q.1.2.1 u).symm.trans h
  have e : ‖(bandVector hn Q).1‖ ^ 2 = 1 ^ 2 := by
    change ‖u - (2 : ℝ) • Q.1.1 u‖ ^ 2 = _
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, h, norm_smul, mul_pow, hq, hn]
    norm_num
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 e

/-- Untilting a plane of height one half makes it upright, orthogonal to its vector. -/
theorem tiltPlane_bandVector (hn : ‖u‖ = 1) (Q : band (d := d) u) :
    tiltPlane u ((bandVector hn Q, -1), Q.1) ∈ upright u ∧
      (tiltPlane u ((bandVector hn Q, -1), Q.1)).1 (bandVector hn Q).1 = 0 := by
  set z := bandVector hn Q
  constructor
  · refine tiltPlane_apply_eq_self z (-1) fun x hx => ?_
    have h₁ : inner ℝ (Q.1.1 u) x = 0 := by
      rw [starProjection_inner_left Q.1.2.1, hx, inner_zero_right]
    simp [z, bandVector, inner_add_right, inner_smul_right, inner_sub_left, inner_smul_left, h₁,
      hn]
  · have hk : Q.1.1 (z.1 + u) = 0 := by
      have e : Q.1.1 (Q.1.1 u) = Q.1.1 u := starProjection_apply_apply Q.1.2.1 u
      simp [z, bandVector, e]
      module
    have h := tiltPlane_apply_shear z (-1) hk
    rw [inner_add_right, real_inner_self_eq_norm_sq, norm_bandVector hn Q, z.2] at h
    simpa using h

variable {B : RealGrassmannian d E}

/-- The planes of a path tilted. -/
def tiltCurve (u : E) (B : RealGrassmannian d E) :
    C((TiltVector u × ℝ) × PathsTo B, C(I, RealGrassmannian d E)) :=
  ((tiltPlane u).comp (⟨fun q => ((q.1.1.1, q.1.1.2 * (1 - (q.2 : ℝ))), q.1.2.1 q.2), by fun_prop⟩ :
    C(((TiltVector u × ℝ) × PathsTo B) × I,
      (TiltVector u × ℝ) × RealGrassmannian d E))).curry

/-- The tilted path ends where the path does. -/
theorem tiltCurve_one (p : (TiltVector u × ℝ) × PathsTo B) : tiltCurve u B p 1 = B := by
  change tiltPlane u ((p.1.1, p.1.2 * (1 - ((1 : I) : ℝ))), p.2.1 1) = B
  rw [Set.Icc.coe_one, sub_self, mul_zero, tiltPlane_zero]
  exact p.2.2

/-- **A path tilted**: by the whole shear at its start, running back to none at its end. -/
def tiltPath (u : E) (B : RealGrassmannian d E) :
    C((TiltVector u × ℝ) × PathsTo B, PathsTo B) :=
  ⟨fun p => ⟨tiltCurve u B p, tiltCurve_one p⟩, (tiltCurve u B).continuous.subtype_mk _⟩

/-- The start of a tilted path. -/
theorem start_tiltPath (p : (TiltVector u × ℝ) × PathsTo B) :
    (tiltPath u B p).start = tiltPlane u (p.1, p.2.start) := by
  change tiltPlane u ((p.1.1, p.1.2 * (1 - ((0 : I) : ℝ))), _) = _
  rw [Set.Icc.coe_zero, sub_zero, mul_one]
  rfl

/-- Opposite tilts of a path cancel. -/
theorem tiltPath_tiltPath (z : TiltVector u) (s : ℝ) (γ : PathsTo B) :
    tiltPath u B ((z, s), tiltPath u B ((z, -s), γ)) = γ :=
  Subtype.ext <| ContinuousMap.ext fun t => by
    change tiltPlane u ((z, s * (1 - (t : ℝ))), tiltPlane u ((z, -s * (1 - (t : ℝ))), γ.1 t)) = _
    rw [neg_mul, tiltPlane_tiltPlane]

/-- An upright start with a unit vector orthogonal to its plane. -/
abbrev TiltedStarts (u : E) (B : RealGrassmannian d E) : Type :=
  {p : PathsTo.StartsAt B (upright u) × E // ‖p.2‖ = 1 ∧ p.1.1.start.1 p.2 = 0}

/-- The vector of a tilted start. -/
abbrev TiltedStarts.vector (p : TiltedStarts u B) : TiltVector u :=
  ⟨p.1.2, inner_eq_zero_of_upright p.1.1.2 p.2.2⟩

/-- **The starts of height one half are the tilted upright starts.** -/
def bandStartsHomeo (hn : ‖u‖ = 1) (B : RealGrassmannian d E) :
    TiltedStarts u B ≃ₜ PathsTo.StartsAt B (band u) where
  toFun p := ⟨tiltPath u B ((p.vector, 1), p.1.1.1), by
    rw [start_tiltPath]
    exact tiltPlane_mem_band hn p.1.1.2 _ p.2.1 p.2.2⟩
  invFun γ := ⟨(⟨tiltPath u B ((bandVector hn ⟨_, γ.2⟩, -1), γ.1), by
      rw [start_tiltPath]
      exact (tiltPlane_bandVector hn ⟨_, γ.2⟩).1⟩, (bandVector hn ⟨_, γ.2⟩).1),
    norm_bandVector hn _, (congrArg (fun P : RealGrassmannian d E => P.1 _)
      (start_tiltPath _)).trans (tiltPlane_bandVector hn ⟨_, γ.2⟩).2⟩
  left_inv p := by
    have hmem : (tiltPath u B ((p.vector, 1), p.1.1.1)).start ∈ band u := by
      rw [start_tiltPath]
      exact tiltPlane_mem_band hn p.1.1.2 _ p.2.1 p.2.2
    have hz : bandVector hn ⟨_, hmem⟩ = p.vector := by
      refine Subtype.ext ?_
      change u - (2 : ℝ) • (tiltPath u B ((p.vector, 1), p.1.1.1)).start.1 u = p.1.2
      rw [start_tiltPath, two_smul_tiltPlane_apply hn p.1.1.2 _ p.2.1 p.2.2, sub_sub_cancel]
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (congrArg Subtype.val hz))
    change tiltPath u B ((bandVector hn ⟨_, _⟩, -1), tiltPath u B ((p.vector, 1), p.1.1.1)) = _
    rw [hz]
    simpa using tiltPath_tiltPath p.vector (-1) p.1.1.1
  right_inv γ := Subtype.ext (tiltPath_tiltPath (bandVector hn ⟨_, γ.2⟩) 1 γ.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hz : Continuous fun γ : PathsTo.StartsAt B (band u) => bandVector hn ⟨_, γ.2⟩ :=
      (continuous_const.sub (((continuous_subtype_val.comp
        (PathsTo.continuous_start.comp continuous_subtype_val)).clm_apply
          continuous_const).const_smul (2 : ℝ))).subtype_mk _
    exact ((((tiltPath u B).continuous.comp ((hz.prodMk continuous_const).prodMk
      continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_subtype_val.comp hz)).subtype_mk _

end TangleGeneral.PlaneSides
