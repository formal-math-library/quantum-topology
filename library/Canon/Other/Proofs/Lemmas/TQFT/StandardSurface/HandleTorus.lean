import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.OpenBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Skein.Curve.CrossingTorus
import Canon.Other.Proofs.Lemmas.Skein.Torus.BoundaryDetermined
import Canon.Other.Proofs.Lemmas.Skein.Torus.HandleTwist
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleModel
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleCut
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleRing

/-!
# The first handle of the standard surface as a punctured torus

The circle of the upper sheet round the first hole, drawn narrower than the middle of its twist,
and the curve across the hole on the negative side cross once, so they are the longitude and the
meridian of an embedded punctured torus, which keeps away from the other handles. The twist about
the hole and the inverse twist across it act on its skeins as a positive shear along the first of
the two and a negative one along the second, or the other way round. The peripheral loop of the
torus has the class of the curve over the chord: the model of the part of the surface cut off by
the chord has the same classes of longitude and meridian, and these determine it.

## Main results

* `Canon.StandardSurface.exists_handleTorus`
-/

noncomputable section

open Set Filter Function
open scoped Topology Manifold ContDiff
open Canon.Skein.Torus

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- A band is positive for the orientation for which the projection to the plane reverses the
orientations where the band turns clockwise. -/
private theorem isOrientationPreserving_of_det_neg {o' : ManifoldOrientation (𝓡 2) (Surface g)}
    {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e) {q₀ : ℝ × ℝ}
    (hdet : LinearMap.det (fderiv ℝ (plane ∘ e) q₀).toLinearMap < 0)
    (hπ : PreservesOrientationAt o' (-planeManifoldOrientation) plane (e q₀)) :
    IsOrientationPreserving planeManifoldOrientation o' e := by
  have h : PreservesOrientationAt planeManifoldOrientation o' e q₀ := by
    refine hπ.of_comp_left ?_ (contMDiff_plane.mdifferentiableAt (by simp))
      (he.contMDiff.mdifferentiableAt (by simp))
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ q₀).toLinearMap
      planeOrientation (-planeOrientation)
    rw [differential, mfderiv_eq_fderiv]
    exact preservesOrientation_neg_of_det_neg hdet
  exact fun q => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (he.contMDiff.of_le (by simp)) y) (fun y _ => he.bijective_mfderiv y) (mem_univ q₀)
    h (mem_univ q)

/-- The heights of the narrow ring lie below the middle strip of the ring. -/
private def narrowHeight (s : ℝ) : ℝ := -1 + Real.arctan s / Real.pi

variable (g) in
/-- The narrow ring round the first hole, started below the centre of the hole. -/
private def narrowRing : ℝ × ℝ → Surface g :=
  holeRing g 0 ∘ Prod.map (fun x => x + 1 / 4) narrowHeight

private theorem contDiff_narrowHeight : ContDiff ℝ ∞ narrowHeight :=
  contDiff_const.add (Real.contDiff_arctan.div_const _)

private theorem deriv_narrowHeight_pos (s : ℝ) : 0 < deriv narrowHeight s := by
  have h : HasDerivAt narrowHeight (1 / (1 + s ^ 2) / Real.pi) s :=
    ((Real.hasDerivAt_arctan s).div_const Real.pi).const_add (-1)
  rw [h.deriv]
  positivity

private theorem isAnnularBand_narrowRing (hg : 0 < g) : IsAnnularBand (𝓡 2) (narrowRing g) :=
  Band.isAnnularBand_comp_prod (isAnnularBand_holeRing hg) (contDiff_id.add contDiff_const)
    (fun x => by simp; ring) (fun x => by simp) contDiff_narrowHeight deriv_narrowHeight_pos

/-- The core of the narrow ring seen from above. -/
private theorem plane_narrowRing (hg : 0 < g) (x : ℝ) :
    plane (narrowRing g (x, 0)) = (3 + ringRadius (-1) * Real.sin (2 * Real.pi * x),
      -(ringRadius (-1) * Real.cos (2 * Real.pi * x))) := by
  simp only [narrowRing, comp_apply, plane_holeRing hg, Prod.map_apply, narrowHeight,
    Real.arctan_zero, zero_div, add_zero, ringPlane]
  rw [show 2 * Real.pi * (x + 1 / 4) = 2 * Real.pi * x + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  simp [holeAbscissa]

private theorem ringRadius_neg_one : ringRadius (-1) < 5 / 4 :=
  ringRadius_half.2 ▸ strictMono_ringRadius (by norm_num)

/-- The narrow ring meets the curve across the hole on the negative side. -/
private theorem exists_meet (hg : 0 < g) :
    ∃ t₀, arcCurve g false hg t₀ = narrowRing g (0, 0) := by
  set r := ringRadius (-1)
  have hr := (ringRadius_mem (-1)).1
  have hr' : r < 5 / 4 := ringRadius_neg_one
  set c := arcAbscissa 0 0 with hcdef
  have hc : c = 3 := by simp [hcdef, arcAbscissa, holeAbscissa]
  have he : holeEdge 0 c = 1 := by simp [hc, holeEdge, holeAbscissa]
  have hrim : 4 ≤ rim g c := by
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    rw [hc, rim]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  set R := arcRadius g 0 c with hRdef
  have hR : 0 < R := by rw [hRdef, arcRadius, he]; linarith
  set v := (r - arcMiddle g 0 c) / R with hv
  have hv' : -1 ≤ v ∧ v ≤ 1 := by
    rw [hv, le_div_iff₀ hR, div_le_one hR, hRdef, arcRadius, arcMiddle, he]
    constructor <;> linarith
  refine ⟨Real.arccos v / (2 * Real.pi), ?_⟩
  set t := Real.arccos v / (2 * Real.pi)
  have hψ : 2 * Real.pi * t = Real.arccos v := by simp [t]; field_simp
  have hz : 0 ≤ sign true * incl (arcCurve g false hg t) 2 := by
    show 0 ≤ sign true * incl (arcBand g 0 false (t, 0)) 2
    simp only [incl_arcBand hg, arcPoint, Matrix.cons_val, sign, if_true, one_mul]
    refine mul_nonneg (mul_nonneg hR.le ?_) (Real.sqrt_nonneg _)
    rw [hψ, Real.sin_arccos]
    exact Real.sqrt_nonneg _
  have hz' : 0 ≤ sign true * incl (narrowRing g (0, 0)) 2 := by
    simp [narrowRing, incl_holeRing hg, sign]
  rw [← lift_plane hz, ← lift_plane hz', plane_narrowRing hg]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [plane, (arcCurve_coord (s := false) hg (p := arcCurve g false hg t) ⟨t, rfl⟩).1]
    simp [holeAbscissa]
  · show incl (arcBand g 0 false (t, 0)) 1 = _
    simp only [incl_arcBand hg, arcPoint, Matrix.cons_val, arcPlane, ← hcdef, hψ]
    rw [Real.cos_arccos hv'.1 hv'.2, hv, ← hRdef]
    simp [sign]
    field_simp
    ring

/-- At a meeting point with the upper sheet the band across the hole turns clockwise seen from
above. -/
private theorem det_plane_arcBand (hg : 0 < g) {t : ℝ}
    (ht : 0 < incl (arcBand g 0 false (t, 0)) 2) :
    LinearMap.det (fderiv ℝ (plane ∘ arcBand g 0 false) (t, 0)).toLinearMap < 0 := by
  set f : ℝ × ℝ → ℝ × ℝ := fun u => (arcAbscissa 0 u.2, -(arcMiddle g 0 (arcAbscissa 0 u.2) +
    arcRadius g 0 (arcAbscissa 0 u.2) * Real.cos (2 * Real.pi * u.1))) with hf
  have hfe : plane ∘ arcBand g 0 false = f := funext fun u => by
    simp [hf, plane, incl_arcBand hg, arcPoint, arcPlane, sign]
  have hfd : DifferentiableAt ℝ f (t, 0) := by
    rw [← hfe]
    exact ((contMDiff_plane.comp (isAnnularBand_arcBand hg false).contMDiff).contDiff.differentiable
      (by simp)) _
  rw [hfe]
  set L := fderiv ℝ f (t, 0)
  set R := arcRadius g 0 (arcAbscissa 0 0)
  have hx : HasDerivAt (fun x : ℝ => f (x, 0)) (L (1, 0)) t :=
    hfd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ)))
  have hs : HasDerivAt (fun s : ℝ => f (t, s)) (L (0, 1)) 0 :=
    hfd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' (0 : ℝ)))
  have hx' : HasDerivAt (fun x : ℝ => f (x, 0))
      (0, R * Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := by
    refine HasDerivAt.prodMk (hasDerivAt_const t (arcAbscissa 0 (0 : ℝ))) ?_
    exact ((((hasDerivAt_id' t).const_mul (2 * Real.pi)).cos.const_mul R).const_add
      (arcMiddle g 0 (arcAbscissa 0 0))).neg.congr_deriv (by simp; ring)
  have hs' : (L (0, 1)).1 = 1 / Real.pi := by
    have h1 := (hasFDerivAt_fst (p := f (t, 0))).comp_hasDerivAt (0 : ℝ) hs
    refine h1.unique ?_
    exact ((((Real.hasDerivAt_arctan 0).div_const Real.pi)).const_add _).congr_deriv (by simp)
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hx.unique hx', hs']
  simp only [incl_arcBand hg, arcPoint, Matrix.cons_val] at ht
  obtain ⟨-, -, hR, hS⟩ := arcPlane_mem hg ((t, 0) : ℝ × ℝ)
  have hS' := Real.sqrt_pos.2 hS
  have hsin : 0 < Real.sin (2 * Real.pi * t) := by
    by_contra hn
    push Not at hn
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hR.le hn) hS'.le
    linarith
  positivity

/-- The two curves of the handle and the punctured torus round them. -/
private theorem exists_torus (hg : 0 < g) :
    ∃ (a b : SimpleClosedCurve (𝓡 2) (Surface g)),
      a.range = range (fun x => narrowRing g (x, 0)) ∧ b.range = (arcCurve g false hg).range ∧
      a 0 = b 0 ∧ a.IsTransverse b ∧
      (∀ s t, a s = b t → ∃ m : ℤ, s = m) ∧ ∀ s t, b s = a t → ∃ m : ℤ, s = m := by
  obtain ⟨a, ha⟩ := (isAnnularBand_narrowRing hg).exists_coreCurve
  obtain ⟨t₀, ht₀⟩ := exists_meet hg
  obtain ⟨b, hb, hbr, -⟩ := (arcCurve g false hg).exists_shift t₀
  have h0 : a 0 = b 0 := by rw [ha, hb, zero_add, ht₀]
  have hr : 0 < ringRadius (-1) := lt_trans one_pos (ringRadius_mem _).1
  have hcoord : ∀ t, (plane (b t)).1 = 3 ∧ (plane (b t)).2 < 0 := fun t => by
    obtain ⟨h1, h2⟩ := arcCurve_coord (s := false) hg (p := b t) (hbr ▸ ⟨t, rfl⟩)
    exact ⟨by simp [plane, h1, holeAbscissa], by simpa [plane, sign] using h2⟩
  -- a meeting point is below the centre
  have key : ∀ s t, a s = b t →
      Real.sin (2 * Real.pi * s) = 0 ∧ 0 < Real.cos (2 * Real.pi * s) := fun s t h => by
    have hp := plane_narrowRing hg s
    rw [← ha, h] at hp
    obtain ⟨h1, h2⟩ := hcoord t
    rw [hp] at h1 h2
    simp only [add_eq_left, mul_eq_zero, hr.ne', false_or] at h1
    refine ⟨h1, pos_of_mul_pos_right (a := ringRadius (-1)) ?_ hr.le⟩
    simpa using h2
  have h1 : ∀ s t, a s = b t → ∃ m : ℤ, s = m := fun s t h => by
    obtain ⟨hs, hc⟩ := key s t h
    have hc1 : Real.cos (2 * Real.pi * s) = 1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 hs with h | h
      · exact h
      · linarith
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hc1
    exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination -hm)⟩
  refine ⟨a, b, congrArg range (funext ha), hbr, h0, ?_, h1, fun s t h => ?_⟩
  · rw [SimpleClosedCurve.isTransverse_iff_linearIndependent finrank_euclideanSpace_fin]
    intro s t h
    refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
    set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) plane (a s)
    have hvel : ∀ (c : SimpleClosedCurve (𝓡 2) (Surface g)) (u : ℝ) (x : ℝ),
        HasDerivAt (fun r => (plane (c r)).1) x u →
        ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) plane (c u) (c.velocity u) : ℝ × ℝ)).1 = x := by
      intro c u x hx
      have hd : DifferentiableAt ℝ (plane ∘ c.toFun) u :=
        (contMDiff_plane.comp c.contMDiff_toFun).contDiff.differentiable (by simp) u
      have hcomp := mfderiv_comp u (contMDiff_plane.mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g)) (c u))
          (c.contMDiff_toFun.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hcomp
      have h2 := (hasFDerivAt_fst (p := plane (c u))).comp_hasDerivAt u hd.hasFDerivAt.hasDerivAt
      rw [hx.unique h2, hcomp]
      rfl
    have hsa : HasDerivAt (fun r => (plane (a r)).1)
        (ringRadius (-1) * (Real.cos (2 * Real.pi * s) * (2 * Real.pi))) s := by
      simp only [ha, plane_narrowRing hg]
      exact ((((hasDerivAt_id' s).const_mul (2 * Real.pi)).sin.const_mul _).const_add 3).congr_deriv
        (by simp)
    have hsb : HasDerivAt (fun r => (plane (b r)).1) 0 t :=
      (hasDerivAt_const t (3 : ℝ)).congr_of_eventuallyEq (.of_forall fun r => (hcoord r).1)
    have e1 : (D (a.velocity s)).1 = _ := hvel a s _ hsa
    have e2 : (D (b.velocity t)).1 = 0 := by
      have := hvel b t _ hsb
      rwa [← h] at this
    have hDpq := congrArg (fun v => (D v).1) hpq
    simp only [map_add, map_smul, map_zero, Prod.fst_add, Prod.smul_fst, smul_eq_mul, e1, e2,
      mul_zero, add_zero, Prod.fst_zero] at hDpq
    have hp0 : p = 0 := by
      have := (key s t h).2
      have hne : ringRadius (-1) * (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) ≠ 0 := by
        positivity
      exact (mul_eq_zero.1 hDpq).resolve_right hne
    rw [hp0, zero_smul, zero_add] at hpq
    exact ⟨hp0, (smul_eq_zero.1 hpq).resolve_right (b.immersion t)⟩
  · obtain ⟨m, rfl⟩ := h1 t s h.symm
    obtain ⟨n, hn⟩ := b.injective_mod 0 s (by
      rw [h, ← h0]
      simpa using (a.periodic.int_mul m 0).symm)
    exact ⟨n, by simpa using hn⟩

/-- The twists of the other handles fix the points left of abscissa `17/4`. -/
private theorem twists_eq_self {j : ℕ} (hj : j < g) (h0 : 0 < j) (n : ℤ) {p : Surface g}
    (hp : incl p 0 < 17 / 4) :
    twist g j.lt_succ_self hj n p = p ∧ arcTwist g false hj n p = p := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast h0
  refine ⟨twistMap_eq_self j.lt_succ_self n (Or.inr (Or.inr ?_)),
    arcTwist_eq_self hj n (Or.inr ?_)⟩
  · simp only [outerRadius, sqDist, centreBetween, plane]
    push_cast
    nlinarith [sq_nonneg (incl p 1)]
  · simp only [holeAbscissa]
    rw [abs_of_nonpos (by linarith)]
    linarith

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The first handle of the standard surface is an embedded punctured torus left of the other
handles. The twist about the first hole fixes the skein of its longitude and carries that of its
meridian to that of the diagonal, and the inverse twist across the hole fixes the meridian and
carries the longitude to the diagonal, or these hold with the two exchanged. At an odd root of
unity with `A² - A⁻²` a unit, the peripheral loop has the class of the curve over the chord. -/
theorem exists_handleTorus (hg : 0 < g) :
    ∃ (ι : punctured → Surface g) (hι : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ι)
      (hi : Injective ι)
      (ho : IsOrientationPreserving puncturedOrientation (StandardCollar.orientation g) ι),
      (∀ z, incl (ι z) 0 < 17 / 4 ∧ incl (ι z) 1 < 2) ∧
      (∀ j (hj : j < g), 0 < j → ∀ n z,
        twist g j.lt_succ_self hj n (ι z) = ι z ∧ arcTwist g false hj n (ι z) = ι z) ∧
      let E := SkeinAlgebra.inducedMap R A hι hi ho
      let T := SkeinAlgebra.inducedMap R A (twist g Nat.one_pos hg 1).contMDiff
        (twist g Nat.one_pos hg 1).injective
        (isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation g) _
          (twist_eventuallyEq_id Nat.one_pos hg 1))
      let U := SkeinAlgebra.inducedMap R A (arcTwist g false hg (-1)).contMDiff
        (arcTwist g false hg (-1)).injective
        (isOrientationPreserving_arcTwist (StandardCollar.orientation g) hg (-1))
      let c := SkeinAlgebra.mk (StandardCollar.orientation g) R A (arcCurve g false hg).flatLift
      (∀ N : ℕ, Odd N → (-A) ^ N = 1 → IsUnit ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) →
          E (puncturedClass A boundaryLoop) =
            SkeinAlgebra.mk (StandardCollar.orientation g) R A (chordCurve g hg).flatLift) ∧
      ((T (E (puncturedClass A x₁)) = E (puncturedClass A x₁) ∧
          T (E (puncturedClass A x₂)) = E (puncturedClass A x₃) ∧
          U (E (puncturedClass A x₁)) = E (puncturedClass A x₃) ∧
          U (E (puncturedClass A x₂)) = E (puncturedClass A x₂) ∧
          E (puncturedClass A x₂) = c) ∨
        (T (E (puncturedClass A x₂)) = E (puncturedClass A x₂) ∧
          T (E (puncturedClass A x₁)) = E (puncturedClass A x₃) ∧
          U (E (puncturedClass A x₂)) = E (puncturedClass A x₃) ∧
          U (E (puncturedClass A x₁)) = E (puncturedClass A x₁) ∧
          E (puncturedClass A x₁) = c)) := by
  set o := StandardCollar.orientation g
  obtain ⟨a, b, har, hbr, h0, ht, h1, h1'⟩ := exists_torus hg
  have he := isAnnularBand_narrowRing hg
  have hf := isAnnularBand_arcBand (g := g) (k := 0) hg false
  -- the orientation of the projection at the crossing
  set p := narrowRing g (0, 0)
  obtain ⟨t₀, ht₀⟩ := exists_meet hg
  have hdr : ∀ q, LinearMap.det (fderiv ℝ (plane ∘ holeRing g 0) q).toLinearMap < 0 := fun q => by
    rw [show plane ∘ holeRing g 0 = ringPlane 0 from funext (plane_holeRing hg)]
    exact det_fderiv_ringPlane 0 q
  have hde : LinearMap.det (fderiv ℝ (plane ∘ narrowRing g) 0).toLinearMap < 0 := by
    have hu : HasFDerivAt (Prod.map (fun x : ℝ => x + 1 / 4) narrowHeight)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (deriv narrowHeight 0 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0 : ℝ × ℝ) :=
      HasFDerivAt.prodMk (hasFDerivAt_fst.add_const (1 / 4))
        ((show HasDerivAt narrowHeight (deriv narrowHeight 0) ((0 : ℝ × ℝ).2) from
          ((contDiff_narrowHeight.differentiable (by simp)) 0).hasDerivAt).comp_hasFDerivAt
            (0 : ℝ × ℝ) hasFDerivAt_snd)
    have hd : DifferentiableAt ℝ (plane ∘ holeRing g 0)
        (Prod.map (fun x : ℝ => x + 1 / 4) narrowHeight 0) :=
      (contMDiff_plane.comp (isAnnularBand_holeRing hg).contMDiff).contDiff.differentiable
        (by simp) _
    rw [show plane ∘ narrowRing g = (plane ∘ holeRing g 0) ∘
      Prod.map (fun x => x + 1 / 4) narrowHeight from rfl, (hd.hasFDerivAt.comp 0 hu).fderiv,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_neg_of_neg_of_pos (hdr _) ?_
    rw [det_of_apply_fst (a := 1) (by simp)]
    simpa using deriv_narrowHeight_pos 0
  have hp0 : narrowRing g 0 = p := rfl
  have hp1 : arcBand g 0 false (t₀, 0) = p := ht₀
  have hdf := det_plane_arcBand hg (t := t₀) (by
    rw [hp1]
    simp [p, narrowRing, incl_holeRing hg, profile_ringPlane_pos hg])
  have hπb : Bijective (differential (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g)) p) := by
    have hc := differential_comp (f := narrowRing g) (g := plane) (x := (0 : ℝ × ℝ))
      (contMDiff_plane.mdifferentiableAt (by simp)) (he.contMDiff.mdifferentiableAt (by simp))
    have hb : Bijective (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (plane ∘ narrowRing g) 0) := by
      rw [differential, mfderiv_eq_fderiv]
      exact (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hde.ne.isUnit)
    rw [hc, ContinuousLinearMap.coe_comp] at hb
    exact (Bijective.of_comp_iff _ (he.bijective_mfderiv 0)).1 hb
  -- an embedding, pushed left of the other handles
  have emb : ∀ a b : SimpleClosedCurve (𝓡 2) (Surface g), a 0 = b 0 → a.IsTransverse b →
      (∀ s t, a s = b t → ∃ m : ℤ, s = m) →
      (∀ q ∈ a.range ∪ b.range, incl q 0 < 17 / 4 ∧ incl q 1 < 2) →
      ∃ (ι : punctured → Surface g) (_ : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ι)
        (_ : Injective ι) (_ : IsOrientationPreserving puncturedOrientation o ι),
        (∀ z, incl (ι z) 0 < 17 / 4 ∧ incl (ι z) 1 < 2) ∧
        ι '' x₁.range = a.range ∧ ι '' x₂.range = b.range := by
    intro a b h0 ht h1 hleft
    obtain ⟨Φ, hΦ, hΦi, hΦo, hx₁, hx₂⟩ := exists_embedding_of_transverse o h0 ht h1
    have hx₂' : ∀ t, Φ (x₂ t) ∈ b.range := fun t => hx₂.elim (fun h => h t ▸ ⟨t, rfl⟩)
      fun h => h t ▸ ⟨-t, rfl⟩
    set W := Φ ⁻¹' {q : Surface g | incl q 0 < 17 / 4 ∧ incl q 1 < 2}
    have hax : ∀ z ∈ Skein.Plumbing.axes, ∃ t, z = x₁ t ∨ z = x₂ t := fun z hz => by
      rcases hz with h | h
      · refine ⟨Complex.arg (z : Torus).2 / (2 * Real.pi), Or.inr (Subtype.ext (Prod.ext ?_ ?_))⟩
        · simp [coe_x₂, angleMap, h]
        · rw [coe_x₂, mul_div_cancel₀ _ Real.two_pi_pos.ne']
          simp [angleMap, Circle.exp_arg]
      · refine ⟨Complex.arg (z : Torus).1 / (2 * Real.pi), Or.inl (Subtype.ext (Prod.ext ?_ ?_))⟩
        · rw [coe_x₁, mul_div_cancel₀ _ Real.two_pi_pos.ne']
          simp [angleMap, Circle.exp_arg]
        · simp [coe_x₁, angleMap, h]
    have hW : IsOpen W := by
      refine IsOpen.preimage hΦ.continuous ?_
      exact (isOpen_lt (continuous_incl_apply 0) continuous_const).inter
        (isOpen_lt (continuous_incl_apply 1) continuous_const)
    obtain ⟨P, hP⟩ := Skein.Plumbing.exists_push_into hW fun z hz => by
      obtain ⟨t, rfl | rfl⟩ := hax z hz
      · exact hleft _ (Or.inl (hx₁ t ▸ ⟨t, rfl⟩))
      · exact hleft _ (Or.inr (hx₂' t))
    have hfix : ∀ z ∈ Skein.Plumbing.axes, P.onPunctured 1 z = z := fun z hz => Subtype.ext <|
      P.onTorus_of_notMem (fun h => (Skein.Plumbing.mem_range_squareChart.1 h).elim
        fun h1 h2 => hz.elim h1 h2) 1
    have hPs := P.contMDiff_onPunctured_time 1
    refine ⟨Φ ∘ P.onPunctured 1, hΦ.comp hPs, hΦi.comp (P.onPunctured_injective 1),
      hΦo.comp (P.isOrientationPreserving_onPunctured 1) (hΦ.mdifferentiable (by simp))
        (hPs.mdifferentiable (by simp)), hP, ?_, ?_⟩
    · rw [SimpleClosedCurve.range, ← range_comp]
      refine congrArg range (funext fun t => ?_)
      simp only [comp_apply]
      rw [hfix _ (Or.inr (by simp [coe_x₁, angleMap])), hx₁]
    · rw [SimpleClosedCurve.range, ← range_comp]
      have h : ∀ t, (Φ ∘ P.onPunctured 1) (x₂ t) = Φ (x₂ t) := fun t => by
        simp only [comp_apply]
        rw [hfix _ (Or.inl (by simp [coe_x₂, angleMap]))]
      rw [show (Φ ∘ P.onPunctured 1) ∘ x₂.toFun = fun t => Φ (x₂ t) from funext h]
      rcases hx₂ with h | h
      · exact congrArg range (funext h)
      · rw [funext h]
        exact (Equiv.neg ℝ).surjective.range_comp b.toFun
  have hleft : ∀ q ∈ a.range ∪ b.range, incl q 0 < 17 / 4 ∧ incl q 1 < 2 := by
    rintro q (hq | hq)
    · rw [har] at hq
      obtain ⟨x, rfl⟩ := hq
      have h := plane_narrowRing hg x
      simp only [plane, Prod.mk.injEq] at h
      rw [h.1, h.2]
      have hr := ringRadius_neg_one
      have hr0 := (ringRadius_mem (-1)).1
      constructor <;> nlinarith [Real.sin_le_one (2 * Real.pi * x),
        Real.neg_one_le_cos (2 * Real.pi * x)]
    · rw [hbr] at hq
      obtain ⟨h2, h3⟩ := arcCurve_coord (s := false) hg hq
      simp [sign] at h3
      exact ⟨by rw [h2]; simp [holeAbscissa]; norm_num, by linarith⟩
  -- the twist about the hole is that along the narrow ring
  have hT : ∀ (n : ℤ) (x : SkeinAlgebra o R A),
      SkeinAlgebra.inducedMap R A (twist g Nat.one_pos hg n).contMDiff
        (twist g Nat.one_pos hg n).injective (isOrientationPreserving_of_eventuallyEq_id o _
          (twist_eventuallyEq_id Nat.one_pos hg n)) x =
      SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he n)
        (Band.twistHomeomorph he n).injective (Band.isOrientationPreserving_twist o he n) x := by
    intro n x
    refine (inducedMap_twist_eq_holeRing hg n o A x).trans ?_
    exact congrArg (fun φ => QuantumRep.skeinAction o R A φ x)
      (Band.twistClass_comp_prod (o := o) (isAnnularBand_holeRing hg)
        (contDiff_id.add contDiff_const) (fun x => by simp; ring) (fun x => by simp)
        contDiff_narrowHeight deriv_narrowHeight_pos he n)
  have hcl : ∀ (ι : punctured → Surface g) (hι : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ι)
      (hi : Injective ι) (ho : IsOrientationPreserving puncturedOrientation o ι)
      (x : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured),
      ι '' x.range = (arcCurve g false hg).range →
      SkeinAlgebra.inducedMap R A hι hi ho (puncturedClass A x) =
        SkeinAlgebra.mk o R A (arcCurve g false hg).flatLift :=
    fun ι hι hi ho x h => SkeinAlgebra.map_mk_flatLift_of_range_eq A hι hi ho x _ h
  have hslope : slopeClass A (isCoprime_one_right (x := (1 : ℤ))) = puncturedClass A x₃ :=
    (puncturedClass_x₃ A).symm
  have hslope' : slopeClass A (isCoprime_one_left (x := -(-1 : ℤ))) = puncturedClass A x₃ :=
    (slopeClass_congr A _ _ rfl (neg_neg 1)).trans (puncturedClass_x₃ A).symm
  have he' := Band.isAnnularBand_exchange_sides he
  have hf' := Band.isAnnularBand_exchange_sides hf
  -- twists along the flipped bands
  have hflip : ∀ {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e)
      (he' : IsAnnularBand (𝓡 2) fun q => e (q.1, -q.2)) (n : ℤ),
      Band.twist (fun q => e (q.1, -q.2)) n = Band.twist e (-n) → ∀ x : SkeinAlgebra o R A,
      SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he (-n))
        (Band.twistHomeomorph he (-n)).injective (Band.isOrientationPreserving_twist o he (-n)) x =
      SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he' n)
        (Band.twistHomeomorph he' n).injective (Band.isOrientationPreserving_twist o he' n) x :=
    fun he he' n h x => by congr 1; simp [h]
  -- the longitude is the circle of the model
  have har' : a.range = range fun x => holeRing g 0 (x, -1) := by
    rw [har, show (fun x => narrowRing g (x, 0)) =
        (fun x => holeRing g 0 (x, -1)) ∘ (fun x : ℝ => x + 1 / 4) from funext fun x => by
      simp [narrowRing, narrowHeight]]
    exact (Equiv.addRight (1 / 4 : ℝ)).surjective.range_comp fun x => holeRing g 0 (x, -1)
  rcases preservesOrientationAt_or_neg (o := o) (o' := planeManifoldOrientation) hπb with hπ | hπ
  · -- the projection preserves the orientation: the two bands turn backwards
    have hπ' : PreservesOrientationAt (-o) (-planeManifoldOrientation) (plane (g := g)) p :=
      preservesOrientationAt_neg_neg_iff.2 hπ
    have hpe := he.isOrientationPreserving_exchange_sides (isOrientationPreserving_of_det_neg he hde (hp0 ▸ hπ'))
    have hpf := hf.isOrientationPreserving_exchange_sides (isOrientationPreserving_of_det_neg hf hdf (hp1 ▸ hπ'))
    obtain ⟨ι, hι, hi, ho, hr, hi₁, hi₂⟩ := emb b a h0.symm (fun s t h => by
      rw [pair_comm]; exact ht t s h.symm) h1' (by rwa [union_comm])
    obtain ⟨hU₁, hU₂⟩ := inducedMap_twist A hι hi ho hf' hpf
      (by rw [hi₁, hbr]; simp [SimpleClosedCurve.range, arcCurve]) 1
    obtain ⟨hT₁, hT₂⟩ := inducedMap_twist_meridian A hι hi ho he' hpe
      (by rw [hi₂, har]; simp) (-1)
    refine ⟨ι, hι, hi, ho, hr, fun j hj h n z => twists_eq_self hj h n (hr z).1,
      fun N hN hA hu => ?_, Or.inr ?_⟩
    · obtain ⟨Φ, hΦ, hΦi, hΦo, e₁, e₂, e₃⟩ := exists_handleModel A hg hN hA
      refine (map_boundaryLoop_eq_of_swap _ _ hu
        ((hcl ι hι hi ho x₁ (hi₁.trans hbr)).trans e₂.symm) ?_).trans e₃
      exact (SkeinAlgebra.map_mk_flatLift_of_range_eq A hι hi ho x₂ a hi₂).trans (e₁ a har').symm
    have hU := hflip hf hf' 1 (Band.twist_exchange_sides hf 1)
    have hT' := fun x => (hT 1 x).trans (hflip he he' (-1) (Band.twist_exchange_sides he (-1)) x)
    exact ⟨(hT' _).trans hT₁, (hT' _).trans (hT₂.trans (congrArg _ hslope')),
      (hU _).trans (hU₂.trans (congrArg _ hslope)), (hU _).trans hU₁,
      hcl ι hι hi ho x₁ (hi₁.trans hbr)⟩
  · -- the projection reverses the orientation: the two bands are positive
    have hπ' : PreservesOrientationAt o (-planeManifoldOrientation) (plane (g := g)) p := hπ
    have hpe := isOrientationPreserving_of_det_neg he hde (hp0 ▸ hπ')
    have hpf := isOrientationPreserving_of_det_neg hf hdf (hp1 ▸ hπ')
    obtain ⟨ι, hι, hi, ho, hr, hi₁, hi₂⟩ := emb a b h0 ht h1 hleft
    obtain ⟨hT₁, hT₂⟩ := inducedMap_twist A hι hi ho he hpe (by rw [hi₁, har]) 1
    obtain ⟨hU₁, hU₂⟩ := inducedMap_twist_meridian A hι hi ho hf hpf
      (by rw [hi₂, hbr]; rfl) (-1)
    refine ⟨ι, hι, hi, ho, hr, fun j hj h n z => twists_eq_self hj h n (hr z).1,
      fun N hN hA hu => ?_, Or.inl ?_⟩
    · obtain ⟨Φ, hΦ, hΦi, hΦo, e₁, e₂, e₃⟩ := exists_handleModel A hg hN hA
      refine (map_boundaryLoop_eq _ _ hu ?_
        ((hcl ι hι hi ho x₂ (hi₂.trans hbr)).trans e₂.symm)).trans e₃
      exact (SkeinAlgebra.map_mk_flatLift_of_range_eq A hι hi ho x₁ a hi₁).trans (e₁ a har').symm
    exact ⟨(hT 1 _).trans hT₁, (hT 1 _).trans (hT₂.trans (congrArg _ hslope)),
      hU₂.trans (congrArg _ hslope'), hU₁, hcl ι hι hi ho x₂ (hi₂.trans hbr)⟩

end Canon.StandardSurface

end
