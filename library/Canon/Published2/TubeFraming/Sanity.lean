/-
Tests for the framing of a link given by a tubular neighbourhood.
-/
import Canon.Lemmas.FoamCategories.Kirby.FramedUnknot
import Canon.Published2.TubeFraming

/-!
# Tests for the framing given by a tubular neighbourhood

The field is the velocity of the parallels leaving the core; on the twisted tubes of the unknot it
turns around the unknot as often as the tube is twisted, and the link pushed off along it has the
linking number of the parallel of the tube.
-/

namespace Published2.TubeFramingSanity

open Knot TubeFraming FoamCat.KirbyColour.HandledUnknot
open scoped Manifold

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Property. The normal vector at a point of the core is the velocity with which the parallels
`t ↦ T i (t, r)` leave it as `r` grows from `0`. -/
theorem hasDerivAt_tube (T : Tube L) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun r : ℝ => T i (t, (r : ℂ))) ((framedLink T).framing i t) 0 := by
  have h := T.contMDiff i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
  have h1 : HasDerivAt (fun r : ℝ => (t, (r : ℂ))) (0, 1) 0 :=
    (hasDerivAt_const 0 t).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp)
  have h2 := (h.differentiable (by simp) (t, ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt 0 h1
  rwa [Complex.ofReal_zero] at h2

/-- Value. For the tube `(e^(Re w) cos t, e^(Re w) sin t, Im w)` of the round unknot, twisted `k`
times, the field turns `k` times from the outward to the vertical direction. -/
theorem framing_unknotTube (k : ℤ) (t : ℝ) :
    (framedLink (unknotTube.twist fun _ => k)).framing 0 t =
      !₂[Real.cos (k * t) * Real.cos t, Real.cos (k * t) * Real.sin t, Real.sin (k * t)] := by
  have hf : (fun r : ℝ => (unknotTube.twist fun _ => k) 0 (t, (r : ℂ))) = fun r =>
      ExpTube.tubeFun ((t, 0) + r • (0, Complex.exp ((k * t : ℝ) * Complex.I))) := by
    funext r
    rw [Tube.twist_apply, mul_comm]
    simp [unknotTube]
  refine (hasDerivAt_tube _ 0 t).unique ?_
  rw [hf]
  refine (ExpTube.hasDerivAt_tubeFun_line (t, 0) _).congr_deriv ?_
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.zero_re,
    Real.exp_zero, zero_mul, one_mul, sub_zero, add_zero]

/-- Property. The twisted tubes of the unknot: pushed off along the field by a small amount, the
unknot has the same linking number with itself as the parallel of the tube. -/
theorem exists_linkingIntegral_pushoff_unknotTube (k : ℤ)
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K = framedLink (unknotTube.twist fun _ => k)) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → linkingIntegral (K.toFun 0) (K.pushoff 0 ε) =
      4 * Real.pi * ((unknotTube.twist fun _ => k).corePair 0).linkingNumber 0 1 := by
  rw [FoamCat.linkingNumber_corePair_unknotTube_twist]
  exact FramedLink.exists_pos_forall_linkingIntegral_pushoff_unknot k (by rw [hK]; rfl)
    fun t => by rw [hK]; exact framing_unknotTube k t

/-- Non-example. Tubes of the same link can give different framings: the tube of the unknot and
that tube twisted once. -/
theorem framedLink_ne : framedLink (unknotTube.twist fun _ => 0) ≠
    framedLink (unknotTube.twist fun _ => 1) := by
  intro h
  have h1 : (framedLink (unknotTube.twist fun _ => 0)).framing 0 (Real.pi / 2) =
      (framedLink (unknotTube.twist fun _ => 1)).framing 0 (Real.pi / 2) := by rw [h]
  rw [framing_unknotTube, framing_unknotTube] at h1
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h1

/-- Value. A framed knot is its own component. -/
theorem component_zero (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) : component K 0 = K :=
  FramedLink.ext' (fun i _ => by rw [Subsingleton.elim i 0]; rfl)
    fun i _ => by rw [Subsingleton.elim i 0]; rfl

/-- Value. The `i`-th component with the framing given by a tube has the field of the tube along
this component. -/
theorem component_framedLink (T : Tube L) (i : Fin n) :
    (component (framedLink T) i).toLink = L.component i ∧
      (component (framedLink T) i).framing 0 = (framedLink T).framing i :=
  ⟨rfl, rfl⟩

end Published2.TubeFramingSanity
