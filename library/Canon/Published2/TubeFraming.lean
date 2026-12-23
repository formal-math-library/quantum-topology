/-
The framing of a link given by a tubular neighbourhood.
-/
import Canon.Knot.Framed
import Canon.Knot.Tube

/-!
# The framing given by a tubular neighbourhood

A tubular neighbourhood of a link in `ℝ³` with its parametrization by solid tori `S¹ × D²` is a
trivialisation of the normal disc bundle.  It frames the link: the normal vector at a point of the
core is the image of the vector `1` of the disc.

## Main definitions

* `Published2.TubeFraming.framedLink T`: the link with the framing given by the tube `T`.
* `Published2.TubeFraming.component K i`: the `i`-th component of a framed link, a framed knot.
-/

open scoped Manifold ContDiff

namespace Published2.TubeFraming

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The parametrization of a solid torus of a tube in `ℝ³` is smooth. -/
private theorem contDiff_tube (T : Knot.Tube L) (i : Fin n) : ContDiff ℝ ∞ (T i) := by
  have h := T.contMDiff i
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h

/-- The differential of the parametrization of a solid torus of a tube in `ℝ³` is injective. -/
private theorem fderiv_tube_injective (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (T i) p) := by
  have h := T.mfderiv_injective i p
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] at h

/-- The **framed link given by a tube**: the link `L` with the field of normal vectors
`t ↦ ∂/∂r T i (t, r)` at `r = 0`, where `r` runs through the real axis of the disc.  It is the
direction in which the parallels `t ↦ T i (t, r)` leave the link.

See more: gompf-scharlemann-thompson-property-2r p.3
See more: piergallini-bobtcheva-four-dimensional-2 p.22
Convention: the trivialisation of the normal disc bundle is that of a given tube, and the normal direction is that of the vector `1` of the disc; a vector field nowhere tangent to the link stands for the cross section of the normal circle bundle. -/
noncomputable def framedLink (T : Knot.Tube L) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n where
  toLink := L
  framing i t := fderiv ℝ (T i) (t, 0) (0, 1)
  contDiff_framing' i :=
    (((contDiff_tube T i).fderiv_right le_rfl).comp (contDiff_id.prodMk contDiff_const)).clm_apply
      contDiff_const
  periodic_framing' i t := by
    have h : (fun p => T i (p + (2 * Real.pi, 0))) = T i := funext fun p => by
      rw [Prod.add_def, add_zero, T.periodic]
    have h1 : fderiv ℝ (T i) (t + 2 * Real.pi, 0) = fderiv ℝ (T i) (t, 0) := by
      conv_rhs => rw [← h, fderiv_comp_add_right, Prod.mk_add_mk, add_zero]
    exact congrArg (· (0, 1)) h1
  not_tangent' i t c h := by
    have h1 : deriv (L i) t = fderiv ℝ (T i) (t, 0) (1, 0) := by
      have h2 : HasDerivAt (fun s : ℝ => (s, (0 : ℂ))) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
      have h3 := ((contDiff_tube T i).differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt
        t h2
      rw [← h3.deriv]
      exact congrArg (fun f => deriv f t) (funext fun s => (T.core i s).symm)
    have h2 : fderiv ℝ (T i) (t, 0) (0, 1) = fderiv ℝ (T i) (t, 0) (c • (1, 0)) := by
      rw [map_smul, ← h1]
      exact h
    have h3 := congrArg Prod.snd (fderiv_tube_injective T i _ h2)
    simp at h3

/-- The `i`-th **component** of a framed link, a framed knot: the `i`-th component with its field.

See more: gompf-scharlemann-thompson-property-2r p.3
Convention: the ambient space is any real normed space. -/
noncomputable def component {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Knot.FramedLink F n) (i : Fin n) : Knot.FramedLink F 1 where
  toLink := K.toLink.component i
  framing _ := K.framing i
  contDiff_framing' _ := K.contDiff_framing' i
  periodic_framing' _ := K.periodic_framing' i
  not_tangent' _ := K.not_tangent' i

end Published2.TubeFraming
