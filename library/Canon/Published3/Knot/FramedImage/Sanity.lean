/-
Tests of `Published3.framedImage`: diffeomorphisms act on framed links; the stages of an ambient
isotopy carry a framed link through an isotopy of framed links; under an affine diffeomorphism every
vector of the framing is moved by the linear part, and under a bent one by the derivative at its
point; the mirror image of the unknot with framing `k` is the unknot with framing `-k`.
-/
import Canon.Published3.Knot.FramedImage
import Canon.Published3.Knot.FramedUnknot
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

namespace Published3.FramedImageSanity

open scoped Manifold ContDiff
open Knot
open Published2 (AmbientIsotopy)

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {F' : Type*} [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F''] {n : ℕ}

/-- The identity leaves every framed link as it is. -/
theorem framedImage_refl (L : FramedLink F n) :
    framedImage (Diffeomorph.refl 𝓘(ℝ, F) F ∞) L = L := by
  refine FramedLink.ext' (fun _ _ => rfl) fun i t => ?_
  show fderiv ℝ id (L.toFun i t) (L.framing i t) = L.framing i t
  rw [fderiv_id]
  rfl

/-- **Diffeomorphisms act on framed links**: the image under a composite is the image of the
image. -/
theorem framedImage_trans (f : F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F')⟯ F')
    (g : F' ≃ₘ⟮𝓘(ℝ, F'), 𝓘(ℝ, F'')⟯ F'') (L : FramedLink F n) :
    framedImage (f.trans g) L = framedImage g (framedImage f L) := by
  refine FramedLink.ext' (fun _ _ => rfl) fun i t => ?_
  show fderiv ℝ (g ∘ f) (L.toFun i t) (L.framing i t) =
    fderiv ℝ g (f (L.toFun i t)) (fderiv ℝ f (L.toFun i t) (L.framing i t))
  rw [fderiv_comp _ (g.contDiff.differentiable (by simp) _) (f.contDiff.differentiable (by simp) _)]
  rfl

/-- The points of the image are the images of the points. -/
theorem carrier_framedImage (f : F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F')⟯ F') (L : FramedLink F n) :
    (framedImage f L).carrier = f '' L.carrier :=
  L.toLink.carrier_map f f.contMDiff f.injective fun x => by
    rw [mfderiv_eq_fderiv]
    exact fderiv_injective f x

/-- The diffeomorphisms of an ambient isotopy of a normed space, as one smooth map. -/
theorem contDiff_stage (φ : AmbientIsotopy 𝓘(ℝ, F) F) :
    ContDiff ℝ ∞ fun p : ℝ × F => φ.stage p.1 p.2 := by
  rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact φ.contMDiff_stage

/-- **An ambient isotopy carries a framed link through framed links**: the image of `L` under the
stage at the time `1` is isotopic to `L` as a framed link. -/
theorem isotopicB_framedImage_stage (φ : AmbientIsotopy 𝓘(ℝ, F) F) (L : FramedLink F n) :
    L.IsotopicB (framedImage (φ.stage 1) L) := by
  have hL : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => L.toFun i p.2 := fun i =>
    (L.toLink.contDiff i).comp contDiff_snd
  refine ⟨fun u => framedImage (φ.stage u) L, fun i => ?_, fun i => ?_, ?_, rfl⟩
  · exact (contDiff_stage φ).comp (contDiff_fst.prodMk (hL i))
  · refine ContDiff.fderiv_apply (f := fun (p : ℝ × ℝ) (x : F) => φ.stage p.1 x) (m := ∞) ?_ (hL i)
      ((L.contDiff_framing i).comp contDiff_snd) (by simp)
    exact (contDiff_stage φ).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  · simp only [φ.stage_zero, framedImage_refl]

/-- Values.  Under a linear diffeomorphism every vector of the framing is moved by the map
itself. -/
theorem framedImage_linear_framing (A : F ≃L[ℝ] F') (L : FramedLink F n) (i : Fin n) (t : ℝ) :
    (framedImage A.toDiffeomorph L).framing i t = A (L.framing i t) := by
  show fderiv ℝ A (L.toFun i t) (L.framing i t) = A (L.framing i t)
  rw [A.fderiv]
  rfl

end General

/-- **The mirror image of the unknot with framing `k` is the unknot with framing `-k`.** -/
theorem framedImage_mirror_framedUnknot (k : ℤ) :
    framedImage mirrorMap.toDiffeomorph (framedUnknot k) = framedUnknot (-k) := by
  refine FramedLink.ext' (fun _ t => ?_) fun i t => ?_
  · show mirrorMap !₂[Real.cos t, Real.sin t, 0] = !₂[Real.cos t, Real.sin t, 0]
    simp [mirrorMap_apply]
  · rw [framedImage_linear_framing, mirrorMap_apply]
    simp [framedUnknot, turningField]

theorem contDiff_coordinate (i : Fin 3) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
  contDiff_piLp_apply 2

/-- The diffeomorphism `(x, y, z) ↦ (x, y, z + x²)` of `ℝ³`. -/
noncomputable def bend : EuclideanSpace ℝ (Fin 3)
    ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯
      EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 0, p 1, p 2 + p 0 ^ 2]
  invFun p := !₂[p 0, p 1, p 2 - p 0 ^ 2]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp
  contMDiff_toFun := by
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    fin_cases i
    · exact contDiff_coordinate 0
    · exact contDiff_coordinate 1
    · exact (contDiff_coordinate 2).add ((contDiff_coordinate 0).pow 2)
  contMDiff_invFun := by
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    fin_cases i
    · exact contDiff_coordinate 0
    · exact contDiff_coordinate 1
    · exact (contDiff_coordinate 2).sub ((contDiff_coordinate 0).pow 2)

/-- The derivative of the bent diffeomorphism at the point `x` moves the vector `v` to
`(v₀, v₁, v₂ + 2 x₀ v₀)`. -/
theorem fderiv_bend (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ bend x v = !₂[v 0, v 1, v 2 + 2 * x 0 * v 0] := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt bend (fderiv ℝ bend x) (x + (0 : ℝ) • v) := by
    simpa using (bend.contDiff.differentiable (by simp) x).hasFDerivAt
  have h3 : ∀ i, HasDerivAt (fun s : ℝ => x i + s * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
  refine (h2.comp_hasDerivAt 0 h1).unique (hasDerivAt_euclidean_iff.2 fun i => ?_)
  fin_cases i
  · exact h3 0
  · exact h3 1
  · have h4 := (h3 2).add ((h3 0).pow 2)
    simp only [zero_mul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h4
    exact h4

/-- Values.  A bent diffeomorphism moves the vectors of the framing by its derivative at their
points: the vector `(1, 0, 0)` at the point `(1, 0, 0)` of the unit circle becomes `(1, 0, 2)`, and
`(-1, 0, 0)` at `(-1, 0, 0)` becomes `(-1, 0, 2)`. -/
theorem framedImage_bend_framing :
    (framedImage bend (framedUnknot 0)).framing 0 0 = !₂[1, 0, 2] ∧
      (framedImage bend (framedUnknot 0)).framing 0 Real.pi = !₂[-1, 0, 2] := by
  constructor
  · exact (fderiv_bend _ _).trans (by simp [framedUnknot, turningField, unknot, unknotCurve])
  · exact (fderiv_bend _ _).trans (by simp [framedUnknot, turningField, unknot, unknotCurve])

end Published3.FramedImageSanity
