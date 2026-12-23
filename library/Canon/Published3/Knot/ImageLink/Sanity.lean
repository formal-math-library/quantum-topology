/-
Tests of `Published3.imageLink`: injective immersions act on links, and so do the ends of ambient
isotopies; the mirror image of a link and the link of the 3-sphere of a link of space are images;
a smooth injective map that is not an immersion, and an immersion that is not injective, do not
carry every link to a link.
-/
import Canon.Published3.Knot.ImageLink
import Canon.Published3.Knot.FramedImage
import Canon.Knot.AssociatedSphereLink
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Published3.ImageLinkSanity

open scoped Manifold ContDiff
open Knot
open Published2 (AmbientIsotopy)

section General

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H H' H'' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H''] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''} {M M' M'' : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  [TopologicalSpace M''] [ChartedSpace H'' M''] {n : ℕ}

/-- The components of the image are the components of the link followed by the map; so its points
are the images of the points of the link. -/
theorem imageLink_apply_carrier [IsManifold I' ∞ M'] [T2Space M'] (L : Link I M n) (f : M → M')
    (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (himm : ∀ x, Function.Injective (mfderiv I I' f x)) :
    (∀ i t, imageLink L f hf hinj himm i t = f (L i t)) ∧
      (imageLink L f hf hinj himm).carrier = f '' L.carrier :=
  ⟨fun _ _ => rfl, L.carrier_map f hf hinj himm⟩

/-- The identity leaves every link as it is. -/
theorem imageLink_id [IsManifold I ∞ M] [T2Space M] (L : Link I M n)
    (himm : ∀ x, Function.Injective (mfderiv I I (id : M → M) x)) :
    imageLink L id contMDiff_id Function.injective_id himm = L :=
  Link.ext fun _ _ => rfl

/-- **The image under a composite is the image of the image.** -/
theorem imageLink_comp [IsManifold I' ∞ M'] [T2Space M'] [IsManifold I'' ∞ M''] [T2Space M'']
    (L : Link I M n) (f : M → M') (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (himm : ∀ x, Function.Injective (mfderiv I I' f x)) (g : M' → M'') (hg : ContMDiff I' I'' ∞ g)
    (hginj : Function.Injective g) (hgimm : ∀ x, Function.Injective (mfderiv I' I'' g x))
    (himm' : ∀ x, Function.Injective (mfderiv I I'' (g ∘ f) x)) :
    imageLink L (g ∘ f) (hg.comp hf) (hginj.comp hinj) himm' =
      imageLink (imageLink L f hf hinj himm) g hg hginj hgimm :=
  Link.ext fun _ _ => rfl

/-- **An ambient isotopy carries a link to an isotopic link**: the image of `L` under the
diffeomorphism at the time `1` is isotopic to `L`. -/
theorem isotopicB_imageLink_stage [IsManifold I ∞ M] [T2Space M] (φ : AmbientIsotopy I M)
    (L : Link I M n) (himm : ∀ u x, Function.Injective (mfderiv I I (φ.stage u) x)) :
    L.IsotopicB (imageLink L (φ.stage 1) (φ.stage 1).contMDiff (φ.stage 1).injective (himm 1)) := by
  refine ⟨fun u => imageLink L (φ.stage u) (φ.stage u).contMDiff (φ.stage u).injective (himm u),
    fun i => ?_, Link.ext fun i t => ?_, rfl⟩
  · exact φ.contMDiff_stage.comp (contMDiff_fst.prodMk ((L.contMDiff i).comp contMDiff_snd))
  · show φ.stage 0 (L i t) = L i t
    rw [φ.stage_zero]
    rfl

/-- The image of a framed link under a diffeomorphism is the image of its link, with a framing. -/
theorem toLink_framedImage {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (f : F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F')⟯ F')
    (L : FramedLink F n) (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') f x)) :
    (framedImage f L).toLink = imageLink L.toLink f f.contMDiff f.injective himm :=
  rfl

end General

section Space

variable {n : ℕ}

/-- The mirror image of a link in space is its image under the reflection
`(x, y, z) ↦ (x, y, -z)`. -/
theorem imageLink_mirrorMap (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) mirrorMap x)) :
    imageLink L mirrorMap mirrorMap.contDiff.contMDiff mirrorMap.injective himm = L.mirror :=
  rfl

/-- **An image under a map that is not onto**: the inverse stereographic projection carries a link
of space to its associated link of the 3-sphere. -/
theorem imageLink_stereoInv (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    imageLink L stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective =
      L.toSphere :=
  rfl

/-- Values.  The image of the unit circle under the map `(x, y, z) ↦ (x, y, z + x)`. -/
theorem imageLink_unknot_zero (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (himm : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (h : ∀ p, f p = !₂[p 0, p 1, p 2 + p 0]) (t : ℝ) :
    imageLink unknot f hf hinj himm 0 t = !₂[Real.cos t, Real.sin t, Real.cos t] := by
  show f (unknotCurve t) = _
  rw [h]
  simp [unknotCurve]

/-- The map `(x, y, z) ↦ (x³, y, z)`: smooth and injective, but no immersion. -/
noncomputable def cubeMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 ^ 3, p 1, p 2]

/-- The map `(x, y, z) ↦ (exp x * cos (π y), exp x * sin (π y), z)`: an immersion, but not
injective. -/
noncomputable def expMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (p 0) * Real.cos (Real.pi * p 1), Real.exp (p 0) * Real.sin (Real.pi * p 1), p 2]

theorem contDiff_coordinate (i : Fin 3) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
  contDiff_piLp_apply 2

theorem contDiff_expMap : ContDiff ℝ ∞ expMap := by
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.pi * p 1 :=
    contDiff_const.mul (contDiff_coordinate 1)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_coordinate 0).exp.mul h1.cos
  · exact (contDiff_coordinate 0).exp.mul h1.sin
  · exact contDiff_coordinate 2

/-- **A smooth injective map that is no immersion** need not carry links to links: under
`(x, y, z) ↦ (x³, y, z)` the unit circle gets two cusps. -/
theorem not_exists_link_cubeMap :
    ContMDiff (𝓡 3) (𝓡 3) ∞ cubeMap ∧ Function.Injective cubeMap ∧
      ¬ ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, ∀ t, K 0 t = cubeMap (unknot 0 t) := by
  refine ⟨ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_), fun p q h => ?_, ?_⟩
  · fin_cases i
    · exact (contDiff_coordinate 0).pow 3
    · exact contDiff_coordinate 1
    · exact contDiff_coordinate 2
  · have e : ∀ i, cubeMap p i = cubeMap q i := fun i => by rw [h]
    ext i
    fin_cases i
    · exact (Odd.strictMono_pow (by decide)).injective (e 0)
    · exact e 1
    · exact e 2
  · rintro ⟨K, hK⟩
    refine K.deriv_ne_zero 0 (Real.pi / 2) (HasDerivAt.deriv ?_)
    have e : (K 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t =>
        !₂[Real.cos t ^ 3, Real.sin t, 0] := by
      funext t
      rw [hK]
      simp [cubeMap, unknot, unknotCurve]
    rw [e]
    refine hasDerivAt_euclidean_iff.2 fun i => ?_
    fin_cases i
    · simpa using (Real.hasDerivAt_cos (Real.pi / 2)).fun_pow 3
    · simpa using Real.hasDerivAt_sin (Real.pi / 2)
    · exact hasDerivAt_const _ _

/-- **An immersion that is not injective** need not carry links to links: under
`(x, y, z) ↦ (exp x * cos (π y), exp x * sin (π y), z)` the points `(0, 1, 0)` and `(0, -1, 0)` of
the unit circle have the same image. -/
theorem not_exists_link_expMap :
    ContMDiff (𝓡 3) (𝓡 3) ∞ expMap ∧ (∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) expMap x)) ∧
      ¬ ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, ∀ t, K 0 t = expMap (unknot 0 t) := by
  refine ⟨contDiff_expMap.contMDiff, fun p => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    refine (injective_iff_map_eq_zero (fderiv ℝ expMap p)).2 fun v hv => ?_
    have h1 : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h2 : HasFDerivAt expMap (fderiv ℝ expMap p) (p + (0 : ℝ) • v) := by
      simpa using (contDiff_expMap.differentiable (by simp) p).hasFDerivAt
    have h3 := h2.comp_hasDerivAt 0 h1
    rw [hv, hasDerivAt_euclidean_iff] at h3
    have h4 : ∀ i, HasDerivAt (fun s : ℝ => p i + s * v i) (v i) 0 := fun i => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
    have h5 : HasDerivAt (fun s : ℝ => Real.pi * (p 1 + s * v 1)) (Real.pi * v 1) 0 :=
      (h4 1).const_mul _
    have e0 := (h3 0).unique ((h4 0).exp.mul h5.cos)
    have e1 := (h3 1).unique ((h4 0).exp.mul h5.sin)
    have e2 := (h3 2).unique (h4 2)
    simp only [zero_mul, zero_smul, add_zero, PiLp.zero_apply] at e0 e1 e2
    have hpos := Real.exp_pos (p 0)
    have hcs := Real.sin_sq_add_cos_sq (Real.pi * p 1)
    have h6 : Real.exp (p 0) * v 0 = 0 := by
      linear_combination (-(Real.exp (p 0) * v 0)) * hcs - Real.cos (Real.pi * p 1) * e0 -
        Real.sin (Real.pi * p 1) * e1
    have h7 : Real.exp (p 0) * Real.pi * v 1 = 0 := by
      linear_combination (-(Real.exp (p 0) * Real.pi * v 1)) * hcs +
        Real.sin (Real.pi * p 1) * e0 - Real.cos (Real.pi * p 1) * e1
    have v0 := (mul_eq_zero.1 h6).resolve_left hpos.ne'
    have v1 := (mul_eq_zero.1 h7).resolve_left (mul_pos hpos Real.pi_pos).ne'
    ext i
    fin_cases i
    exacts [v0, v1, e2.symm]
  · rintro ⟨K, hK⟩
    have e : K 0 (Real.pi / 2) = K 0 (-(Real.pi / 2)) := by
      rw [hK, hK]
      ext i
      fin_cases i <;> simp [expMap, unknot, unknotCurve]
    obtain ⟨-, k, hk⟩ := K.injective e
    have h1 : (1 : ℝ) = k * 2 := by
      have := Real.pi_pos
      field_simp at hk
      linarith
    have h2 : (1 : ℤ) = k * 2 := by exact_mod_cast h1
    omega

end Space

end Published3.ImageLinkSanity
