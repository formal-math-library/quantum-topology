/-
Tests for `Canon.Published3.Knot.FramedSphere`: framed links of `ℝ³` in the 3-sphere.
-/
import Canon.Published3.Knot.FramedSphere
import Canon.Knot.AssociatedSphereLink.Sanity
import Canon.Knot.IntFramed
import Canon.Lasagna.KhovanovRozanskyTheory
import Canon.Lemmas.Knot.EulerNumberExamples
import Canon.Lemmas.Knot.PlaneFraming

noncomputable section

namespace Published3.FramedLink.SphereSanity

open scoped Manifold ContDiff
open Knot.AssociatedSphereLinkSanity

variable {n : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)

/-! ### The underlying oriented link -/

/-- **The directions** of the framed link of the sphere are the positive multiples of the
velocities of the link of the sphere associated to `L`: points and orientations are carried over
as for links without framing. -/
theorem mem_tangents_iff
    (w : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    w ∈ (toSphere L).tangents ↔ ∃ i t, ∃ a : ℝ, 0 < a ∧
      w = ⟨L.toLink.associatedSphereLink i t,
        a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toLink.associatedSphereLink i) t (1 : ℝ)⟩ := by
  rw [associatedSphereLink_eq_toSphere]
  simp only [smul_mfderiv_toSphere]
  rfl

/-- **Framings as integers**: a link with integers as framings goes to the sphere by
`Knot.IntFramedLink.toSphere`.  If it has the curves of `L`, then the link of the sphere has the
points and directions of `toSphere L`. -/
theorem mem_tangents_iff_intFramedLink
    {K : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hK : K.toLink = L.toLink)
    (w : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    w ∈ (toSphere L).tangents ↔ ∃ i t, ∃ a : ℝ, 0 < a ∧
      w = ⟨K.toSphere.toLink i t,
        a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K.toSphere.toLink i) t (1 : ℝ)⟩ := by
  rw [mem_tangents_iff, associatedSphereLink_eq_toSphere, ← hK]
  rfl

/-- The points of the framed link of the sphere are those of the associated link. -/
theorem carrier_toSphere : (toSphere L).carrier = L.toLink.associatedSphereLink.carrier := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, t, a, -, rfl⟩ := (mem_tangents_iff L w).1 hw
    exact Set.mem_iUnion.2 ⟨i, t, rfl⟩
  · intro hx
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨_, (mem_tangents_iff L _).2 ⟨i, t, 1, one_pos, rfl⟩, rfl⟩

/-- **The vertical framing**: the framed links of the library that come from links of `ℝ³` with
the vertical field are the images of the framed links with this field. -/
theorem isVerticalLink_iff (hL : L.IsBlackboard) (K : Lasagna.SphereLink) :
    Lasagna.IsVerticalLink K L.toLink ↔ K = toSphere L := by
  have h1 : (toSphere L).tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v =
      ⟨L.toLink.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toLink.toSphere i) t (1 : ℝ)⟩} := by
    ext w
    rw [mem_tangents_iff, associatedSphereLink_eq_toSphere]
    rfl
  have h2 : (toSphere L).framing = {v | ∃ i t, v = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
      ⟨L.toLink i t, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩} := by
    have h3 : L.framing = fun _ _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
      funext fun i => funext fun t => hL i t
    change {w | ∃ i t, w = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨L.toFun i t, L.framing i t⟩} = _
    rw [h3]
  rw [Lasagna.IsVerticalLink, ← h1, ← h2, Lasagna.OrientedFramedLink.ext_iff]

/-- **The field matters**: two framed links with the same curves go to the same framed link of the
sphere only if they have the same field. -/
theorem eq_of_toSphere_eq {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.toLink = L'.toLink) (hs : toSphere L = toSphere L') : L = L' := by
  refine Knot.FramedLink.ext' (fun i t => by rw [h]) fun i t => ?_
  have h1 : tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨L.toFun i t, L.framing i t⟩ ∈
      (toSphere L').framing := hs ▸ ⟨i, t, rfl⟩
  obtain ⟨j, s, hjs⟩ := h1
  have h2 : L.toFun i t = L'.toFun j s :=
    Knot.stereoInv_injective (congrArg Bundle.TotalSpace.proj hjs)
  have h3 : L'.framing j s = L'.framing i t := by
    rw [h] at h2
    obtain ⟨rfl, k, hk⟩ := L'.toLink.injective h2
    rw [show t = s + k * (2 * Real.pi) by linarith]
    exact ((L'.periodic_framing i).int_mul k s).symm
  rw [tangentMap_stereoInv_congr h2.symm h3] at hjs
  exact Knot.mfderiv_stereoInv_injective _ (Bundle.TotalSpace.mk_inj.1 hjs)

/-! ### Values -/

/-- **The direction is kept**: the plane circle becomes a great circle that passes through the
point `(1, 0, 0, 0)` with growing second coordinate. -/
theorem direction_verticalCircle
    {w : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hw : w ∈ (toSphere Knot.verticalCircle).tangents)
    (h : w.proj = Knot.stereoInv (Knot.unknotCurve 0)) : 0 < sphereVector w 1 := by
  obtain ⟨i, t, a, ha, rfl⟩ := hw
  obtain ⟨k, hk⟩ := Knot.unknotCurve_injective (Knot.stereoInv_injective h)
  have ht : t = k * (2 * Real.pi) := by linarith
  have hv := sphereVector_deriv_unknotCurve t a
  have h1 : Real.cos t = 1 := by rw [ht, Real.cos_int_mul_two_pi]
  change 0 < sphereVector (tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
    ⟨Knot.unknotCurve t, a • deriv Knot.unknotCurve t⟩) 1
  rw [hv]
  simpa [h1] using ha

/-- **The plane circle with the vertical field** becomes the great circle `(cos t, sin t, 0, 0)`
with the constant field `(0, 0, 1, 0)`. -/
theorem framing_verticalCircle : sphereVector '' (toSphere Knot.verticalCircle).framing =
    {EuclideanSpace.single (2 : Fin 4) (1 : ℝ)} := by
  ext v
  constructor
  · rintro ⟨w, ⟨i, t, rfl⟩, rfl⟩
    exact (sphereVector_tangentMap _ _).trans (Knot.fderiv_stereoInv_unknotCurve_single t)
  · rintro rfl
    exact ⟨_, ⟨0, 0, rfl⟩,
      (sphereVector_tangentMap _ _).trans (Knot.fderiv_stereoInv_unknotCurve_single 0)⟩

/-- Along the plane circle the differential of the inverse stereographic projection carries the
vector that points away from the centre to `(0, 0, 0, 1)`, which points to the pole. -/
theorem fderiv_stereoInv_unknotCurve_radial (t : ℝ) :
    fderiv ℝ (fun y => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) (Knot.unknotCurve t)
      (Knot.unknotCurve t) = EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
  have h1 : HasDerivAt (fun r : ℝ => r • Knot.unknotCurve t) (Knot.unknotCurve t) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (Knot.unknotCurve t)
  have h2 := (((Knot.contDiff_coe_stereoInv.differentiable (by simp))
    (Knot.unknotCurve t)).hasFDerivAt).comp_hasDerivAt_of_eq 1 h1 (by simp)
  have hd : HasDerivAt (fun r : ℝ => r ^ 2 + 1) 2 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).add_const 1
  have hs : HasDerivAt (fun r : ℝ => r ^ 2 - 1) 2 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).sub_const 1
  have h3 : HasDerivAt (fun r : ℝ => (!₂[2 * (r * Real.cos t) / (r ^ 2 + 1),
      2 * (r * Real.sin t) / (r ^ 2 + 1), 0 / (r ^ 2 + 1), (r ^ 2 - 1) / (r ^ 2 + 1)] :
      EuclideanSpace ℝ (Fin 4))) (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 1 := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro j
    fin_cases j
    · exact ((((hasDerivAt_id (1 : ℝ)).mul_const (Real.cos t)).const_mul 2).div hd
        (by norm_num)).congr_deriv (by norm_num [Fin.ext_iff])
    · exact ((((hasDerivAt_id (1 : ℝ)).mul_const (Real.sin t)).const_mul 2).div hd
        (by norm_num)).congr_deriv (by norm_num [Fin.ext_iff])
    · simpa using hasDerivAt_const (1 : ℝ) (0 : ℝ)
    · exact (hs.div hd (by norm_num)).congr_deriv (by norm_num [Fin.ext_iff])
  have e1 : (fun y => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) ∘
      (fun r : ℝ => r • Knot.unknotCurve t) = fun r : ℝ =>
        (!₂[2 * (r * Real.cos t) / (r ^ 2 + 1), 2 * (r * Real.sin t) / (r ^ 2 + 1),
          0 / (r ^ 2 + 1), (r ^ 2 - 1) / (r ^ 2 + 1)] : EuclideanSpace ℝ (Fin 4)) := by
    have hn : ∀ r : ℝ, ‖r • Knot.unknotCurve t‖ ^ 2 = r ^ 2 := fun r => by
      rw [Knot.norm_sq_eq_sum_three]
      simp only [PiLp.smul_apply, smul_eq_mul, Knot.unknotCurve]
      simp
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
    funext r
    simp only [Function.comp_apply, Knot.stereoInv_apply, hn]
    ext j
    fin_cases j <;> simp [Knot.unknotCurve]
  rw [e1] at h2
  exact h2.unique h3

/-- **The plane circle with the radial field** becomes the great circle `(cos t, sin t, 0, 0)`
with the constant field `(0, 0, 0, 1)`: the vectors that point away from the centre now point to
the pole. -/
theorem framing_radialCircle : sphereVector '' (toSphere Knot.radialCircle).framing =
    {EuclideanSpace.single (3 : Fin 4) (1 : ℝ)} := by
  ext v
  constructor
  · rintro ⟨w, ⟨i, t, rfl⟩, rfl⟩
    exact (sphereVector_tangentMap _ _).trans (fderiv_stereoInv_unknotCurve_radial t)
  · rintro rfl
    exact ⟨_, ⟨0, 0, rfl⟩,
      (sphereVector_tangentMap _ _).trans (fderiv_stereoInv_unknotCurve_radial 0)⟩

end Published3.FramedLink.SphereSanity

end
