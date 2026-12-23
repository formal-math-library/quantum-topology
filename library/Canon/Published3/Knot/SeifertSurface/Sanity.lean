/-
Tests for oriented Seifert surfaces and their images.
-/
import Canon.Knot.SeifertSurface
import Canon.Published2.AmbientIsotopy.Operations.Sanity
import Canon.Published3.Knot.SeifertSurface

/-!
# Tests for oriented Seifert surfaces and their images

* The flat unit disc with the upward normal is a Seifert surface of the unit circle run
  counterclockwise; with the downward normal it is not.
* For a link with at least one component the subset of `ℝ³` determines the normal, and it is a
  Seifert surface in the sense of `Knot.Link.IsSeifertSurface`.  The matrices of the Seifert forms
  of these surfaces are the Seifert matrices in the sense of `Knot.IsSeifertMatrix`.
* The normal of an image is the unit vector orthogonal to the images of the tangent vectors on the
  side of the image of the normal.  The shear `(x, y, z) ↦ (x, y, z + x)` carries the flat disc to
  an ellipse with the normal `(-1, 0, 1) / √2`, although its derivative keeps the vector
  `(0, 0, 1)`.
* The image under a composite of isotopies is the image of the image, the constant isotopy keeps
  every surface, and the inverse isotopy carries the image back to the surface.
-/

namespace Published3.SeifertSurface

open Published2 (AmbientIsotopy)
open scoped Manifold ContDiff

noncomputable section

attribute [local instance 2000] chartedSpaceSelf

variable {n : ℕ} {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-! ### The surfaces -/

/-- The flat unit disc with the upward normal, as a Seifert surface of the unit circle. -/
def disc : SeifertSurface Knot.unknot :=
  ⟨Knot.planeDisc, fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ), _,
    SeifertImage.isOrientedSurface_planeDisc, fun _ => rfl⟩

/-- Example.  The flat unit disc with the upward normal is a Seifert surface of the circle
`t ↦ (cos t, sin t, 0)`. -/
theorem exists_disc : ∃ S : SeifertSurface Knot.unknot,
    S.carrier = {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ∧
      ∀ p, S.normal p = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
  ⟨disc, rfl, fun _ => rfl⟩

/-- For a link with at least one component the normal of a Seifert surface is no choice: two Seifert
surfaces of the link that are the same subset of `ℝ³` are equal. -/
theorem eq_of_carrier_eq (hn : n ≠ 0) {S T : SeifertSurface L} (h : S.carrier = T.carrier) :
    S = T := by
  obtain ⟨F, N, ν, hν, hN⟩ := S
  obtain ⟨G, N', ν', hν', hN'⟩ := T
  obtain rfl : F = G := h
  obtain rfl : N = N' := funext fun p => by
    obtain ⟨⟨g, hg⟩, hint, hedge, hs, h1, ho⟩ := hν
    obtain ⟨-, -, -, hs', h1', ho'⟩ := hν'
    have hconn : ConnectedSpace F := hg.connectedSpace
    rw [← hN, ← hN', Knot.normal_eq_of_orientedSurface hn
      (isPreconnected_iff_preconnectedSpace.2 inferInstance) hint hedge hs.continuous.continuousOn
      hs'.continuous.continuousOn h1 h1' ho ho' p.2]
  rfl

/-- Non-example.  The flat unit disc with the downward normal is no Seifert surface of the circle
`t ↦ (cos t, sin t, 0)`. -/
theorem not_exists_disc_downward : ¬ ∃ S : SeifertSurface Knot.unknot,
    S.carrier = {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ∧
      ∀ p, S.normal p = EuclideanSpace.single (2 : Fin 3) (-1 : ℝ) := by
  rintro ⟨S, hS, h⟩
  obtain rfl : S = disc := eq_of_carrier_eq one_ne_zero hS
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (h ⟨0, Knot.zero_mem_planeDisc⟩)
  simp [disc] at h0
  norm_num at h0

/-- A Seifert surface of a link with at least one component is connected, and it is a Seifert
surface in the sense of `Knot.Link.IsSeifertSurface`, which forgets the orientations. -/
theorem isSeifertSurface (hn : n ≠ 0) (S : SeifertSurface L) :
    IsConnected S.carrier ∧ L.IsSeifertSurface S.carrier := by
  obtain ⟨F, N, ν, ⟨⟨g, hg⟩, hint, hedge, -⟩, hN⟩ := S
  have hconn : IsConnected F := isConnected_iff_connectedSpace.2 hg.connectedSpace
  refine ⟨hconn, isCompact_iff_compactSpace.2 hg.compactSpace, hint, hedge,
    fun p hp => ⟨g, n, Nat.pos_of_ne_zero hn, ?_⟩⟩
  exact hg.of_homeomorph
    (Homeomorph.setCongr (hconn.isPreconnected.connectedComponentIn hp).symm)

/-- The Seifert matrices of a link, in the sense of `Knot.IsSeifertMatrix`, are the matrices of the
Seifert forms of its Seifert surfaces, for the push-off along the normal. -/
theorem isSeifertMatrix_iff {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    Knot.IsSeifertMatrix L A ↔ ∃ (S : SeifertSurface L)
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ ν ∧
        (∀ p : S.carrier, ν p = S.normal p) ∧ Knot.IsSeifertMatrix.OnSurface S.carrier ν A := by
  constructor
  · rintro ⟨F, ν, hF, hA⟩
    exact ⟨⟨F, fun p => ν p, ν, hF, fun _ => rfl⟩, ν, hF.2.2.2.1, fun _ => rfl, hA⟩
  · rintro ⟨⟨F, N, μ, hμ, hN⟩, ν, hs, hν, hA⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hμ
    have h : ∀ p ∈ F, ν p = μ p := fun p hp => (hν ⟨p, hp⟩).trans (hN ⟨p, hp⟩).symm
    refine ⟨F, ν, ⟨h1, h2, h3, hs, fun p hp => h p hp ▸ h5 p hp, fun γ w hγ hw => ?_⟩, hA⟩
    rw [h _ (hγ 0 le_rfl)]
    exact h6 γ w hγ hw

/-- The normal has length one. -/
theorem norm_normal (S : SeifertSurface L) (p : S.carrier) : ‖S.normal p‖ = 1 := by
  obtain ⟨ν, hν, h⟩ := S.isOrientedSurface
  rw [← h]
  exact hν.2.2.2.2.1 p p.2

/-- The normal is orthogonal to the velocity of every curve in the surface, and where the curve
leaves the boundary with the velocity `w`, the frame of `w`, the normal and the velocity of the link
has no negative orientation: the link runs with the surface on its left, seen from the tip of the
normal. -/
theorem inner_normal (S : SeifertSurface L) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ s, 0 ≤ s → γ s ∈ S.carrier)
    (hw : HasDerivWithinAt γ w (Set.Ici 0) 0) :
    inner ℝ (S.normal ⟨γ 0, hγ 0 le_rfl⟩) w = 0 ∧ ∀ i t, γ 0 = L i t →
      0 ≤ (Matrix.of ![w.ofLp, (S.normal ⟨γ 0, hγ 0 le_rfl⟩).ofLp, (deriv (L i) t).ofLp]).det := by
  obtain ⟨ν, hν, h⟩ := S.isOrientedSurface
  rw [← h]
  exact hν.2.2.2.2.2 γ w hγ hw

/-! ### Images -/

section Image

variable (S : SeifertSurface L)
  {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
  (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
  (hS : S.carrier ⊆ φ.source) (hdet : ∀ p ∈ S.carrier, 0 < (fderiv ℝ φ p).det)
  (hL : ∀ i t, L' i t = φ (L i t))

include hφ hS in
/-- The normal of the image at `φ p` is a positive multiple of the vector whose inner product with
the image of every vector `w` is that of the normal at `p` with `w`.  So it is orthogonal to the
images of the tangent vectors, and points to the side of the image of the normal. -/
theorem exists_inner_normal_image (p : S.carrier) : ∃ c : ℝ, 0 < c ∧ ∀ w,
    inner ℝ ((S.image φ hφ hS hdet hL).normal ⟨φ p, p, p.2, rfl⟩) (fderiv ℝ φ p w) =
      c * inner ℝ (S.normal p) w := by
  have hp := hS p.2
  have hs : (φ.homeomorphOfImageSubsetSource hS rfl).symm ⟨φ p, p, p.2, rfl⟩ = p :=
    Subtype.ext (φ.left_inv hp)
  refine ⟨‖ContinuousLinearMap.adjoint (fderiv ℝ φ.symm (φ p)) (S.normal p)‖⁻¹,
    inv_pos.2 (norm_pos_iff.2 (SeifertImage.adjoint_ne_zero hφ hp (S.norm_normal p))), fun w => ?_⟩
  simp only [image, hs]
  rw [NormedSpace.normalize, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    Knot.fderiv_chart_symm_comp hφ hp]

/-- The image is homeomorphic to the surface: it has the same genus. -/
theorem isOfType_image {g b c : ℕ} (h : Surface.IsOfType S.carrier g b c) :
    Surface.IsOfType (S.image φ hφ hS hdet hL).carrier g b c :=
  h.of_homeomorph (φ.homeomorphOfImageSubsetSource hS rfl)

end Image

/-! ### Ambient isotopies -/

/-- The isotopy carries the surface to its image under the diffeomorphism at the time `1`. -/
theorem carrier_isotope (S : SeifertSurface L)
    (ψ : AmbientIsotopy (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    (S.isotope ψ).carrier = ψ.stage 1 '' S.carrier := rfl

/-- The isotopy keeps the normal orthogonal to the surface: its product with the image of a vector
`w` under the derivative is a positive multiple of the product of the original normal with `w`. -/
theorem exists_inner_normal_isotope (S : SeifertSurface L)
    (ψ : AmbientIsotopy (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (p : S.carrier) : ∃ c : ℝ, 0 < c ∧ ∀ w,
      inner ℝ ((S.isotope ψ).normal ⟨ψ.stage 1 p, p, p.2, rfl⟩) (fderiv ℝ (ψ.stage 1) p w) =
        c * inner ℝ (S.normal p) w :=
  S.exists_inner_normal_image _ _ _ _ p

/-- Example.  The shear `(x, y, z) ↦ (x, y, z + x)` carries the flat disc to the disc over the unit
disc in the plane `z = x`, and its normal is `(-1, 0, 1) / √2`. -/
theorem isotope_disc : (disc.isotope SeifertImage.shear).carrier =
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = x 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ∧
    ∀ p, (disc.isotope SeifertImage.shear).normal p = (√2)⁻¹ • !₂[-1, 0, 1] := by
  constructor
  · ext x
    constructor
    · rintro ⟨p, ⟨h2, h1⟩, rfl⟩
      simp [SeifertImage.shear_apply, h2, h1]
    · rintro ⟨h2, h1⟩
      refine ⟨(SeifertImage.shear.stage 1).symm x, ⟨?_, ?_⟩,
        (SeifertImage.shear.stage 1).right_inv x⟩
      · simp [SeifertImage.shear_symm_apply, h2]
      · simpa [SeifertImage.shear_symm_apply] using h1
  · intro q
    have hN : ContinuousLinearMap.adjoint (fderiv ℝ (SeifertImage.shear.stage 1).symm q)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = !₂[-1, 0, 1] := by
      refine ext_inner_right ℝ fun w => ?_
      have h : ((SeifertImage.shear.stage 1).symm :
          EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
            fun p => p + (-1 * p 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
        funext fun p => by simp [SeifertImage.shear_symm_apply, sub_eq_add_neg]
      rw [ContinuousLinearMap.adjoint_inner_left, h, SeifertImage.fderiv_shear,
        Knot.inner_fin_three, Knot.inner_fin_three]
      simp
      ring
    change NormedSpace.normalize (ContinuousLinearMap.adjoint
      (fderiv ℝ (SeifertImage.shear.stage 1).symm q)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = _
    rw [hN, NormedSpace.normalize, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
    norm_num

/-- The constant isotopy keeps every Seifert surface. -/
theorem carrier_isotope_refl (S : SeifertSurface L) : (S.isotope (.refl _ _)).carrier = S.carrier :=
  Set.image_id S.carrier

/-- The image under a composite of isotopies is the image of the image. -/
theorem carrier_isotope_trans (S : SeifertSurface L)
    (φ ψ : AmbientIsotopy (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    (S.isotope (φ.trans ψ)).carrier = ((S.isotope φ).isotope ψ).carrier :=
  (Set.image_congr fun x _ => Published2.AmbientIsotopyOperationsSanity.trans_stage φ ψ 1 x).trans
    (Set.image_comp (ψ.stage 1) (φ.stage 1) S.carrier)

end

end Published3.SeifertSurface
