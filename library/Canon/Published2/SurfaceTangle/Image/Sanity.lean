/-
Tests for the image of a tangle under a diffeomorphism of surfaces.
-/
import Canon.Lemmas.Skein.RelativeFramedLink.Shear
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Published2.SurfaceTangle.Image
import Canon.Skein.MullerFunctoriality

/-!
# Tests for the image of a tangle under a diffeomorphism of surfaces

* Taking images is functorial in the diffeomorphism, so it is a bijection of tangles; the image of
  the empty tangle is empty, and images of stacks are stacks.
* Two tangles are isotopic exactly when their images are, so that a diffeomorphism acts on isotopy
  classes.
* An orientation-preserving diffeomorphism carries skein triples to skein triples, and for tangles
  without states the image is that of the functoriality of Muller's skein algebra.
* Example: the image of an arc of the half-plane under a shear.
-/

namespace Published2.SurfaceTangle.ImageSanity

open scoped Manifold ContDiff
open Skein Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
  [ChartedSpace H' S'] [IsManifold I' ∞ S'] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {S'' : Type*} [TopologicalSpace S''] [ChartedSpace H'' S''] [IsManifold I'' ∞ S''] {L : Type*}
  (f : S ≃ₘ^∞⟮I, I'⟯ S') (g : S' ≃ₘ^∞⟮I', I''⟯ S'')

/-- The image of a tangle under the identity is the tangle. -/
theorem image_refl (T : SurfaceTangle I S L) : image (.refl I S ∞) T = T :=
  Subtype.ext (Prod.ext (image_id _) (funext fun _ => image_id _))

/-- The image under a composite is the image of the image. -/
theorem image_trans (T : SurfaceTangle I S L) : image (f.trans g) T = image g (image f T) :=
  Subtype.ext (Prod.ext (image_comp (Prod.map g id) (Prod.map f id) _)
    (funext fun _ => image_comp (Prod.map g id) (Prod.map f id) _))

/-- The point `(f x, t)` lies on the image of the tangle exactly when `(x, t)` lies on the
tangle. -/
theorem mem_image_iff (T : SurfaceTangle I S L) (x : S) (t : ℝ) :
    (f x, t) ∈ (image f T).1.1 ↔ (x, t) ∈ T.1.1 := by
  have hf : Function.Injective (Prod.map f (id : ℝ → ℝ)) :=
    f.injective.prodMap Function.injective_id
  exact hf.mem_set_image (a := (x, t))

/-- The end at the point `(f x, t)` of the image has the label of the end at `(x, t)`. -/
theorem mem_image_ends_iff (T : SurfaceTangle I S L) (l : L) (x : S) (t : ℝ) :
    (f x, t) ∈ (image f T).1.2 l ↔ (x, t) ∈ T.1.2 l := by
  have hf : Function.Injective (Prod.map f (id : ℝ → ℝ)) :=
    f.injective.prodMap Function.injective_id
  exact hf.mem_set_image (a := (x, t))

/-- The image of the empty tangle is the empty tangle. -/
theorem image_empty : image f (empty I S L) = empty I' S' L :=
  Subtype.ext (tangleImage_empty f)

/-- The image of a stack of two tangles is the stack of their images. -/
theorem image_stack (T T' : SurfaceTangle I S L) :
    image f (StatedTangle.stack T T') = StatedTangle.stack (image f T) (image f T') :=
  Subtype.ext (tangleImage_stack f T T' rfl rfl)

/-- Isotopic tangles have isotopic images. -/
theorem isIsotopic_image {T T' : SurfaceTangle I S L} (h : IsIsotopic T T') :
    IsIsotopic (image f T) (image f T') := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.image_diffeomorph f (f.image_boundary (by simp)) rfl rfl)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Two tangles are isotopic exactly when their images are isotopic. -/
theorem isIsotopic_image_iff {T T' : SurfaceTangle I S L} :
    IsIsotopic (image f T) (image f T') ↔ IsIsotopic T T' := by
  refine ⟨fun h => ?_, isIsotopic_image f⟩
  have h' := isIsotopic_image f.symm h
  rwa [← image_trans, ← image_trans, f.self_trans_symm, image_refl, image_refl] at h'

section Oriented

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {o : Manifold.Orientation I S}
  {o' : Manifold.Orientation I' S'}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- An orientation-preserving diffeomorphism is an inclusion of marked surfaces, when the boundary
points are marked. -/
theorem isMarkedInclusion (h : o.Preserves o' f) :
    IsMarkedInclusion o o' (I.boundary S) (I'.boundary S') f := by
  have hb (x : S) (hx : x ∈ I.boundary S) : f x ∈ I'.boundary S' :=
    f.image_boundary (by simp) ▸ mem_image_of_mem f hx
  refine ⟨f.contMDiff, f.injective, h, hb, fun x _ => hb x, fun x hx y hy hxy => ?_⟩
  have hc (x : S) (hx : x ∈ I.boundary S) :
      f '' connectedComponentIn (I.boundary S) x = connectedComponentIn (I'.boundary S') (f x) := by
    rw [← f.image_boundary (by simp)]
    exact f.toHomeomorph.image_connectedComponentIn hx
  exact f.injective.image_injective ((hc x hx).trans (hxy.trans (hc y hy).symm))

/-- For tangles without states the image is the one that defines the functoriality of Muller's skein
algebra. -/
theorem image_eq_markedTangle_image (h : o.Preserves o' f) (T : SurfaceTangle I S Unit) :
    image f T = Skein.MarkedTangle.image (isMarkedInclusion f h) T :=
  rfl

/-- An orientation-preserving diffeomorphism carries a tangle with a crossing and its two smoothings
to a tangle with a crossing and its two smoothings. -/
theorem isSkeinTriple_image (h : o.Preserves o' f) {T₁ T₂ T₃ : SurfaceTangle I S L}
    (hT : StatedTangle.IsSkeinTriple o T₁ T₂ T₃) :
    StatedTangle.IsSkeinTriple o' (image f T₁) (image f T₂) (image f T₃) :=
  have hf := isMarkedInclusion f h
  hT.of_tangleImage hf.contMDiff hf.injective hf.preserves hf.mapsTo hf.boundary hf.component rfl
    rfl rfl

end Oriented

/-- **An arc of the half-plane under a shear.**  The arc stands over the curve
`t ↦ (t (1 - t), t)` and its height runs from `2` to `0`; its image under the shear
`(x, y) ↦ (x, y + σ x)` stands over the curve `t ↦ (t (1 - t), t + σ t (1 - t))`, at the same
heights. -/
theorem image_shear_uTurn (σ : ℝ) (ε₀ ε₁ : ℤˣ) :
    (image (Arch.shearDiffeo σ) (uTurnTangle 2 0 (by norm_num) ε₀ ε₁)).1.1 =
      {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧
        q.1.val 1 = t + σ * (t * (1 - t)) ∧ |q.2 - (2 - 2 * t)| ≤ 1 / 2} := by
  ext ⟨x, z⟩
  obtain ⟨y, rfl⟩ : ∃ y, Arch.shearDiffeo σ y = x := (Arch.shearDiffeo σ).surjective x
  refine (mem_image_iff _ _ y z).trans ?_
  rw [uTurnTangle_bands]
  simp only [mem_ofPred_eq, Arch.shearDiffeo_val]
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun h0 => ?_
  change _ ∧ _ ↔ y.val 1 + σ * y.val 0 = _ ∧ _
  rw [h0, add_left_inj, show (2 : ℝ) + (0 - 2) * t = 2 - 2 * t by ring]

end Published2.SurfaceTangle.ImageSanity
