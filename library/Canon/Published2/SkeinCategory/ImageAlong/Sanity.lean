/-
Tests for the image of a ribbon diagram under the track of an isotopy.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelStack
import Canon.Published2.SkeinCategory.IdentityDiagram
import Canon.Published2.SkeinCategory.ImageAlong
import Canon.RibbonGraph.Surface.Induced

/-!
# Tests for images of ribbon diagrams under isotopies of embeddings

The image of vertical ribbons is the traced ribbon tangle, and an isotopy that stands still gives
the image under an embedding. Translations of the plane move the points of a diagram at half the
height half of the way.
-/

namespace Published2.SkeinCategory.ImageAlongSanity

open CategoryTheory MonoidalCategory RibbonGraphB Set TopologicalSpace
open scoped ContDiff Manifold Topology

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] {U : Opens M} {V : Opens N} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Property. The image of the vertical ribbons over an object under the track of an isotopy is the
ribbon tangle that the isotopy traces out on the object. -/
theorem figure_imageAlong_identityDiagram (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (σ : ℝ → M → M)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun z : ℝ × M => σ z.1 z.2)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, σ t p ∈ U) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    (imageAlong (identityDiagram X) σ hσ hU hinj hdet).figure =
      (SurfaceDiagram.trace σ hσ hU hinj
        (fun t ht p hp => injective_of_det_pos (hdet t ht p hp)) X).figure :=
  SurfaceDiagram.figure_mapLevel_verticals ⟨hσ, hU, hinj, hdet⟩ X

/-- Property. For an isotopy that stands still at an embedding `f` the image of a diagram is its
image under the product of `f` with the identity of the line. -/
theorem figure_imageAlong_const (S : SurfaceDiagram U A B) (f : M → N)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    (imageAlong S (fun _ => f) (hf.comp contMDiff_snd) (fun _ _ => hV) (fun _ _ => hinj)
      fun _ _ => hdet).figure = S.figure.image f :=
  have h : IsEmbeddingIsotopy (fun _ => f) U V :=
    ⟨hf.comp contMDiff_snd, fun _ _ => hV, fun _ _ => hinj, fun _ _ => hdet⟩
  (S.figure_mapLevel h isLevelChange_time).trans (S.figure.map_eq_across (f := fun _ => f) (t := 0)
    fun _ => hf.mdifferentiableAt (by simp)).symm

/-- The translations of the plane along `(t, 0)`. -/
private noncomputable abbrev shift (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := p + (t, 0)

private theorem contMDiff_shift : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
    fun z : ℝ × ℝ × ℝ => shift z.1 z.2 :=
  contMDiff_plane_family_iff.2 (by fun_prop)

private theorem det_shift (t : ℝ) (p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (shift t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  exact one_pos.trans_eq LinearMap.det_id.symm

/-- At half the height it is half time. -/
private theorem time_half : SkeinCat.traced.time (1 / 2) = 1 / 2 := by
  have h := (expNegInvGlue.pos_of_pos (one_half_pos : (0 : ℝ) < 1 / 2)).ne'
  rw [SkeinCat.traced.time, show 3 * (1 / 2) - 1 = (1 / 2 : ℝ) by norm_num, Real.smoothTransition,
    sub_half, ← two_mul, div_mul_cancel_right₀ h, one_div]

/-- Value. The translations of the plane along `(t, 0)`, `t ∈ [0, 1]`, move a point of a diagram at
half the height by `(1 / 2, 0)`. -/
theorem add_half_mem_support {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    (S : SurfaceDiagram ⊤ A B) {p : ℝ × ℝ} (hp : (p, 1 / 2) ∈ S.support) :
    ((p + (1 / 2, 0), 1 / 2) : (ℝ × ℝ) × ℝ) ∈ (imageAlong S (V := (⊤ : Opens (ℝ × ℝ)))
      (fun t p => p + (t, 0)) contMDiff_shift (fun _ _ _ _ => trivial)
      (fun t _ => (add_left_injective ((t, 0) : ℝ × ℝ)).injOn)
      fun t _ p _ => det_shift t p).support := by
  have e : isotopyTrack shift (p, 1 / 2) = (p + (1 / 2, 0), 1 / 2) := by
    rw [isotopyTrack, time_half]
  rw [← e]
  rcases hp with h | h
  · obtain ⟨r, s, hs, h⟩ := mem_iUnion.1 h
    exact Or.inl (mem_iUnion.2 ⟨r, s, hs, congrArg (isotopyTrack shift) h⟩)
  · obtain ⟨c, q, hq, h⟩ := mem_iUnion.1 h
    exact Or.inr (mem_iUnion.2 ⟨c, q, hq, congrArg (isotopyTrack shift) h⟩)

end Published2.SkeinCategory.ImageAlongSanity
