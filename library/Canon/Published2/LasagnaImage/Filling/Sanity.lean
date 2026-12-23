import Canon.Lasagna.Transport
import Canon.Lemmas.Links2.LasagnaImage.Inverse
import Canon.Published2.LasagnaImage.Filling

/-!
# Tests of the images of lasagna fillings
-/

namespace Published2.LasagnaImage.FillingSanity

open scoped Manifold ContDiff
open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*}
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {W'' : Type*}
  [TopologicalSpace W''] [ChartedSpace H'' W''] [IsManifold I'' ∞ W''] [T2Space W'']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'} {o'' : Manifold.Orientation I'' W''}
  {bd : Lasagna.OrientedFramedLink I W} {bd' : Lasagna.OrientedFramedLink I' W'}
  {bd'' : Lasagna.OrientedFramedLink I'' W''} {ι : Type} [Finite ι] {L : ι → Lasagna.SphereLink}

/-- The balls and the surface of the image of a filling are the images of its balls and of its
surface. -/
theorem isImageUnder_filling (Φ : W ≃ₘ^∞⟮I, I'⟯ W') (hΦ : o.Preserves o' Φ) (hbd : bd.IsMappedTo Φ bd')
    (F : Skein o bd L) : Lasagna.IsImageUnder Φ F.ball F.surface (filling Φ hΦ hbd F).ball
      (filling Φ hΦ hbd F).surface :=
  ⟨fun _ _ _ => rfl, rfl, rfl, rfl⟩

/-- The identity leaves a filling as it is. -/
theorem filling_refl (h : o.Preserves o (Diffeomorph.refl I W ∞))
    (hbd : bd.IsMappedTo (Diffeomorph.refl I W ∞) bd) (F : Skein o bd L) :
    filling (Diffeomorph.refl I W ∞) h hbd F = F := by
  have ht : ∀ p, tangentMap I I (Diffeomorph.refl I W ∞) p = p := fun p => by
    rw [Diffeomorph.coe_refl, tangentMap_id]
    rfl
  have h1 : ∀ S : Lasagna.Surface I W, surface (Diffeomorph.refl I W ∞) S = S := fun S =>
    Lasagna.Surface.ext (Set.image_id' _) (Set.image_id' _)
      ((Set.image_congr fun p _ => Prod.ext (ht p.1) (ht p.2)).trans (Set.image_id' _))
      ((Set.image_congr fun p _ => ht p).trans (Set.image_id' _))
  obtain ⟨b, S, -⟩ := F
  simp only [filling, h1]
  rfl

/-- The image under a composite is the image of the image. -/
theorem filling_trans (Φ : W ≃ₘ^∞⟮I, I'⟯ W') (Ψ : W' ≃ₘ^∞⟮I', I''⟯ W'') (hΦ : o.Preserves o' Φ)
    (hΨ : o'.Preserves o'' Ψ) (h : o.Preserves o'' (Φ.trans Ψ)) (hbd : bd.IsMappedTo Φ bd')
    (hbd' : bd'.IsMappedTo Ψ bd'') (hbd'' : bd.IsMappedTo (Φ.trans Ψ) bd'') (F : Skein o bd L) :
    filling (Φ.trans Ψ) h hbd'' F = filling Ψ hΨ hbd' (filling Φ hΦ hbd F) := by
  have ht : ∀ p, tangentMap I I'' (Φ.trans Ψ) p = tangentMap I' I'' Ψ (tangentMap I I' Φ p) := fun p =>
    tangentMap_comp_at p (Ψ.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _)
  have h1 : ∀ S : Lasagna.Surface I W, surface (Φ.trans Ψ) S = surface Ψ (surface Φ S) := fun S =>
    Lasagna.Surface.ext (Set.image_comp Ψ Φ _) (Set.image_comp Ψ Φ _)
      ((Set.image_congr fun p _ => Prod.ext (ht p.1) (ht p.2)).trans (Set.image_comp
        (Prod.map (tangentMap I' I'' Ψ) (tangentMap I' I'' Ψ)) _ _))
      ((Set.image_congr fun p _ => ht p).trans (Set.image_comp (tangentMap I' I'' Ψ) _ _))
  obtain ⟨b, S, -⟩ := F
  simp only [filling, h1]
  rfl

/-- A diffeomorphism of a manifold to itself carries a filling to its image, without reparametrising
the balls. -/
theorem isCarriedTo_filling (Φ : W ≃ₘ^∞⟮I, I⟯ W) (hΦ : o.Preserves o Φ)
    (hbd : bd.IsMappedTo Φ bd) (F : Skein o bd L) :
    Lasagna.IsCarriedTo Φ (Equiv.refl ι) (fun _ => Diffeomorph.refl _ _ _) F.ball L F.surface
      (filling Φ hΦ hbd F).ball L (filling Φ hΦ hbd F).surface := by
  have ht : ∀ K : Lasagna.SphereLink, K.IsMappedTo id K := fun K => by
    rw [Lasagna.OrientedFramedLink.IsMappedTo, tangentMap_id, Set.image_id, Set.image_id]
    exact ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, fun i => (Set.image_comp _ _ _).symm, fun _ _ => rfl,
    fun _ p => Manifold.Orientation.preservesAt_id _ p, fun i => ht (L i)⟩

/-- The translation of `ℝ⁴` by `c`. -/
def translation (c : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) where
  toEquiv := Equiv.addRight c
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

/-- Translations preserve orientation. -/
theorem preserves_translation (c : EuclideanSpace ℝ (Fin 4)) :
    (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) (translation c) :=
  fun p => by
  refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
  · have h : HasFDerivAt (translation c) (ContinuousLinearMap.id ℝ _) p := (hasFDerivAt_id p).add_const c
    rw [mfderiv_eq_fderiv, h.fderiv]
    rfl
  · simp [Manifold.Orientation.euclidean, Manifold.Orientation.ofModel]
    rfl

/-- The translation by `c` carries the unit ball about `0` to the unit ball about `c`. -/
theorem image_ball_translation (c : EuclideanSpace ℝ (Fin 4)) :
    (ball (translation c) (preserves_translation c) Lasagna.Ball.standard).image = closedBall c 1 := by
  refine (Set.image_comp (translation c) id _).trans ?_
  rw [Set.image_id]
  exact (Equiv.image_eq_preimage_symm (Equiv.addRight c) _).trans (by ext; simp [dist_eq_norm, sub_eq_add_neg])

end Published2.LasagnaImage.FillingSanity
