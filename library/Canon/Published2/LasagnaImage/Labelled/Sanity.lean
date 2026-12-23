import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Published2.LasagnaImage.Filling.Sanity
import Canon.Published2.LasagnaImage.Labelled

/-!
# Tests of the images of labelled lasagna fillings
-/

namespace Published2.LasagnaImage.LabelledSanity

open scoped Manifold ContDiff DirectSum

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type u}
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'}
  {bd : Lasagna.OrientedFramedLink I W} {bd' : Lasagna.OrientedFramedLink I' W'}
  {R : Type*} [CommRing R] {N : ℕ} {A : Lasagna.Theory R N}

/-- The image of a labelled filling has the bidegree of the filling. -/
theorem degree_labelledFilling (Φ : W ≃ₘ^∞⟮I, I'⟯ W') (hΦ : o.Preserves o' Φ) (hbd : bd.IsMappedTo Φ bd')
    (F : Lasagna.LabelledFilling A o bd) : (labelledFilling Φ hΦ hbd F).degree = F.degree :=
  congrArg (fun χ : ℤ => ∑ i, F.labelDegree i + (0, (1 - (N : ℤ)) * χ))
    (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      (Φ.toHomeomorph.image F.filling.surface.carrier)).symm

/-- The fillings of the second manifold of a given bidegree are the images of those of the first
one. -/
theorem image_labelledFillingEquiv (Φ : W ≃ₘ^∞⟮I, I'⟯ W') (hΦ : o.Preserves o' Φ)
    (hbd : bd.IsMappedTo Φ bd') (p : ℤ × ℤ) :
    labelledFillingEquiv (A := A) Φ hΦ hbd '' {F | F.degree = p} = {F | F.degree = p} := by
  rw [Equiv.image_eq_preimage_symm]
  ext F
  exact (degree_labelledFilling Φ.symm (preserves_symm hΦ) (isMappedTo_symm hbd) F).congr_left

/-- The bijection of the identity is the identity. -/
theorem labelledFillingEquiv_refl (h : o.Preserves o (Diffeomorph.refl I W ∞))
    (hbd : bd.IsMappedTo (Diffeomorph.refl I W ∞) bd) :
    labelledFillingEquiv (A := A) (Diffeomorph.refl I W ∞) h hbd = Equiv.refl _ :=
  Equiv.ext fun F => by
    change labelledFilling (Diffeomorph.refl I W ∞) h hbd F = F
    unfold labelledFilling
    rewrite [FillingSanity.filling_refl]
    rfl

/-- A diffeomorphism that is isotopic to the identity, the boundary being fixed, does not change the
class of a filling in the skein lasagna module. -/
theorem mk_labelledFilling (ψ : ℝ → W ≃ₘ^∞⟮I, I⟯ W)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => ψ q.1 q.2)) (h0 : ∀ x, ψ 0 x = x)
    (h1 : ∀ u, ∀ x ∈ I.boundary W, ψ u x = x) (ho : o.Preserves o (ψ 1)) (hbd : bd.IsMappedTo (ψ 1) bd)
    (F : Lasagna.LabelledFilling A o bd) :
    Lasagna.SkeinModule.mk (labelledFilling (ψ 1) ho hbd F) = Lasagna.SkeinModule.mk F := by
  refine ((Submodule.Quotient.eq _).2 (Submodule.subset_span (.inl (.inr ?_)))).symm
  refine ⟨F, labelledFilling (ψ 1) ho hbd F, ψ, Equiv.refl _, fun _ => Diffeomorph.refl _ _ _, hψ, h0, h1,
    FillingSanity.isCarriedTo_filling (ψ 1) ho hbd ({ F.filling with } : Skein o bd F.link),
    fun i => ?_, ?_⟩
  · exact congrArg (DirectSum.of (fun p => A.space (F.link i) p) (F.labelDegree i))
      (A.transport_refl' _ (F.link i) _ (F.labelDegree i) (F.label i)).symm
  · have h : (Lasagna.koszulSign (Equiv.refl (Fin F.numBalls)) F.labelDegree : ℤ) = 1 := by
      rw [Lasagna.koszulSign_refl, Units.val_one]
    exact congrArg (Finsupp.single F (1 : R) - ·) ((congrArg (· • Finsupp.single
      (labelledFilling (ψ 1) ho hbd F) (1 : R)) h).trans (one_smul ℤ _)).symm

end Published2.LasagnaImage.LabelledSanity
