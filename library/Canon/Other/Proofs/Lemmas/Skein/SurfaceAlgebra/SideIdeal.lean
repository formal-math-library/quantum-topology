import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# The skeins killed on one side of a thickened surface

A thickened surface that sits in a manifold, so that an embedding of the manifold squeezes it into
its lower half and the manifold off the upper half, makes the skeins killed in the manifold a left
ideal of the skein algebra of the surface; with upper and lower exchanged, a right ideal.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SkeinAlgebra

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {oF : ManifoldOrientation I F}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {V : Type*} [TopologicalSpace V] [T2Space V] [ChartedSpace H' V] [IsManifold J ∞ V]
  {oV : ManifoldOrientation J V} {R : Type*} [CommRing R] {A : Rˣ}
  {j : F × openUnitInterval → V} {e : V → V}
  {ν : ℝ → F × openUnitInterval → F × openUnitInterval}

omit [FiniteDimensional ℝ E] [T2Space V] [IsManifold J ∞ V] [FiniteDimensional ℝ E'] in
/-- The image of a link moved by a family of changes of the thickening, under a map that such a
family carries into the image of a half. -/
private lemma exists_moved_link {h' : F × openUnitInterval → F × openUnitInterval}
    (hj : ContMDiff (I.prod 𝓘(ℝ)) J ∞ j) (he : ContMDiff J J ∞ e)
    (hh' : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ h')
    (hν : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      fun q : ℝ × (F × openUnitInterval) => ν q.1 q.2)
    (hνi : ∀ s, Injective (ν s))
    (hνd : ∀ s p, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (ν s) p))
    (hν0 : ν 0 = id) (h : e ∘ j = j ∘ h' ∘ ν 1)
    (K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    ∃ K' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), K.IsIsotopic K' ∧
      tangentMap (I.prod 𝓘(ℝ)) J j '' (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) h' '' K'.support) =
        tangentMap J J e '' (tangentMap (I.prod 𝓘(ℝ)) J j '' K.support) := by
  have hν1 : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (ν 1) :=
    hν.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨K.map hν1 (hνi 1) (hνd 1), Relation.EqvGen.trans _ (K.map contMDiff_id injective_id
      (fun p => by rw [mfderiv_id]; exact injective_id)) _
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => by
        simp [FramedLink.map, tangentMap_id]; rfl)
      (.rel _ _ (K.isotopyStep_map_family hν hνi hνd hν0 rfl _ _ _ _ _ _)), ?_⟩
  rw [FramedLink.support_map, ← image_comp, ← image_comp, ← image_comp,
    ← tangentMap_comp (hj.mdifferentiable (by simp)) (hh'.mdifferentiable (by simp)),
    ← tangentMap_comp ((hj.comp hh').mdifferentiable (by simp)) (hν1.mdifferentiable (by simp)),
    ← tangentMap_comp (he.mdifferentiable (by simp)) (hj.mdifferentiable (by simp)), h]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] [T2Space V]
  [IsManifold J ∞ V] in
/-- Support of the image of an image under a map. -/
private lemma tangentMap_image_image (hj : ContMDiff (I.prod 𝓘(ℝ)) J ∞ j)
    {f : F × openUnitInterval → F × openUnitInterval}
    (hf : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ f)
    (S : Set (TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval))) :
    tangentMap (I.prod 𝓘(ℝ)) J (j ∘ f) '' S =
      tangentMap (I.prod 𝓘(ℝ)) J j '' (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) f '' S) := by
  rw [tangentMap_comp (hj.mdifferentiable (by simp)) (hf.mdifferentiable (by simp)), image_comp]

/-- If the manifold squeezes into the lower half and off the upper one, the skeins killed in it
are a left ideal. -/
theorem map_mul_eq_zero_of_squeeze_lower (hj : ContMDiff (I.prod 𝓘(ℝ)) J ∞ j) (hji : Injective j)
    (hjo : IsOrientationPreserving (thickeningOrientation oF) oV j) (he : ContMDiff J J ∞ e)
    (hei : Injective e) (heo : IsOrientationPreserving oV oV e)
    (hd : Disjoint (range (j ∘ raise)) (range e))
    (hν : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      fun q : ℝ × (F × openUnitInterval) => ν q.1 q.2)
    (hνi : ∀ s, Injective (ν s))
    (hνd : ∀ s p, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (ν s) p))
    (hν0 : ν 0 = id) (h : e ∘ j = j ∘ lower ∘ ν 1) (a : SkeinAlgebra oF R A)
    {x : SkeinAlgebra oF R A}
    (hx : SkeinModule.map R A hj hji hjo x = 0) :
    SkeinModule.map R A hj hji hjo (a * x) = 0 := by
  have hr := hj.comp (contMDiff_raise (I := I) (F := F))
  have hro : IsOrientationPreserving (thickeningOrientation oF) oV (j ∘ raise) :=
    hjo.comp (isOrientationPreserving_raise oF) (hj.mdifferentiable (by simp))
      (contMDiff_raise.mdifferentiable (by simp))
  let q : SkeinAlgebra oF R A →ₗ[R] SkeinModule oV R A := SkeinModule.map R A hj hji hjo
  let U : SkeinAlgebra oF R A →ₗ[R] SkeinModule oV R A →ₗ[R] SkeinModule oV R A :=
    SkeinModule.union₂ R A hr (hji.comp raise_injective) hro he hei heo hd
  have key : ∀ a x, q (a * x) = U a (q x) := by
    intro a x
    induction a using SkeinAlgebra.induction_on with
    | h0 => simp only [zero_mul, map_zero, LinearMap.zero_apply]
    | hadd a b ha hb => simp only [add_mul, map_add, LinearMap.add_apply, ha, hb]
    | hmk r L =>
    induction x using SkeinAlgebra.induction_on with
    | h0 => simp only [mul_zero, map_zero]
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hmk s K =>
    obtain ⟨K', hK, hs⟩ := exists_moved_link hj he contMDiff_lower hν hνi hνd hν0 h K
    simp only [smul_mul_smul_comm, map_smul, LinearMap.smul_apply, smul_smul]
    rw [mul_comm s r]
    congr 1
    conv_lhs => rw [mk_eq_of_isIsotopic oF R A hK, mk_mul_mk]
    show SkeinModule.map R A hj hji hjo (SkeinModule.mk _ R A _) = SkeinModule.union₂ R A hr
      (hji.comp raise_injective) hro he hei heo hd (SkeinModule.mk _ R A L)
      (SkeinModule.map R A hj hji hjo (SkeinModule.mk _ R A K))
    rw [SkeinModule.map_mk, SkeinModule.map_mk, SkeinModule.union₂_mk]
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    simp only [FramedLink.stack, FramedLink.support_map, FramedLink.support_union, image_union]
    rw [hs, tangentMap_image_image hj contMDiff_raise]
  exact (key a x).trans ((congrArg (U a) hx).trans (map_zero (U a)))

/-- If the manifold squeezes into the upper half and off the lower one, the skeins killed in it
are a right ideal. -/
theorem map_mul_eq_zero_of_squeeze_raise (hj : ContMDiff (I.prod 𝓘(ℝ)) J ∞ j) (hji : Injective j)
    (hjo : IsOrientationPreserving (thickeningOrientation oF) oV j) (he : ContMDiff J J ∞ e)
    (hei : Injective e) (heo : IsOrientationPreserving oV oV e)
    (hd : Disjoint (range e) (range (j ∘ lower)))
    (hν : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      fun q : ℝ × (F × openUnitInterval) => ν q.1 q.2)
    (hνi : ∀ s, Injective (ν s))
    (hνd : ∀ s p, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (ν s) p))
    (hν0 : ν 0 = id) (h : e ∘ j = j ∘ raise ∘ ν 1) {x : SkeinAlgebra oF R A}
    (hx : SkeinModule.map R A hj hji hjo x = 0) (a : SkeinAlgebra oF R A) :
    SkeinModule.map R A hj hji hjo (x * a) = 0 := by
  have hl := hj.comp (contMDiff_lower (I := I) (F := F))
  have hlo : IsOrientationPreserving (thickeningOrientation oF) oV (j ∘ lower) :=
    hjo.comp (isOrientationPreserving_lower oF) (hj.mdifferentiable (by simp))
      (contMDiff_lower.mdifferentiable (by simp))
  let q : SkeinAlgebra oF R A →ₗ[R] SkeinModule oV R A := SkeinModule.map R A hj hji hjo
  let U : SkeinModule oV R A →ₗ[R] SkeinAlgebra oF R A →ₗ[R] SkeinModule oV R A :=
    SkeinModule.union₂ R A he hei heo hl (hji.comp lower_injective) hlo hd
  have key : ∀ x a, q (x * a) = U (q x) a := by
    intro x a
    induction x using SkeinAlgebra.induction_on with
    | h0 => simp only [zero_mul, map_zero, LinearMap.zero_apply]
    | hadd a b ha hb => simp only [add_mul, map_add, LinearMap.add_apply, ha, hb]
    | hmk r K =>
    induction a using SkeinAlgebra.induction_on with
    | h0 => simp only [mul_zero, map_zero]
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hmk s L =>
    obtain ⟨K', hK, hs⟩ := exists_moved_link hj he contMDiff_raise hν hνi hνd hν0 h K
    simp only [smul_mul_smul_comm, map_smul, LinearMap.smul_apply, smul_smul]
    rw [mul_comm s r]
    congr 1
    conv_lhs => rw [mk_eq_of_isIsotopic oF R A hK, mk_mul_mk]
    show SkeinModule.map R A hj hji hjo (SkeinModule.mk _ R A _) = SkeinModule.union₂ R A he hei
      heo hl (hji.comp lower_injective) hlo hd
      (SkeinModule.map R A hj hji hjo (SkeinModule.mk _ R A K)) (SkeinModule.mk _ R A L)
    rw [SkeinModule.map_mk, SkeinModule.map_mk, SkeinModule.union₂_mk]
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    simp only [FramedLink.stack, FramedLink.support_map, FramedLink.support_union, image_union]
    rw [hs, tangentMap_image_image hj contMDiff_lower]
  exact (key x a).trans ((LinearMap.congr_fun (congrArg U hx) a).trans (LinearMap.map_zero₂ U a))

end Canon.SkeinAlgebra
