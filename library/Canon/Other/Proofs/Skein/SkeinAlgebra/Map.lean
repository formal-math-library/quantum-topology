import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# Homomorphisms of skein algebras induced by embeddings of surfaces
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F']
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J F'} {f : F → F'}

namespace Skein

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] [IsManifold J ∞ F'] in
lemma contMDiff_thicken (hf : ContMDiff I J ∞ f) :
    ContMDiff (I.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) ∞
      (Prod.map f id : F × openUnitInterval → F' × openUnitInterval) :=
  hf.prodMap contMDiff_id

lemma isOrientationPreserving_thicken (hf : ContMDiff I J ∞ f)
    (ho : IsOrientationPreserving o o' f) :
    IsOrientationPreserving (thickeningOrientation o) (thickeningOrientation o')
      (Prod.map f id : F × openUnitInterval → F' × openUnitInterval) :=
  ho.prodMap (isOrientationPreserving_id heightOrientation) (hf.mdifferentiable (by simp))
    mdifferentiable_id

end Skein

open Skein

namespace SkeinAlgebra

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The linear map of skein algebras induced by an orientation preserving embedding. -/
def mapLinear (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o' R A :=
  SkeinModule.map R A (contMDiff_thicken hf) (hinj.prodMap Function.injective_id)
    (isOrientationPreserving_thicken hf ho)

lemma mapLinear_mk (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    mapLinear R A hf hinj ho (mk o R A L) = mk o' R A (L.map (contMDiff_thicken hf)
      (hinj.prodMap Function.injective_id)
      (isOrientationPreserving_thicken hf ho).injective_mfderiv) :=
  SkeinModule.map_mk ..

lemma mapLinear_mul (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) (x y : SkeinAlgebra o R A) :
    mapLinear R A hf hinj ho (x * y) = mapLinear R A hf hinj ho x * mapLinear R A hf hinj ho y := by
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [add_mul, ha, hb]
  | hmk r L =>
  induction y using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, mul_add, ha, hb]
  | hmk s K =>
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, mk_mul_mk, mapLinear_mk]
  congr 2
  refine mk_eq_of_isIsotopic o' R A (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) ?_)
  have hd : MDifferentiable (I.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ))
      (Prod.map f id : F × openUnitInterval → F' × openUnitInterval) :=
    (contMDiff_thicken hf).mdifferentiable (by simp)
  have him := (isOrientationPreserving_thicken hf ho).injective_mfderiv
  have hpi := hinj.prodMap (Function.injective_id (α := openUnitInterval))
  refine Fin.addCases (m := L.numComponents) (n := K.numComponents) (fun i => ?_) fun i => ?_
  · funext t
    refine (congrFun (FramedLink.stack_band_left (L.map (contMDiff_thicken hf) hpi him)
      (K.map (contMDiff_thicken hf) hpi him) i) t).trans (Eq.trans ?_
      (congrArg (tangentMap (I.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ))
        (Prod.map f id : F × openUnitInterval → F' × openUnitInterval))
        (congrFun (FramedLink.stack_band_left L K i) t)).symm)
    exact (tangentMap_comp_at _ (contMDiff_raise.mdifferentiable (by simp) _) (hd _)).symm.trans
      (tangentMap_comp_at _ (hd _) (contMDiff_raise.mdifferentiable (by simp) _))
  · funext t
    refine (congrFun (FramedLink.stack_band_right (L.map (contMDiff_thicken hf) hpi him)
      (K.map (contMDiff_thicken hf) hpi him) i) t).trans (Eq.trans ?_
      (congrArg (tangentMap (I.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ))
        (Prod.map f id : F × openUnitInterval → F' × openUnitInterval))
        (congrFun (FramedLink.stack_band_right L K i) t)).symm)
    exact (tangentMap_comp_at _ (contMDiff_lower.mdifferentiable (by simp) _) (hd _)).symm.trans
      (tangentMap_comp_at _ (hd _) (contMDiff_lower.mdifferentiable (by simp) _))

/-- The algebra homomorphism induced by an orientation preserving embedding `f` of surfaces: a link
goes to its image under `f × id`. It is the only algebra homomorphism with this property
(`SkeinAlgebra.IsInducedMap`); an embedding is an injective smooth map preserving orientation. -/
def inducedMap (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) : SkeinAlgebra o R A →ₐ[R] SkeinAlgebra o' R A :=
  AlgHom.ofLinearMap (mapLinear R A hf hinj ho)
    (by
      rw [one_eq_mk, mapLinear_mk, one_eq_mk]
      exact mk_eq_of_isIsotopic o' R A
        (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => i.elim0))
    (mapLinear_mul R A hf hinj ho)

theorem inducedMap_mk (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    inducedMap R A hf hinj ho (mk o R A L) = mk o' R A (L.map (contMDiff_thicken hf)
      (hinj.prodMap Function.injective_id)
      (isOrientationPreserving_thicken hf ho).injective_mfderiv) :=
  mapLinear_mk R A hf hinj ho L

end SkeinAlgebra

end Canon
