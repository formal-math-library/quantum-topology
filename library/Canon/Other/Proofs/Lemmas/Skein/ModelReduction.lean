import Canon.Other.Proofs.Lemmas.Manifold.Recharting
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Skein algebras of surfaces of finite type over any model

An orientation preserving diffeomorphism induces an isomorphism of skein algebras. A surface of
finite type, whatever its model with corners, has no boundary and is diffeomorphic to a surface
with charts in the plane whose underlying type is a closed surface minus finitely many points; so
its skein algebra is that of such a surface.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F']
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J F'}

omit [IsManifold I ∞ F] [IsManifold J ∞ F'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The differential of a left inverse undoes the differential. -/
theorem differential_apply_of_leftInverse {f : F → F'} {g : F' → F} (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff J I ∞ g) (hgf : ∀ x, g (f x) = x) (x : F) (v : E) :
    differential J I g (f x) (differential I J f x v) = v := by
  have h := mfderiv_comp x (hg.mdifferentiable (by simp) (x := f x))
    (hf.mdifferentiable (by simp) (x := x))
  rw [show g ∘ f = id from funext hgf, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

omit [IsManifold I ∞ F] [IsManifold J ∞ F'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A smooth map with a smooth inverse has bijective differentials. -/
theorem differential_bijective_of_inverse {f : F → F'} {g : F' → F} (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff J I ∞ g) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (x : F) :
    Function.Bijective (differential I J f x) :=
  ⟨Function.LeftInverse.injective (differential_apply_of_leftInverse hf hg hgf x),
    Function.RightInverse.surjective fun v => by
      have h := differential_apply_of_leftInverse hg hf hfg (f x) v
      rwa [hgf] at h⟩

/-- The inverse of an orientation preserving diffeomorphism preserves orientation. -/
theorem IsOrientationPreserving.of_inverse {f : F → F'} {g : F' → F}
    (hfo : IsOrientationPreserving o o' f) (hf : ContMDiff I J ∞ f) (hg : ContMDiff J I ∞ g)
    (hfg : ∀ y, f (g y) = y) : IsOrientationPreserving o' o g := by
  intro y
  have h := hfo (g y)
  rw [hfg] at h
  exact h.symm fun v => differential_apply_of_leftInverse hg hf hfg y v

namespace SkeinAlgebra

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Pushing along an embedding and then along a left inverse of it gives the identity. -/
theorem map_map_of_leftInverse {f : F → F'} {g : F' → F} (hf : ContMDiff I J ∞ f)
    (hfi : Function.Injective f) (hfo : IsOrientationPreserving o o' f)
    (hg : ContMDiff J I ∞ g) (hgi : Function.Injective g)
    (hgo : IsOrientationPreserving o' o g) (hgf : ∀ x, g (f x) = x) (x : SkeinAlgebra o R A) :
    SkeinAlgebra.inducedMap R A hg hgi hgo (SkeinAlgebra.inducedMap R A hf hfi hfo x) = x := by
  induction x using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r L =>
    rw [map_smul, map_smul, inducedMap_mk, inducedMap_mk]
    refine congrArg (r • ·) (mk_eq_of_isIsotopic o R A
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_))
    have hcomp : Prod.map g id ∘ Prod.map f (id : openUnitInterval → openUnitInterval) = id :=
      funext fun p => Prod.ext (hgf p.1) rfl
    refine Eq.trans ?_ (tangentMap_comp_at _
      ((Skein.contMDiff_thicken hg).mdifferentiable (by simp) _)
      ((Skein.contMDiff_thicken hf).mdifferentiable (by simp) _))
    rw [hcomp, tangentMap_id]
    rfl

/-- An orientation preserving diffeomorphism induces an isomorphism of skein algebras. -/
def mapEquiv {f : F → F'} {g : F' → F} (hf : ContMDiff I J ∞ f) (hg : ContMDiff J I ∞ g)
    (hfo : IsOrientationPreserving o o' f) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) :
    SkeinAlgebra o R A ≃ₐ[R] SkeinAlgebra o' R A :=
  AlgEquiv.ofAlgHom (inducedMap R A hf (Function.LeftInverse.injective hgf) hfo)
    (inducedMap R A hg (Function.LeftInverse.injective hfg) (hfo.of_inverse hf hg hfg))
    (AlgHom.ext fun y => map_map_of_leftInverse R A hg (Function.LeftInverse.injective hfg)
      (hfo.of_inverse hf hg hfg) hf (Function.LeftInverse.injective hgf) hfo hfg y)
    (AlgHom.ext fun x => map_map_of_leftInverse R A hf (Function.LeftInverse.injective hgf) hfo hg
      (Function.LeftInverse.injective hfg) (hfo.of_inverse hf hg hfg) hgf x)

/-- The map induced by an embedding takes the flat lift of a simple closed curve to that of the
image curve. -/
theorem map_mk_flatLift {f : F → F'} (hf : ContMDiff I J ∞ f) (hfi : Function.Injective f)
    (hfo : IsOrientationPreserving o o' f) (γ : SimpleClosedCurve I F)
    (γ' : SimpleClosedCurve J F') (hγ : ∀ t, γ' t = f (γ t)) :
    inducedMap R A hf hfi hfo (mk o R A γ.flatLift) = mk o' R A γ'.flatLift := by
  rw [inducedMap_mk]
  refine mk_eq_of_isIsotopic o' R A
    (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_)
  have hd : MDifferentiableAt I J f (γ t) := hf.mdifferentiable (by simp) _
  show γ'.flatBand t = tangentMap (I.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) (Prod.map f id) (γ.flatBand t)
  simp only [SimpleClosedCurve.flatBand]
  rw [show γ'.toFun t = f (γ.toFun t) from hγ t]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show ((0 : E'), (1 : ℝ)) = mfderiv (I.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) (Prod.map f id)
    (γ t, middleHeight) ((0 : E), (1 : ℝ))
  rw [mfderiv_prodMap hd mdifferentiableAt_id, mfderiv_id]
  exact Prod.ext (map_zero (mfderiv I J f (γ t))).symm rfl

end SkeinAlgebra

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] [IsManifold J ∞ F'] in
/-- The image of a simple closed curve under a diffeomorphism is a simple closed curve. -/
theorem SimpleClosedCurve.exists_image {f : F → F'} {g : F' → F} (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff J I ∞ g) (hgf : ∀ x, g (f x) = x) (γ : SimpleClosedCurve I F) :
    ∃ γ' : SimpleClosedCurve J F', ∀ t, γ' t = f (γ t) := by
  refine ⟨⟨f ∘ γ.toFun, hf.comp γ.contMDiff_toFun, γ.periodic.comp f,
    fun s t h => γ.injective_mod s t ((Function.LeftInverse.injective hgf) h), fun t h => ?_⟩,
    fun t => rfl⟩
  rw [mfderiv_comp t (hf.mdifferentiable (by simp) _)
    (γ.contMDiff_toFun.mdifferentiable (by simp) _)] at h
  refine γ.immersion t ?_
  have := differential_apply_of_leftInverse hf hg hgf (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ.toFun t (1 : ℝ))
  rw [show differential I J f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ.toFun t (1 : ℝ)) = 0 from h, map_zero]
    at this
  exact this.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Every point of a surface of finite type is an interior point, whatever the model. -/
theorem IsFiniteTypeSurface.isInteriorPoint [FiniteDimensional ℝ E] (h : IsFiniteTypeSurface I F)
    (x : F) : I.IsInteriorPoint x := by
  obtain ⟨-, S, _, _, _, _, _, -, V, ⟨e⟩⟩ := h
  refine isInteriorPoint_of_mem_manifoldInterior (n := 2) ?_
  let U : TopologicalSpace.Opens S := ⟨(V : Set S)ᶜ, V.finite_toSet.isClosed.isOpen_compl⟩
  rw [← (show F ≃ₜ U from e).injective.mem_set_image, image_manifoldInterior,
    manifoldInterior_eq_univ_of_chartedSpace]
  exact mem_univ _

/-- A surface of finite type, whatever its model with corners, is diffeomorphic to a surface of
finite type with charts in the plane on a type in `Type`; the skein algebras of the two are
isomorphic by the map induced by the diffeomorphism, for every ring and parameter. -/
theorem IsFiniteTypeSurface.exists_plane_model (o : ManifoldOrientation I F)
    (h : IsFiniteTypeSurface I F) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (o₀ : ManifoldOrientation (𝓡 2) X) (f : X → F) (g : F → X),
      IsFiniteTypeSurface (𝓡 2) X ∧ ContMDiff (𝓡 2) I ∞ f ∧ ContMDiff I (𝓡 2) ∞ g ∧
        (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧ IsOrientationPreserving o₀ o f ∧
        ∀ (R : Type*) [CommRing R] (A : Rˣ),
          Nonempty (SkeinAlgebra o₀ R A ≃ₐ[R] SkeinAlgebra o R A) := by
  have hint := h.isInteriorPoint
  obtain ⟨hE, S, _, _, hc, ht, hcon, ho, V, ⟨e⟩⟩ := h
  let X : Type := ((V : Set S)ᶜ : Set S)
  let φ : X ≃ₜ F := e.symm
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  have : SecondCountableTopology S := ho.1.secondCountable
  have : SecondCountableTopology X :=
    inferInstanceAs (SecondCountableTopology ((V : Set S)ᶜ : Set S))
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X := rechartedSpace φ hint L
  have : IsManifold (𝓡 2) ∞ X := isManifold_rechartedSpace φ hint L
  obtain ⟨hf, hg⟩ := contMDiff_rechartedSpace φ hint L
  have hgf : ∀ x, φ.symm (φ x) = x := φ.symm_apply_apply
  have hfg : ∀ y, φ (φ.symm y) = y := φ.apply_symm_apply
  let o₀ : ManifoldOrientation (𝓡 2) X :=
    o.comap φ (hf.of_le (by simp)) (differential_bijective_of_inverse hf hg hgf hfg)
  have hfo : IsOrientationPreserving o₀ o φ := o.isOrientationPreserving_comap _ _ _
  exact ⟨X, inferInstance, inferInstanceAs (T2Space ((V : Set S)ᶜ : Set S)), inferInstance,
    inferInstance, inferInstance, o₀, φ, φ.symm,
    ⟨finrank_euclideanSpace_fin, S, inferInstance, inferInstance, hc, ht, hcon, ho, V,
      ⟨Homeomorph.refl _⟩⟩, hf, hg, hgf, hfg, hfo,
    fun R _ A => ⟨SkeinAlgebra.mapEquiv R A hf hg hfo hgf hfg⟩⟩

end Canon
