import Canon.Other.Proofs.Lemmas.QuantumInvariant.Thickening
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map
import Mathlib.Algebra.Algebra.Equiv

/-!
# The action of mapping classes on the skein algebra

Isotopic diffeomorphisms induce the same map of skein algebras, so the mapping class group of an
open surface acts on the skein algebra by algebra automorphisms.

## Main definitions

* `Canon.QuantumRep.skeinAction`: the action.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- Two pairs of maps with the same composite induce the same composite of skein algebra maps. -/
theorem SkeinAlgebra.map_map_eq {E E' E₁ E₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H H' H₁ H₂ : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H₁]
    [TopologicalSpace H₂]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {I₁ : ModelWithCorners ℝ E₁ H₁}
    {I₂ : ModelWithCorners ℝ E₂ H₂}
    {F F' F₁ F₂ : Type*} [TopologicalSpace F] [TopologicalSpace F'] [TopologicalSpace F₁]
    [TopologicalSpace F₂] [ChartedSpace H F] [ChartedSpace H' F'] [ChartedSpace H₁ F₁]
    [ChartedSpace H₂ F₂] [IsManifold I ∞ F] [IsManifold J ∞ F'] [IsManifold I₁ ∞ F₁]
    [IsManifold I₂ ∞ F₂]
    {o : ManifoldOrientation I F} {o' : ManifoldOrientation J F'} {o₁ : ManifoldOrientation I₁ F₁}
    {o₂ : ManifoldOrientation I₂ F₂} {R : Type*} [CommRing R] {A : Rˣ}
    {f : F₁ → F'} {g : F → F₁} {f' : F₂ → F'} {g' : F → F₂}
    (hf : ContMDiff I₁ J ∞ f) (hfi : Function.Injective f)
    (hfo : IsOrientationPreserving o₁ o' f) (hg : ContMDiff I I₁ ∞ g)
    (hgi : Function.Injective g) (hgo : IsOrientationPreserving o o₁ g)
    (hf' : ContMDiff I₂ J ∞ f') (hfi' : Function.Injective f')
    (hfo' : IsOrientationPreserving o₂ o' f') (hg' : ContMDiff I I₂ ∞ g')
    (hgi' : Function.Injective g') (hgo' : IsOrientationPreserving o o₂ g')
    (h : f ∘ g = f' ∘ g') (x : SkeinAlgebra o R A) :
    SkeinAlgebra.inducedMap R A hf hfi hfo (SkeinAlgebra.inducedMap R A hg hgi hgo x) =
      SkeinAlgebra.inducedMap R A hf' hfi' hfo' (SkeinAlgebra.inducedMap R A hg' hgi' hgo' x) := by
  induction x using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hmk r L =>
    simp only [map_smul, SkeinAlgebra.inducedMap_mk]
    refine congrArg (r • ·) (SkeinAlgebra.mk_eq_of_isIsotopic o' R A (.rel _ _
      (.of_band_eq (Equiv.refl _) (fun _ => false) fun i t => ?_)))
    show tangentMap _ _ (Prod.map f' id) (tangentMap _ _ (Prod.map g' id) (L.band i t)) =
      tangentMap _ _ (Prod.map f id) (tangentMap _ _ (Prod.map g id) (L.band i t))
    erw [← tangentMap_comp_at (L.band i t)
        ((Skein.contMDiff_thicken hf).mdifferentiableAt (by simp))
        ((Skein.contMDiff_thicken hg).mdifferentiableAt (by simp)),
      ← tangentMap_comp_at (L.band i t)
        ((Skein.contMDiff_thicken hf').mdifferentiableAt (by simp))
        ((Skein.contMDiff_thicken hg').mdifferentiableAt (by simp))]
    rw [Prod.map_comp_map, Prod.map_comp_map, h]

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The action of diffeomorphisms on the skein algebra. -/
def skeinMap : markedDiffeomorphismGroup o (∅ : Set F) →*
    (SkeinAlgebra o R A →ₐ[R] SkeinAlgebra o R A) where
  toFun φ := SkeinAlgebra.inducedMap R A φ.2.1.1 (φ : F ≃ₜ F).injective φ.2.2.1
  map_one' := AlgHom.ext fun x => SkeinAlgebra.map_id_apply x
  map_mul' φ ψ := AlgHom.ext fun x => SkeinAlgebra.map_comp_apply φ.2.1.1
    (φ : F ≃ₜ F).injective φ.2.2.1 ψ.2.1.1 (ψ : F ≃ₜ F).injective ψ.2.2.1 x

/-- The action of mapping classes on the skein algebra. -/
def skeinAction : MappingClassGroup o (∅ : Set F) →*
    (SkeinAlgebra o R A ≃ₐ[R] SkeinAlgebra o R A) :=
  QuotientGroup.lift _ ((AlgEquiv.algHomUnitsEquiv R _).toMonoidHom.comp
    (skeinMap o R A).toHomUnits) fun φ hφ => by
    refine MonoidHom.mem_ker.2 (AlgEquiv.ext fun x => ?_)
    exact SkeinAlgebra.map_apply_of_isSmoothlyIsotopicToId φ.2.1.1 (φ : F ≃ₜ F).injective
      φ.2.2.1 hφ x

theorem skeinAction_mk_apply (φ : markedDiffeomorphismGroup o (∅ : Set F))
    (x : SkeinAlgebra o R A) :
    skeinAction o R A (MappingClassGroup.mk o ∅ φ) x =
      SkeinAlgebra.inducedMap R A φ.2.1.1 (φ : F ≃ₜ F).injective φ.2.2.1 x :=
  rfl

end QuantumRep

end Canon

end
