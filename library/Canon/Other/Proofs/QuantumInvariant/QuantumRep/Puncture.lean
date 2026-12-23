import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Skein.Curves

/-!
# Punctured surfaces

A closed surface with a finite set of marked points is used as the punctured surface that remains
when the points are removed. The diffeomorphisms that carry the marked points onto themselves act
on it, and carry a loop around a puncture to a loop around the image puncture.
-/

noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace H M]

/-- The surface with the points of `P` removed.


-/
def puncturedOpens (P : Finset M) : Opens M :=
  ⟨(P : Set M)ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩

section Action

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {o : ManifoldOrientation I M} {P : Finset M}

omit [T1Space M] in
lemma apply_mem_iff (f : markedDiffeomorphismGroup o (P : Set M)) (x : M) :
    (f : M ≃ₜ M) x ∈ (P : Set M) ↔ x ∈ (P : Set M) := by
  have h := (f : M ≃ₜ M).injective.mem_set_image (s := (P : Set M)) (a := x)
  rwa [f.2.2.2] at h

/-- A diffeomorphism that carries `P` onto itself, as a map of the punctured surface. -/
def puncturedMap (f : markedDiffeomorphismGroup o (P : Set M)) (x : puncturedOpens P) :
    puncturedOpens P :=
  ⟨(f : M ≃ₜ M) x, fun h => x.2 ((apply_mem_iff f x).1 h)⟩

lemma puncturedMap_one :
    puncturedMap (1 : markedDiffeomorphismGroup o (P : Set M)) = id :=
  rfl

lemma puncturedMap_mul (f g : markedDiffeomorphismGroup o (P : Set M)) :
    puncturedMap (f * g) = puncturedMap f ∘ puncturedMap g :=
  rfl

lemma contMDiff_puncturedMap (f : markedDiffeomorphismGroup o (P : Set M)) :
    ContMDiff I I ∞ (puncturedMap f) :=
  (ContMDiff.subtypeVal_comp_iff (puncturedOpens P) _).1 (f.2.1.1.comp contMDiff_subtype_val)

lemma injective_puncturedMap (f : markedDiffeomorphismGroup o (P : Set M)) :
    Function.Injective (puncturedMap f) := fun _ _ h =>
  Subtype.ext ((f : M ≃ₜ M).injective (congrArg Subtype.val h))

lemma isOrientationPreserving_puncturedMap (f : markedDiffeomorphismGroup o (P : Set M)) :
    IsOrientationPreserving (o.restrict (puncturedOpens P)) (o.restrict (puncturedOpens P))
      (puncturedMap f) := fun x => by
  have hval := o.isOrientationPreserving_restrict (puncturedOpens P)
  have hd : differential I I (Subtype.val : puncturedOpens P → M) (puncturedMap f x) ∘L
      differential I I (puncturedMap f) x =
      differential I I (f : M ≃ₜ M) (x : M) ∘L
        differential I I (Subtype.val : puncturedOpens P → M) x :=
    ((mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_puncturedMap f).mdifferentiableAt (by simp))).symm).trans
      (mfderiv_comp (f := (Subtype.val : puncturedOpens P → M)) (g := ((f : M ≃ₜ M) : M → M)) x
        (f.2.1.1.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)))
  refine PreservesOrientation.of_comp_left (hval (puncturedMap f x)) ?_
  have h := (hval x).comp (f.2.2.1 (x : M))
  rw [← ContinuousLinearMap.toLinearMap_comp] at h ⊢
  rw [hd]
  exact h

/-- The image of a simple closed curve of the punctured surface under a diffeomorphism. -/
def mapCurve (f : markedDiffeomorphismGroup o (P : Set M))
    (γ : SimpleClosedCurve I (puncturedOpens P)) : SimpleClosedCurve I (puncturedOpens P) where
  toFun := puncturedMap f ∘ γ.toFun
  contMDiff_toFun := (contMDiff_puncturedMap f).comp γ.contMDiff_toFun
  periodic t := congrArg (puncturedMap f) (γ.periodic t)
  injective_mod s t h := γ.injective_mod s t (injective_puncturedMap f h)
  immersion t h := γ.immersion t <|
    (isOrientationPreserving_puncturedMap f (γ t)).bijective.injective <| by
      rw [mfderiv_comp t ((contMDiff_puncturedMap f).mdifferentiableAt (by simp))
        (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h
      exact h.trans (map_zero _).symm

/-- A diffeomorphism carries loops around a puncture to loops around its image. -/
lemma isPeripheralAt_mapCurve {p : M} {γ : SimpleClosedCurve I (puncturedOpens P)}
    (h : γ.IsPeripheralAt p) (f : markedDiffeomorphismGroup o (P : Set M)) :
    (mapCurve f γ).IsPeripheralAt ((f : M ≃ₜ M) p) := by
  obtain ⟨d, hd, hdγ, hdP⟩ := h
  refine ⟨(f : M ≃ₜ M) ∘ d, (f : M ≃ₜ M).isEmbedding.comp hd, ?_, ?_⟩
  · rw [Set.image_comp, hdγ, SimpleClosedCurve.range, SimpleClosedCurve.range,
      QuantumRep.mapCurve, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
    rfl
  · simp only [puncturedOpens, Opens.coe_mk, sdiff_compl] at hdP ⊢
    rw [Set.range_comp]
    have h' := Set.image_inter (s := Set.range d) (t := (P : Set M)) (f : M ≃ₜ M).injective
    rw [f.2.2.2] at h'
    simpa [Set.inf_eq_inter, hdP] using h'.symm.trans (congrArg ((f : M ≃ₜ M) '' ·) hdP)

end Action

end Canon.QuantumRep

end
