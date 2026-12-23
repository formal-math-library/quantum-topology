import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PuncturePolar
import Canon.Other.Proofs.Lemmas.Skein.MarkedOrderCharacter

/-!
# Windows from immersions of the plane

An injective immersion of the plane in the interior, away from the marked points, is a planar
window, possibly after the two coordinates are interchanged.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The plane with its coordinates interchanged. -/
def swapPlane (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Canon.planePoint (z 1) (z 0)

@[simp] lemma swapPlane_swapPlane (z : EuclideanSpace ℝ (Fin 2)) : swapPlane (swapPlane z) = z := by
  ext i; fin_cases i <;> simp [swapPlane]

lemma contDiff_swapPlane : ContDiff ℝ ∞ swapPlane :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_planePoint
    (contDiff_euclidean.1 contDiff_id 1).contDiffAt (contDiff_euclidean.1 contDiff_id 0).contDiffAt

/-- The images of the unit vectors are a positive frame exactly where an immersion of the plane
preserves orientations. -/
lemma isPositiveFrame_iff_preservesOrientationAt {ψ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    {z : EuclideanSpace ℝ (Fin 2)}
    (himm : Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) ψ z)) :
    IsPositiveFrame (ψ z) (mfderiv (𝓡 2) (𝓡∂ 2) ψ z (EuclideanSpace.single 0 1))
        (mfderiv (𝓡 2) (𝓡∂ 2) ψ z (EuclideanSpace.single 1 1)) ↔
      PreservesOrientationAt (standardOrientation 2) S.orientation ψ z := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  have hbij : Function.Bijective (differential (𝓡 2) (𝓡∂ 2) ψ z) :=
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡 2) (𝓡∂ 2) ψ z).toLinearMap
    ⟨himm, (LinearMap.injective_iff_surjective (f := A)).1 himm⟩
  let v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
    fun i => e (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i)
  have hv : Canon.IsPositiveFrame (euclideanOrientation 2) v := by
    have h := isPositiveFrame_orientation_self
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm))
    have he : v = ⇑((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)) := by
      funext i
      simp [v, e, EuclideanSpace.basisFun_apply]
    rw [he]
    exact h
  have hframe : frameMap (differential (𝓡 2) (𝓡∂ 2) ψ z).toLinearMap rfl v = fun i =>
      ![mfderiv (𝓡 2) (𝓡∂ 2) ψ z (e 0), mfderiv (𝓡 2) (𝓡∂ 2) ψ z (e 1)]
        (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i) := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2,
        Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm j = i :=
      ⟨Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i, by simp⟩
    fin_cases j <;> simp [frameMap, v, differential] <;> rfl
  refine ⟨fun h => preservesOrientation_of_isPositiveFrame hbij hv rfl ?_, ?_⟩
  · rw [hframe]
    exact h
  · rintro ⟨h, hh⟩
    have := (hh v).1 hv
    rw [show frameMap _ h v = _ from hframe] at this
    exact this

/-- An injective immersion of the plane in the interior away from the marked points is a planar
window exactly if it preserves orientations at the origin. -/
lemma isPlanarWindow_iff {ψ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ) (hinj : Function.Injective ψ)
    (himm : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) ψ z))
    (hint : ∀ z, (𝓡∂ 2).IsInteriorPoint (ψ z) ∧ ψ z ∉ S.marked) :
    IsPlanarWindow S ψ ↔ PreservesOrientationAt (standardOrientation 2) S.orientation ψ 0 := by
  refine ⟨fun h => (isPositiveFrame_iff_preservesOrientationAt (himm 0)).1 (h.2.2 0).2.2,
    fun h => ⟨hψ, hinj, fun z => ⟨(hint z).1, (hint z).2, ?_⟩⟩⟩
  exact (isPositiveFrame_iff_preservesOrientationAt (himm z)).2
    (h.of_isPreconnected isPreconnected_univ (fun y _ => (hψ y).of_le (by simp))
      (fun y _ =>
        let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
          (mfderiv (𝓡 2) (𝓡∂ 2) ψ y).toLinearMap
        ⟨himm y, (LinearMap.injective_iff_surjective (f := A)).1 (himm y)⟩)
      (mem_univ _) trivial)

/-- An injective immersion of the plane in the interior away from the marked points is a planar
window, possibly after interchanging the coordinates. -/
lemma isPlanarWindow_or_swap {ψ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ) (hinj : Function.Injective ψ)
    (himm : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) ψ z))
    (hint : ∀ z, (𝓡∂ 2).IsInteriorPoint (ψ z) ∧ ψ z ∉ S.marked) :
    IsPlanarWindow S ψ ∨ IsPlanarWindow S (ψ ∘ swapPlane) := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  let P : EuclideanSpace ℝ (Fin 2) → Prop := fun z => IsPositiveFrame (ψ z)
    (mfderiv (𝓡 2) (𝓡∂ 2) ψ z (e 0)) (mfderiv (𝓡 2) (𝓡∂ 2) ψ z (e 1))
  by_cases hall : IsPlanarWindow S ψ
  · exact .inl hall
  refine .inr ⟨hψ.comp contDiff_swapPlane.contMDiff, hinj.comp
    (Function.LeftInverse.injective swapPlane_swapPlane), fun z =>
      ⟨(hint _).1, (hint _).2, ?_⟩⟩
  have hno : ∀ w, ¬P w := fun w hw => hall ((isPlanarWindow_iff hψ hinj himm hint).2
    (((isPositiveFrame_iff_preservesOrientationAt (himm w)).1 hw).of_isPreconnected
      isPreconnected_univ (fun y _ => (hψ y).of_le (by simp))
      (fun y _ =>
        let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
          (mfderiv (𝓡 2) (𝓡∂ 2) ψ y).toLinearMap
        ⟨himm y, (LinearMap.injective_iff_surjective (f := A)).1 (himm y)⟩)
      (mem_univ _) trivial))
  have hd : ∀ i : Fin 2, mfderiv (𝓡 2) (𝓡∂ 2) (ψ ∘ swapPlane) z (e i) =
      mfderiv (𝓡 2) (𝓡∂ 2) ψ (swapPlane z) (e (1 - i)) := by
    intro i
    have h1 : HasFDerivAt swapPlane _ z :=
      (contDiff_swapPlane.differentiable (by simp) z).hasFDerivAt
    rw [((hψ _).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      (hasMFDerivAt_iff_hasFDerivAt.2 h1) |>.mfderiv]
    refine congrArg (mfderiv (𝓡 2) (𝓡∂ 2) ψ (swapPlane z)) ?_
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := swapPlane
          map_add' := fun x y => by ext i; fin_cases i <;> simp [swapPlane]
          map_smul' := fun c x => by ext i; fin_cases i <;> simp [swapPlane] }
    show fderiv ℝ swapPlane z (e i) = _
    rw [show swapPlane = ⇑L from rfl, L.fderiv]
    show swapPlane (e i) = _
    ext j; fin_cases i <;> fin_cases j <;> simp [swapPlane, e]
  have hli : LinearIndependent ℝ ![mfderiv (𝓡 2) (𝓡∂ 2) ψ (swapPlane z) (e 0),
      mfderiv (𝓡 2) (𝓡∂ 2) ψ (swapPlane z) (e 1)] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡 2) (𝓡∂ 2) ψ (swapPlane z)).toLinearMap
    have this : a • e 0 + b • e 1 = 0 := (injective_iff_map_eq_zero A).1 (himm _) _ (by
      rw [map_add, map_smul, map_smul]; exact hab)
    exact ⟨by simpa [e] using congrArg (fun w => w 0) this,
      by simpa [e] using congrArg (fun w => w 1) this⟩
  show IsPositiveFrame (ψ (swapPlane z)) (mfderiv (𝓡 2) (𝓡∂ 2) (ψ ∘ swapPlane) z (e 0))
    (mfderiv (𝓡 2) (𝓡∂ 2) (ψ ∘ swapPlane) z (e 1))
  rw [hd 0, hd 1]
  rcases isPositiveFrame_or_swap (x := ψ (swapPlane z)) hli with h | h
  · exact absurd h.1 (hno _)
  · exact h.2

end Canon.MarkedSurface

end
