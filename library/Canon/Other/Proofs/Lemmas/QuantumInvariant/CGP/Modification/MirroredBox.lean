import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Drawing
import Canon.Other.Proofs.Manifold.PlacedStrand
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The sense of the chart of a modification does not matter

Everything drawn in the box lies in the plane, and the mirror in the plane turns a chart that
reverses orientations into one that preserves them.

## Main results

* `Canon.ModifiedStrand.exists_isOrientationPreserving_planar`
-/

noncomputable section

open Set Canon.SlicedTangle
open scoped Manifold ContDiff

namespace Canon.ModifiedStrand

/-- The mirror in the plane of the diagrams. -/
def mirror : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[x 0, -x 1, x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp
      invFun := fun x => !₂[x 0, -x 1, x 2]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

lemma mirror_apply_o (x : EuclideanSpace ℝ (Fin 3)) : mirror x = !₂[x 0, -x 1, x 2] := rfl

lemma mirror_of_one_eq_zero {x : EuclideanSpace ℝ (Fin 3)} (h : x 1 = 0) : mirror x = x := by
  rw [mirror_apply_o]
  ext i; fin_cases i <;> simp [h]

lemma det_mirror :
    LinearMap.det (mirror : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap
      = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, mirror_apply_o]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A chart whose sense is not known can be replaced by one that preserves orientations, with the
same image of every set symmetric in the plane and the same placement of what is drawn in it. -/
theorem exists_isOrientationPreserving_planar (o : ManifoldOrientation (𝓡 3) M)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hloc : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x)
    (hinj : Function.Injective φ) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → M, (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x) ∧
      Function.Injective ψ ∧ IsOrientationPreserving (standardOrientation 3) o ψ ∧
      (∀ B : Set (EuclideanSpace ℝ (Fin 3)), mirror '' B = B → ψ '' B = φ '' B) ∧
      (∀ x, x 1 = 0 → ψ x = φ x) ∧
      ∀ {κ : Type 1} (q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
        q.2.1 1 = 0 → q.2.2 1 = 0 → placeStrand ψ q = placeStrand φ q := by
  have hb : ∀ x, Function.Bijective (differential (𝓡 3) (𝓡 3) φ x) := fun x =>
    bijective_differential (hloc x) (by simp)
  by_cases h0 : PreservesOrientationAt (standardOrientation 3) o φ 0
  · exact ⟨φ, hloc, hinj, fun x => h0.of_isPreconnected isPreconnected_univ
      (fun y _ => (hloc y).contMDiffAt.of_le (by simp)) (fun y _ => hb y) (mem_univ _) (mem_univ x),
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hneg : ∀ x, PreservesOrientationAt (standardOrientation 3) (-o) φ x := fun x =>
    ((preservesOrientationAt_or_neg (hb 0)).resolve_left h0).of_isPreconnected isPreconnected_univ
      (fun y _ => (hloc y).contMDiffAt.of_le (by simp)) (fun y _ => hb y) (mem_univ _) (mem_univ x)
  have hm : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ mirror x := fun x =>
    mirror.toDiffeomorph.isLocalDiffeomorph x
  have hd : ∀ x, differential (𝓡 3) (𝓡 3) (φ ∘ mirror) x =
      (differential (𝓡 3) (𝓡 3) φ (mirror x)).comp (mirror : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)) := fun x => by
    rw [differential_comp ((hloc _).mdifferentiableAt (by simp))
      ((hm x).mdifferentiableAt (by simp))]
    congr 1
    rw [differential, mfderiv_eq_fderiv]
    exact mirror.fderiv
  refine ⟨φ ∘ mirror, fun x => (hm x).comp _ _ (hloc _), hinj.comp mirror.injective, fun x => ?_,
    fun B hB => by rw [image_comp, hB], fun x hx => congrArg φ (mirror_of_one_eq_zero hx), ?_⟩
  · refine PreservesOrientationAt.comp (o' := -standardOrientation 3)
      ((preservesOrientationAt_neg_left_iff).2 ?_) ?_ ((hloc _).mdifferentiableAt (by simp))
      ((hm x).mdifferentiableAt (by simp))
    · exact hneg _
    · have hbij : Function.Bijective (differential (𝓡 3) (𝓡 3) mirror x) :=
        bijective_differential (hm x) (by simp)
      refine (preservesOrientationAt_or_neg hbij).resolve_left fun h => ?_
      have hdet := (preservesOrientation_self_iff_det_pos _ _).1 h
      rw [differential, mfderiv_eq_fderiv] at hdet
      rw [show fderiv ℝ mirror x = _ from mirror.fderiv] at hdet
      linarith [det_mirror, hdet]
  · intro κ q hq hv
    have e1 : mirror q.2.1 = q.2.1 := mirror_of_one_eq_zero hq
    have e2 : mirror q.2.2 = q.2.2 := mirror_of_one_eq_zero hv
    have e3 : mirror (planeFraming q.2.2) = planeFraming q.2.2 :=
      mirror_of_one_eq_zero (by simp [planeFraming])
    simp only [placeStrand, hd, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, e1, e2, e3]
    have key : ∀ (p : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)), p = q.2.1 →
        (⟨φ p, v⟩ : TangentBundle (𝓡 3) M) = ⟨φ q.2.1, v⟩ := fun p v h => by rw [h]
    exact Prod.ext rfl (Prod.ext (key _ _ e1) rfl)

/-- What is drawn by the two coupons lies in the plane and runs along it. -/
theorem drawnStrands_inserted_planar {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {P V W : κ}
    (f : Coupon [(P, true)] [(V, true), (W, true)]) (g : Coupon [(V, true), (W, true)] [(P, true)])
    {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ (inserted f g).drawnStrands) : q.2.1 1 = 0 ∧ q.2.2 1 = 0 := by
  have key : ∀ (a : κ) (z p r : ℝ), ∀ q ∈ drawn a (leg z p r) (Icc 0 1),
      q.2.1 1 = 0 ∧ q.2.2 1 = 0 := by
    rintro a z p r _ ⟨u, -, rfl⟩
    refine ⟨by simp [leg], ?_⟩
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt u
      (differentiable_leg z p r u).hasDerivAt
    have h' : deriv (leg z p r) u 1 = 0 :=
      h.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [leg]))
    simp [directionOf, h']
  rw [drawnStrands_inserted] at hq
  rcases hq with ((h | h) | (h | h)) | (h | h) <;> exact key _ _ _ _ _ h

end Canon.ModifiedStrand

end
