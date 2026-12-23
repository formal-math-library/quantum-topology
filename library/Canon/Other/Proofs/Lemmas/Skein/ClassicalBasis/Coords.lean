import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Plane coordinates on a marked surface

Coordinates on an open subset of a marked surface, with values in the plane or in a half plane,
smooth in both directions. The conditions on the curves of a diagram (non-zero velocity,
transversality, directions at a marked point) can be read in any such coordinates.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

/-- Smooth coordinates on an open subset of a marked surface, with values in the plane. -/
structure PlaneCoords (S : MarkedSurface) extends PartialEquiv S.carrier (EuclideanSpace ℝ (Fin 2))
    where
  open_source : IsOpen source
  contMDiffOn_toFun : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ toFun source
  contMDiffOn_invFun : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ invFun target

namespace PlaneCoords

variable {S : MarkedSurface} (κ : PlaneCoords S)

instance : CoeFun (PlaneCoords S) fun _ => S.carrier → EuclideanSpace ℝ (Fin 2) :=
  ⟨fun κ => κ.toFun⟩

/-- The differential of coordinates, as a linear map of the plane. -/
def differential (x : S.carrier) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) κ x

/-- Coordinates are differentiable where they are defined. -/
lemma hasMFDerivAt {x : S.carrier} (hx : x ∈ κ.source) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) κ x (κ.differential x) :=
  (((κ.contMDiffOn_toFun x hx).contMDiffAt (κ.open_source.mem_nhds hx)).mdifferentiableAt
    (by simp)).hasMFDerivAt

/-- The differential of coordinates is injective. -/
lemma injective_differential {x : S.carrier} (hx : x ∈ κ.source) :
    Function.Injective (κ.differential x) := by
  have hs := ((κ.contMDiffOn_invFun (κ x) (κ.map_source hx)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt
  have hc := hs.comp x ((κ.hasMFDerivAt hx).hasMFDerivWithinAt (s := κ.source))
    fun y hy => κ.map_source hy
  have hid : (κ.invFun ∘ κ) =ᶠ[𝓝 x] id :=
    eventually_of_mem (κ.open_source.mem_nhds hx) fun y hy => κ.left_inv hy
  have hd : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (κ.invFun ∘ κ) x _ :=
    hc.hasMFDerivAt (κ.open_source.mem_nhds hx)
  have he := (hd.congr_of_eventuallyEq hid.symm).mfderiv.symm.trans mfderiv_id
  intro v w hvw
  exact ((DFunLike.congr_fun he v).symm.trans
    ((congrArg (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) κ.invFun κ.target (κ x))
      hvw).trans (DFunLike.congr_fun he w)))

variable {κ} {c : ℝ → S.carrier} {a : Bool} {t : ℝ}

/-- The derivative of a curve in coordinates is the image of its velocity. -/
lemma hasDerivWithinAt_comp (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    (ht : t ∈ paramDomain a) (hx : c t ∈ κ.source) :
    HasDerivWithinAt (κ ∘ c) (κ.differential (c t) (curveVelocityWithin S a c t))
      (paramDomain a) t :=
  by
  have h : HasFDerivWithinAt (κ ∘ c) (_ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (paramDomain a) t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 ((κ.hasMFDerivAt hx).comp_hasMFDerivWithinAt t
      ((hc t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
  exact h.hasDerivWithinAt

/-- The image of a velocity is determined by the expression of the curve in coordinates. -/
lemma differential_velocity_eq (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    (ht : t ∈ paramDomain a) (hx : c t ∈ κ.source) {v : EuclideanSpace ℝ (Fin 2)}
    (h : HasDerivWithinAt (κ ∘ c) v (paramDomain a) t) :
    κ.differential (c t) (curveVelocityWithin S a c t) = v :=
  (uniqueDiffOn_paramDomain a t ht).eq_deriv _ (hasDerivWithinAt_comp hc ht hx) h

/-- A curve has non-zero velocity where its expression in coordinates has. -/
lemma velocity_ne_zero (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    (ht : t ∈ paramDomain a) (hx : c t ∈ κ.source) {v : EuclideanSpace ℝ (Fin 2)}
    (h : HasDerivWithinAt (κ ∘ c) v (paramDomain a) t) (hv : v ≠ 0) :
    curveVelocityWithin S a c t ≠ 0 := fun h0 => hv (by
  rw [← differential_velocity_eq hc ht hx h, h0, map_zero])

/-- Two vectors at a point are independent exactly when their images in coordinates are. -/
lemma linearIndependent_iff {x : S.carrier} (hx : x ∈ κ.source)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    LinearIndependent ℝ ![v, w] ↔
      LinearIndependent ℝ ![κ.differential x v, κ.differential x w] := by
  have h : (κ.differential x).toLinearMap ∘ ![v, w] =
      ![κ.differential x v, κ.differential x w] := by ext i; fin_cases i <;> rfl
  rw [← h, LinearMap.linearIndependent_iff (κ.differential x).toLinearMap
    (LinearMap.ker_eq_bot.2 (κ.injective_differential hx))]

/-- A vector at a point is a multiple of another exactly when this is so in coordinates. -/
lemma eq_smul_iff {x : S.carrier} (hx : x ∈ κ.source) (v w : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    v = r • w ↔ κ.differential x v = r • κ.differential x w := by
  rw [← map_smul, (κ.injective_differential hx).eq_iff]

/-- A smooth path of the plane inside the target gives a smooth curve of the surface. -/
lemma contMDiffOn_symm_comp {P : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hP : ContDiffOn ℝ ∞ P s) (hmem : MapsTo P s κ.target) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (κ.invFun ∘ P) s :=
  κ.contMDiffOn_invFun.comp hP.contMDiffOn hmem

/-- A smooth family of paths of the plane inside the target gives a smooth family of curves. -/
lemma contMDiffOn_symm_comp₂ {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set (ℝ × ℝ)}
    (hP : ContDiffOn ℝ ∞ P s) (hmem : MapsTo P s κ.target) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (κ.invFun ∘ P) s := by
  have h := hP.contMDiffOn
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact κ.contMDiffOn_invFun.comp h hmem

end PlaneCoords

end Canon.MarkedSurface

end
