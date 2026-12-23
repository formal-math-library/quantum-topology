import Canon.TangleGeneral.Continuous.Proofs.Label

/-!
# Labels pushed along a path of linear maps

A path of injective linear maps of tangent vectors which ends at the identity pushes a path of
planes to one from the image of its start to the same end.  So labels follow isotopies of the
ambient space: the maps are the derivatives of the isotopy run backwards.

## Main definitions

* `TangleGeneral.Continuous.pushPath A hA γ`: the pushed path of planes.
* `TangleGeneral.Continuous.pushLabel A hA h₁ z`: the pushed label.

## Main results

* `TangleGeneral.Continuous.IsPlanePath.pushPath`, `continuous_pushLabel`.
-/

open HigherBord ContinuousLinearMap
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ}

/-- A path of planes pushed by a path of injective linear maps. -/
def pushPath (A : C(I, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))
    (hA : ∀ τ v, A τ v = 0 → v = 0) (γ : PlanePath k n) : PlanePath k n :=
  ⟨fun τ ↦ pushPlane (A τ) (γ τ) fun v _ ↦ hA τ v,
    continuous_pushPlane A.continuous γ.continuous fun τ v _ ↦ hA τ v⟩

variable {A : C(I, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))} {hA : ∀ τ v, A τ v = 0 → v = 0}

/-- When the maps end at the identity the pushed path has the same end. -/
theorem pushPath_end (h₁ : A 1 = 1) (γ : PlanePath k n) : pushPath A hA γ 1 = γ 1 :=
  pushPlane_of_fixed _ (fun v _ ↦ hA 1 v) fun v _ ↦ by rw [h₁]; rfl

/-- A pushed admissible path is admissible for the image of the tangent space. -/
theorem IsPlanePath.pushPath {W : Submodule ℝ (Canon.Bordism.Ambient (k + n))}
    {γ : PlanePath k n} (h : IsPlanePath W γ)
    {T : Canon.Bordism.Ambient (k + n) →ₗ[ℝ] Canon.Bordism.Ambient (k + n)}
    (hT : ∀ v ∈ W, toEuclid (k + n) (T v) = A 0 (toEuclid (k + n) v)) :
    IsPlanePath (W.map T) (Continuous.pushPath A hA γ) := by
  change (pushPlane (A 0) (γ 0) fun v _ ↦ hA 0 v).toSubmodule = _
  rw [toSubmodule_pushPlane, h, Submodule.orthogonal_orthogonal]
  congr 1
  ext u
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨T v, Submodule.mem_map_of_mem hv, hT v hv⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hv, (hT v hv).symm⟩

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}

/-- A label pushed by a path of injective linear maps ending at the identity. -/
def pushLabel (A : C(I, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))
    (hA : ∀ τ v, A τ v = 0 → v = 0) (h₁ : A 1 = 1) (z : PathSpace π) : PathSpace π :=
  ⟨(z.1.1, pushPath A hA z.1.2), (pushPath_end h₁ z.1.2).trans z.2⟩

/-- Pushing by identities changes nothing. -/
theorem pushLabel_of_fixed {h₁ : A 1 = 1} (h : ∀ τ, A τ = 1) (z : PathSpace π) :
    pushLabel A hA h₁ z = z :=
  Subtype.ext <| Prod.ext rfl <| ContinuousMap.ext fun τ ↦
    pushPlane_of_fixed _ (fun v _ ↦ hA τ v) fun v _ ↦ by rw [h τ]; rfl

/-- Pushed labels are jointly continuous. -/
theorem continuous_pushLabel {Y : Type*} [TopologicalSpace Y]
    {B : Y → C(I, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))} {z : Y → PathSpace π}
    (hz : Continuous z) (hB : Continuous fun p : Y × I ↦ B p.1 p.2)
    (hinj : ∀ y τ v, B y τ v = 0 → v = 0) (h₁ : ∀ y, B y 1 = 1) :
    Continuous fun y ↦ pushLabel (B y) (hinj y) (h₁ y) (z y) := by
  refine ((continuous_fst.comp (continuous_subtype_val.comp hz)).prodMk ?_).subtype_mk _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_pushPlane (L := fun p : Y × I ↦ B p.1 p.2)
    (P := fun p : Y × I ↦ (z p.1).1.2 p.2) hB
    (continuous_eval.comp (((continuous_snd.comp (continuous_subtype_val.comp hz)).comp
      continuous_fst).prodMk continuous_snd))
    fun p v _ ↦ hinj p.1 p.2 v

end TangleGeneral.Continuous
