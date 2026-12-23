import Canon.TopologicalFour.Immersion.NormalFraming
import Canon.Lemmas.TopologicalFour.Immersion.OverFourHalfSpace
import Canon.TopologicalFour.Immersion.ClosedDisc
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for normal framings

* The flat disc in `D² × ℝ²` is framed by the identity, and so is every image of the zero
  section under a diffeomorphism.
* A framing stays one when the fibre is changed by a linear automorphism.
* A framed map is injective on tangent vectors and meets the boundary exactly over the boundary;
  so a constant disc, and a disc inside the boundary, have no framing.
-/

namespace TopologicalFour.NormalFramingTests

open scoped Manifold ContDiff

noncomputable section

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A]
  [ChartedSpace HA A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {q : ℕ}

/-- A diffeomorphism of the product with a manifold frames the image of the zero section. -/
theorem isNormalFraming_diffeomorph [IsManifold IA ∞ A] [IsManifold I ∞ M]
    (Φ : (A × EuclideanSpace ℝ (Fin q)) ≃ₘ⟮IA.prod (𝓡 q), I⟯ M) :
    IsNormalFraming IA I (fun x => Φ (x, 0)) Φ := by
  refine ⟨Φ.contMDiff, fun p => ?_, fun x => rfl, fun p => ?_⟩
  · rw [← Φ.mfderivToContinuousLinearEquiv_coe (x := p) (by simp)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) p).bijective
  · have h := Φ.image_boundary (n := (∞ : WithTop ℕ∞)) (by simp)
    change Φ p ∈ I.boundary M ↔ p.1 ∈ IA.boundary A
    rw [← h, Function.Injective.mem_set_image (f := Φ) Φ.injective,
      ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun hp => hp.1, fun hp => ⟨hp, trivial⟩⟩

/-- The flat disc of `D² × ℝ²`, a 4-manifold with boundary, is framed by the identity. -/
theorem exists_flatDisc :
    IsNormalFraming (𝓡∂ 2) (𝓡∂ 4)
      (fun x : ClosedDisc =>
        OverFourHalfSpace.diffeomorph (ClosedDisc × EuclideanSpace ℝ (Fin 2)) (x, 0))
      (OverFourHalfSpace.diffeomorph (ClosedDisc × EuclideanSpace ℝ (Fin 2))) :=
  isNormalFraming_diffeomorph _

/-- A framed map sends exactly the boundary to the boundary. -/
theorem isBoundaryPoint_iff {f : A → M} {F : A × EuclideanSpace ℝ (Fin q) → M}
    (h : IsNormalFraming IA I f F) (x : A) :
    I.IsBoundaryPoint (f x) ↔ IA.IsBoundaryPoint x := by
  rw [← h.2.2.1 x]; exact h.2.2.2 _

/-- A framed map is smooth. -/
theorem contMDiff_core {f : A → M} {F : A × EuclideanSpace ℝ (Fin q) → M}
    (h : IsNormalFraming IA I f F) : ContMDiff IA I ∞ f := by
  have hf : f = F ∘ fun x => (x, 0) := funext fun x => (h.2.2.1 x).symm
  rw [hf]
  exact h.1.comp (contMDiff_id.prodMk contMDiff_const)

/-- A framed map is an immersion. -/
theorem injective_mfderiv_core {f : A → M} {F : A × EuclideanSpace ℝ (Fin q) → M}
    (h : IsNormalFraming IA I f F) (x : A) : Function.Injective (mfderiv IA I f x) := by
  have hf : f = F ∘ fun x => (x, 0) := funext fun x => (h.2.2.1 x).symm
  have hd : HasMFDerivAt IA (IA.prod (𝓡 q)) (fun x : A => (x, (0 : EuclideanSpace ℝ (Fin q)))) x
      ((ContinuousLinearMap.id ℝ EA).prod (0 : EA →L[ℝ] EuclideanSpace ℝ (Fin q))) :=
    (hasMFDerivAt_id (I := IA) x).prodMk (hasMFDerivAt_const (0 : EuclideanSpace ℝ (Fin q)) x)
  have hc := ((h.1.mdifferentiable (by simp)) (x, 0)).hasMFDerivAt.comp x hd
  rw [hf, hc.mfderiv]
  intro u v huv
  have := (h.2.1 (x, 0)).1 huv
  exact congrArg Prod.fst this

/-- A constant map of a disc into a manifold has no normal framing. -/
theorem not_isNormalFraming_const (p : M) (F : ClosedDisc × EuclideanSpace ℝ (Fin q) → M) :
    ¬ IsNormalFraming (𝓡∂ 2) I (fun _ => p) F := by
  intro h
  have hinj := injective_mfderiv_core h (ClosedDisc.mk 0 (by simp))
  rw [mfderiv_const] at hinj
  have := @hinj (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
    (0 : EuclideanSpace ℝ (Fin 2)) rfl
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) this

/-- A disc that lies inside the boundary has no normal framing. -/
theorem not_isNormalFraming_of_mem_boundary {f : ClosedDisc → M}
    (hf : ∀ x, I.IsBoundaryPoint (f x))
    (F : ClosedDisc × EuclideanSpace ℝ (Fin q) → M) :
    ¬ IsNormalFraming (𝓡∂ 2) I f F := fun h => by
  have h0 := (isBoundaryPoint_iff h (ClosedDisc.mk 0 (by simp))).1 (hf _)
  rw [ClosedDisc.isBoundaryPoint_iff] at h0
  simp at h0

/-- The projection of `D² × ℝ²` to the flat disc is smooth and has the right values on the disc,
but it is no framing, as its differential kills the fibre. -/
theorem not_isNormalFraming_collapsed :
    ¬ IsNormalFraming (𝓡∂ 2) (𝓡∂ 4)
      (fun x : ClosedDisc =>
        OverFourHalfSpace.diffeomorph (ClosedDisc × EuclideanSpace ℝ (Fin 2)) (x, 0))
      (fun p : ClosedDisc × EuclideanSpace ℝ (Fin 2) =>
        OverFourHalfSpace.diffeomorph (ClosedDisc × EuclideanSpace ℝ (Fin 2)) (p.1, 0)) := by
  intro h
  set Φ := OverFourHalfSpace.diffeomorph (ClosedDisc × EuclideanSpace ℝ (Fin 2))
  let x₀ : ClosedDisc × EuclideanSpace ℝ (Fin 2) := (ClosedDisc.mk 0 (by simp), 0)
  have h' := ((Φ.contMDiff.mdifferentiable (by simp)) (x₀.1, 0)).hasMFDerivAt.comp x₀
    ((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓡 2) x₀).prodMk
      (hasMFDerivAt_const (I' := 𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)) x₀))
  have hinj := (h.2.1 x₀).1
  rw [show (fun p : ClosedDisc × EuclideanSpace ℝ (Fin 2) => Φ (p.1, 0)) =
    Φ ∘ fun p => (p.1, 0) from rfl, h'.mfderiv] at hinj
  have := @hinj ((0, EuclideanSpace.single 0 1) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    0 (by rw [map_zero]; exact (mfderiv ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) Φ (x₀.1, 0)).map_zero)
  have h2 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) = 0 := congrArg Prod.snd this
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h2

/-- The identity of `D² × ℝ²` frames the flat disc and no parallel disc. -/
theorem not_isNormalFraming_parallel :
    ¬ IsNormalFraming (𝓡∂ 2) (𝓡∂ 4)
      (fun x : ClosedDisc =>
        OverFourHalfSpace.diffeomorph (ClosedDisc × EuclideanSpace ℝ (Fin 2))
          (x, EuclideanSpace.single 0 1))
      (OverFourHalfSpace.diffeomorph (ClosedDisc × EuclideanSpace ℝ (Fin 2))) := fun h => by
  have := (OverFourHalfSpace.diffeomorph (ClosedDisc × EuclideanSpace ℝ (Fin 2))).injective
    (h.2.2.1 (ClosedDisc.mk 0 (by simp)))
  simpa using congrArg (fun v : ClosedDisc × EuclideanSpace ℝ (Fin 2) => v.2 0) this

/-- The inclusion of `D² × ℝ²` in `ℂ × ℝ²` is an immersion of the same dimension, but it takes the
boundary into the interior, so it is no framing. -/
theorem not_isNormalFraming_inclusion :
    ¬ IsNormalFraming (𝓡∂ 2) ((modelWithCornersSelf ℝ ℂ).prod (𝓡 2))
      (fun x : ClosedDisc => (x.val, (0 : EuclideanSpace ℝ (Fin 2))))
      (fun p : ClosedDisc × EuclideanSpace ℝ (Fin 2) => (p.1.val, p.2)) := fun h => by
  have := (h.2.2.2 (ClosedDisc.mk 1 (by simp), 0)).2
    ((ClosedDisc.isBoundaryPoint_iff _).2 (by simp))
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    (BoundarylessManifold.isInteriorPoint) this

/-- Changing the fibre by a linear automorphism, for instance a reflection, gives a framing. -/
theorem isNormalFraming_comp_fibre [IsManifold IA ∞ A] {f : A → M}
    {F : A × EuclideanSpace ℝ (Fin q) → M} (h : IsNormalFraming IA I f F)
    (L : EuclideanSpace ℝ (Fin q) ≃L[ℝ] EuclideanSpace ℝ (Fin q)) :
    IsNormalFraming IA I f fun p => F (p.1, L p.2) := by
  let Φ : (A × EuclideanSpace ℝ (Fin q)) ≃ₘ⟮IA.prod (𝓡 q), IA.prod (𝓡 q)⟯
      (A × EuclideanSpace ℝ (Fin q)) :=
    (Diffeomorph.refl IA A ∞).prodCongr L.toDiffeomorph
  refine ⟨h.1.comp Φ.contMDiff, fun p => ?_, fun x => by simp [h.2.2.1 x], fun p => h.2.2.2 _⟩
  have hc := ((h.1.mdifferentiable (by simp)) (Φ p)).hasMFDerivAt.comp p
    ((Φ.contMDiff.mdifferentiable (by simp)) p).hasMFDerivAt
  change Function.Bijective (mfderiv (IA.prod (𝓡 q)) I (F ∘ Φ) p)
  rw [hc.mfderiv]
  have hb : Function.Bijective (mfderiv (IA.prod (𝓡 q)) (IA.prod (𝓡 q)) Φ p) := by
    rw [← Φ.mfderivToContinuousLinearEquiv_coe (x := p) (by simp)]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) p).bijective
  exact (h.2.1 _).comp hb

end

end TopologicalFour.NormalFramingTests
