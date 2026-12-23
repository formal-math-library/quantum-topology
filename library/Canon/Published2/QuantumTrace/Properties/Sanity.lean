import Canon.Lemmas.Links2.QuantumTrace.Triangle
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.Published2.QuantumTrace.Properties
import Canon.QuantumTrace.ReducedTrace
import Canon.QuantumTrace.StateSumProperty.Sanity

/-!
# Tests of the properties of the quantum trace

The two properties together are the definition of a quantum trace in the library, so a family with
both exists. A family that sends every tangle to `1` has neither of them.
-/

namespace Published2.QuantumTracePropertiesTests

universe u v t

open _root_.Published2.QuantumTrace Skein MulOpposite QuantumTraceExamples
open scoped Manifold ContDiff

variable {R : Type*} [CommRing R] (w : Rˣ)

section Triangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- Link. On a surface with one face, the values on the corner arcs are those in the definition of
the quantum trace on the stated skein algebra. -/
theorem triangleValues_iff (τ : Surface.IdealTriangulation S Unit (Fin 3))
    (t : StatedSurfaceTangle (𝓡∂ 2) S → ChekhovFock R w τ.side) :
    IsStatedQuantumTrace.TriangleValues w τ t ↔ HasCornerValues w τ () t :=
  Iff.rfl

/-- Link. The values on all vertical arcs of a triangle are the elementary values of the quantum
trace. -/
theorem hasTriangleValues_iff {F E : Type*} [Fintype F] (lam : Surface.IdealTriangulation S F E) (f : F)
    (t : StatedSurfaceTangle (𝓡∂ 2) S → ChekhovFock R w lam.side) :
    HasTriangleValues w lam f t ↔ ∀ K x, IsQuantumTrace.IsElementaryValue w lam f K x → t K = x := by
  constructor
  · rintro ⟨h₁, h₂⟩ K x ⟨p₁, p₂, ε₁, ε₂, k, hK, ⟨hp₁, hp₂, rfl⟩ | ⟨hh, ⟨s₁, s₂, hs₁, hs₂, hs⟩, rfl⟩⟩
    · exact h₁ K p₁ p₂ ε₁ ε₂ k hK hp₁ hp₂
    · exact h₂ K p₁ p₂ ε₁ ε₂ k s₁ s₂ hK hs₁ hs₂ hs hh
  · exact fun h => ⟨fun K p₁ p₂ ε₁ ε₂ k hK hp₁ hp₂ =>
      h K _ ⟨p₁, p₂, ε₁, ε₂, k, hK, .inl ⟨hp₁, hp₂, rfl⟩⟩,
      fun K p₁ p₂ ε₁ ε₂ k s₁ s₂ hK hs₁ hs₂ hs hh =>
        h K _ ⟨p₁, p₂, ε₁, ε₂, k, hK, .inr ⟨hh, ⟨s₁, s₂, hs₁, hs₂, hs⟩, rfl⟩⟩⟩

end Triangle

/-- Link. A family of traces is a quantum trace if and only if it has the two properties. -/
theorem isQuantumTrace_iff
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t) [Fintype F]
      (lam : Surface.IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))) :
    IsQuantumTrace w Tr ↔ HasStateSumProperty w Tr ∧ HasElementaryValues w Tr := by
  refine and_assoc.symm.trans (and_congr Iff.rfl ?_)
  refine forall_congr' fun S => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun o => forall_congr' fun F => forall_congr' fun E => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun lam => forall_congr' fun h => forall_congr' fun f =>
    forall_congr' fun _ => ?_
  exact (hasTriangleValues_iff w lam f _).symm

/-- Link. Over the complex numbers the state sum property is the one of the library. -/
theorem stateSumProperty_iff (w : ℂˣ)
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t) [Fintype F]
      (lam : Surface.IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ] ↥(ChekhovFock.balanced w lam.side))) :
    HasStateSumAndElementaryCases.StateSumProperty w Tr ↔ HasStateSumProperty w Tr :=
  Iff.rfl

/-- Example. There is a family of traces with the state sum property and the elementary values. -/
theorem exists_family :
    ∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t) [Fintype F]
      (lam : Surface.IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)),
      HasStateSumProperty w Tr ∧ HasElementaryValues w Tr :=
  (IsQuantumTrace.exists_isQuantumTrace w).imp fun Tr h => (isQuantumTrace_iff w Tr).1 h

section Constant

variable {w : ℂˣ} {Tr : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type) (E : Type) [Fintype F]
    (lam : Surface.IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ] ↥(ChekhovFock.balanced w lam.side))}
  (hTr : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type) (E : Type) [Fintype F]
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
    (K : StatedSurfaceTangle (𝓡∂ 2) S), Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) = 1)
include hTr

/-- Example. If all traces are `1`, then the state sum property fails: an arc that crosses the glued
edge has two compatible states. -/
theorem not_hasStateSumProperty : ¬ HasStateSumProperty w Tr :=
  StateSumPropertySanity.not_stateSumProperty_of_forall_eq_one hTr

/-- Example. If all traces are `1`, then some arcs around the corners of a triangle have the wrong
trace. -/
theorem not_hasElementaryValues : ¬ HasElementaryValues w Tr := by
  intro h
  obtain ⟨K, p₁, p₂, hK, hp₁, hp₂⟩ := exists_cornerArc 0 (-1) 1
  have h₁ := (h _ _ Unit (Fin 3) triangle triangle_isSmooth () fun _ _ h => h).1 K p₁ p₂ _ _ 0 hK hp₁ hp₂
  dsimp only at h₁
  rw [hTr, IsQuantumTrace.cornerValue, if_pos ⟨rfl, rfl⟩] at h₁
  exact ChekhovFock.monomial_ne_zero w triangle.side 0 ((ChekhovFock.monomial_zero _ _).trans h₁)

end Constant

end Published2.QuantumTracePropertiesTests
