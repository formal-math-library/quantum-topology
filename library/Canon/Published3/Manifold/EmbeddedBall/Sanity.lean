/-
Tests for embedded balls of oriented manifolds.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.AnnulusMap
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Manifold3.ConnectedSum
import Canon.Published3.Manifold.EmbeddedBall
import Canon.Skein.Module

/-!
# Tests for embedded balls

* By the inverse function theorem an embedded ball is an injective smooth map of `ℝⁿ` that preserves
  orientation.
* A linear automorphism of `ℝⁿ` is an embedded ball exactly if its determinant is positive.
* An embedded ball is open and lies in the interior of the manifold, and orientation-preserving open
  embeddings carry embedded balls to embedded balls.
* The real line wound around the circle is no embedded ball.
* In dimension three the embedded balls are the oriented coordinate balls of skein theory that are
  injective on the whole space.
* The two discs along which an oriented connected sum is formed are embedded balls, one of them in a
  manifold with the opposite orientation.
-/

namespace Published3.EmbeddedBallSanity

open Function Manifold
open scoped Manifold ContDiff

variable {n : ℕ} {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {o : Manifold.Orientation I X} {b : EuclideanSpace ℝ (Fin n) → X}

/-- An embedded ball is an injective smooth map of `ℝⁿ` that preserves orientation: its inverse is
smooth by the inverse function theorem. -/
theorem isEmbeddedBall_iff : IsEmbeddedBall o b ↔
    Injective b ∧ ContMDiff (𝓡 n) I ∞ b ∧ (Manifold.Orientation.euclidean n).Preserves o b := by
  refine ⟨fun h => ⟨h.1, h.2.1.contMDiff, h.2.2⟩, fun h => ⟨h.1, fun x => ?_, h.2.2⟩⟩
  obtain ⟨A, hA, -⟩ := h.2.2 x
  have B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := A
  have : FiniteDimensional ℝ E := B.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hbij : Bijective (mfderiv (𝓡 n) I b x) := by
    have h1 : ⇑(mfderiv (𝓡 n) I b x) = ⇑A := funext fun v => (hA v).symm
    rw [h1]
    exact A.bijective
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => h.2.1.contMDiffAt) hbij

/-- A linear automorphism of `ℝⁿ` is an embedded ball exactly if its determinant is positive. -/
theorem isEmbeddedBall_linear_iff
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsEmbeddedBall (Manifold.Orientation.euclidean n) A ↔
      0 < LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by
  rw [isEmbeddedBall_iff, Orientation.euclidean_preserves_continuousLinearEquiv_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨A.injective, A.contDiff.contMDiff, h⟩⟩

/-- The identity of `ℝⁿ` is an embedded ball. -/
theorem isEmbeddedBall_id : IsEmbeddedBall (Manifold.Orientation.euclidean n) id :=
  (isEmbeddedBall_linear_iff (ContinuousLinearEquiv.refl ℝ _)).2 <| by
    change 0 < LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
    rw [LinearMap.det_id]
    exact one_pos

/-- An embedded ball is an open subset of the interior of the manifold. -/
theorem isOpen_range (h : IsEmbeddedBall o b) : IsOpen (Set.range b) ∧ Set.range b ⊆ I.interior X :=
  ⟨h.2.1.isOpen_range, by
    rintro _ ⟨v, rfl⟩
    exact ((h.2.1 v).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint⟩

omit [IsManifold I ∞ X] in
/-- An embedded ball is no embedded ball for the opposite orientation. -/
theorem not_isEmbeddedBall_neg [IsManifold I 1 X] {o : Manifold.Orientation I X}
    (h : IsEmbeddedBall o b) : ¬ IsEmbeddedBall (-o) b :=
  fun h' => (h.2.2 0).not_neg (h'.2.2 0)

/-- An orientation-preserving open embedding carries embedded balls to embedded balls. -/
theorem isEmbeddedBall_comp {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
    [IsManifold I' ∞ Y] {o' : Manifold.Orientation I' Y} {F : X → Y} (hF : Injective F)
    (hF' : IsLocalDiffeomorph I I' ∞ F) (hFo : o.Preserves o' F) (h : IsEmbeddedBall o b) :
    IsEmbeddedBall o' (F ∘ b) :=
  ⟨hF.comp h.1, fun v => IsLocalDiffeomorphAt.comp I' Y (h.2.1 v) (hF' (b v)), fun v =>
    (hFo (b v)).comp (h.2.2 v) ((hF' (b v)).mdifferentiableAt (by simp))
      ((h.2.1 v).mdifferentiableAt (by simp))⟩

/-- The line wound around the circle by its angle preserves orientation and is smooth, but it is no
embedded ball, as it takes each value at many angles. -/
theorem not_isEmbeddedBall_anglePoint : ContMDiff (𝓡 1) (𝓡 1) ∞ anglePoint ∧
    (Manifold.Orientation.euclidean 1).Preserves (sphereOrientation 1) anglePoint ∧
      ¬ IsEmbeddedBall (sphereOrientation 1) anglePoint := by
  refine ⟨contMDiff_anglePoint, preservesAt_anglePoint, fun h => ?_⟩
  have h1 : anglePoint (EuclideanSpace.single 0 (2 * Real.pi)) = anglePoint 0 :=
    Subtype.ext (by simp [anglePoint])
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (h.1 h1)
  simp at h2

/-- In dimension three the embedded balls are the oriented coordinate balls of skein theory, which
are injective on a cube, that are injective on the whole space. -/
theorem isEmbeddedBall_iff_isOrientedBall {b : EuclideanSpace ℝ (Fin 3) → X} :
    IsEmbeddedBall o b ↔ Skein.IsOrientedBall o b ∧ Injective b := by
  rw [isEmbeddedBall_iff]
  exact ⟨fun h => ⟨⟨h.2.1, h.2.2, h.1.injOn⟩, h.1⟩, fun h => ⟨h.2, h.1.1, h.1.2.1⟩⟩

/-- An oriented connected sum of two `n`-manifolds is formed along an embedded ball of the one and
an embedded ball of the other with the opposite orientation. -/
theorem exists_of_isConnectedSum {M N P : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P]
    {oM : Manifold.Orientation (𝓡 n) M} {oN : Manifold.Orientation (𝓡 n) N}
    {oP : Manifold.Orientation (𝓡 n) P} (h : Manifold3.IsConnectedSum oM oN oP) :
    ∃ (φ : EuclideanSpace ℝ (Fin n) → M) (ψ : EuclideanSpace ℝ (Fin n) → N),
      IsEmbeddedBall oM φ ∧ IsEmbeddedBall (-oN) ψ ∨
        IsEmbeddedBall (-oM) φ ∧ IsEmbeddedBall oN ψ := by
  obtain ⟨φ, ψ, -, -, -, -, hφ, hφi, hψ, hψi, ⟨w, hw, hw'⟩, -⟩ := h
  refine ⟨φ, ψ, ?_⟩
  rcases Orientation.eq_euclidean_or_eq_neg (Orientation.ofModel _ w) with h | h
  · exact Or.inl ⟨⟨hφi, hφ, h ▸ hw⟩, hψi, hψ, h ▸ hw'⟩
  · refine Or.inr ⟨⟨hφi, hφ, fun x => ?_⟩, hψi, hψ, fun x => ?_⟩
    · exact Orientation.preservesAt_neg_left_iff.1 (h ▸ hw x)
    · exact Orientation.preservesAt_neg_neg_iff.1 (h ▸ hw' x)

end Published3.EmbeddedBallSanity
