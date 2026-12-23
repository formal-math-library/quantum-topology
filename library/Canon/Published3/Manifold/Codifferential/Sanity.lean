import Canon.Lemmas.Links3.Manifold.EuclideanStar
import Canon.Lemmas.Manifold.HodgeDecomposition.Inner
import Canon.Manifold.DeRham
import Canon.Manifold.HodgeStar.Sanity
import Canon.Published3.Manifold.Codifferential

/-!
# The codifferential: values and properties
-/

namespace Published3

open Module Manifold
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- Property. The codifferential does not depend on the orientation. -/
theorem codifferential_neg_orientation
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] V) :
    codifferential g (-o) η = codifferential g o η := by
  have h : ∀ {l : ℕ} (ζ : (x : M) → TangentSpace I x [⋀^Fin l]→L[ℝ] V),
      Manifold.extDeriv I (-ζ) = -Manifold.extDeriv I ζ := fun ζ => by
    rw [← neg_one_smul ℝ ζ, Manifold.extDeriv_smul, neg_one_smul]
  rw [codifferential, codifferential, hodgeStar_neg_orientation, hodgeStar_neg_orientation, h,
    map_neg, neg_neg]

end General

section Closed

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M)

/-- Link. The codifferential is the operator of the Hodge decomposition. -/
theorem codifferential_eq_codiff
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    codifferential g o η = codiff g o k η := by
  rw [codifferential, codiff, finrank_euclideanSpace_fin]

variable [NeZero n]

/-- Property. The codifferential is a linear map on smooth forms. -/
theorem exists_linearMap_codifferential :
    ∃ L : smoothForms (𝓡 n) M (k + 1) →ₗ[ℝ] smoothForms (𝓡 n) M k,
      ∀ η, (L η).1 = codifferential g o η.1 := by
  refine ⟨{ toFun := fun η => ⟨codiff g o k η.1, IsSmoothForm.codiff η.2⟩
            map_add' := fun η ζ => Subtype.ext (codiff_add η.2 ζ.2)
            map_smul' := fun c η => Subtype.ext (codiff_smul c η.1) },
    fun η => (codifferential_eq_codiff g o η.1).symm⟩

/-- Property. The square of the codifferential is zero on smooth forms. -/
theorem codifferential_codifferential
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η) :
    codifferential g o (codifferential g o η) = 0 := by
  rw [codifferential_eq_codiff, codifferential_eq_codiff]
  by_cases hk : k + 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + 2 + m := ⟨n - (k + 2), by omega⟩
    unfold codiff
    rw [show k + 2 + m - (k + 1) = m + 1 by omega, show k + 2 + m - (k + 1 + 1) = m by omega,
      map_smul, hodgeStar_hodgeStar (show k + 1 + (m + 1) = k + 2 + m by omega), smul_smul,
      Manifold.extDeriv_smul, Manifold.extDeriv_extDeriv (hη.hodgeStar _)]
    simp
  · rw [eq_zero_of_lt (show n < k + 1 + 1 by omega) η, codiff_zero, codiff_zero]

/-- Property. On a closed manifold the codifferential is the adjoint of the exterior derivative for
the inner product of forms. -/
theorem formInner_codifferential [T2Space M] [CompactSpace M]
    {α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}
    {β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α)
    (hβ : IsSmoothForm (𝓡 n) β) :
    formInner g o (Manifold.extDeriv (𝓡 n) α) β = formInner g o α (codifferential g o β) := by
  rw [codifferential_eq_codiff, formInner_extDeriv_left hα hβ]

end Closed

section Euclidean

/-- Value. On Euclidean three-space the codifferential of a one-form is minus its divergence. -/
theorem codifferential_one_form
    {η : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 3) η) (x : EuclideanSpace ℝ (Fin 3)) :
    codifferential (Riemannian.flatMetric _) (Manifold.Orientation.euclidean 3) η x ![] =
      -∑ i, fderiv ℝ (fun y => η y ![EuclideanSpace.single i 1]) x (EuclideanSpace.single i 1) := by
  rw [← EuclideanStar.star_extDeriv_star_one_form hη, codifferential, finrank_euclideanSpace_fin,
    show (-1 : ℝ) ^ (3 * 0 + 1) = -1 by norm_num, neg_one_smul]
  rfl

/-- Value. The codifferential of a two-form on Euclidean three-space. -/
theorem codifferential_two_form
    {η : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 3) η) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    codifferential (Riemannian.flatMetric _) (Manifold.Orientation.euclidean 3) η x
        ![EuclideanSpace.single i 1] =
      -∑ j, fderiv ℝ (fun y => η y ![EuclideanSpace.single j 1, EuclideanSpace.single i 1]) x
        (EuclideanSpace.single j 1) := by
  rw [← EuclideanStar.star_extDeriv_star_two_form hη, codifferential, finrank_euclideanSpace_fin,
    show (-1 : ℝ) ^ (3 * 1 + 1) = 1 by norm_num, one_smul]

end Euclidean

end Published3
