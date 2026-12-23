/-
Tests for oriented Morse charts.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Published2.Morse.GradientLike.Sanity
import Canon.Published2.Morse.OrientedChart

/-!
# Tests for oriented Morse charts

* In positive dimension every point with a Morse chart has an oriented one, for any orientation.
* So every non-degenerate critical point of a function on the plane has an oriented Morse chart.
* Among the linear isometries of `ℝⁿ` the oriented Morse charts of `|v|²` are the rotations.
-/

namespace Published2.Morse.OrientedChartSanity

open Set Filter Manifold
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n k : ℕ} {f : M → ℝ} {p : M} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

section Flip

/-- The reflection of `ℝⁿ` that changes the sign of the first coordinate. -/
private noncomputable def flip (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin n =>
    if (i : ℕ) = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private theorem flip_apply_sq (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    flip n v i ^ 2 = v i ^ 2 := by
  by_cases h : (i : ℕ) = 0 <;> simp [flip, h]

private theorem reverses_flip (hn : 0 < n) :
    (Orientation.euclidean n).Reverses (Orientation.euclidean n) (flip n) := by
  refine (Orientation.euclidean_reverses_continuousLinearEquiv_iff
    (flip n).toContinuousLinearEquiv).2 ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
      ((flip (m + 1)).toContinuousLinearEquiv.toLinearEquiv : _ →ₗ[ℝ] _) =
      Matrix.diagonal fun i : Fin (m + 1) => if (i : ℕ) = 0 then -1 else 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · by_cases h : i = 0 <;> simp [LinearMap.toMatrix_apply, flip, h]
    · simp [LinearMap.toMatrix_apply, flip, h]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun _ ℝ).toBasis, h, Matrix.det_diagonal,
    Fin.prod_univ_succ]
  simp

private theorem isMorseChart_flip (h : IsMorseChart I f p k φ) :
    IsMorseChart I f p k (φ.transHomeomorph (flip n).toHomeomorph) := by
  refine ⟨⟨?_, ?_, h.mem_source, ?_⟩, h.index_le, fun x hx => ?_⟩
  · exact (flip n).contDiff.contMDiff.comp_contMDiffOn h.contMDiffOn
  · exact h.contMDiffOn_symm.comp (flip n).symm.contDiff.contMDiff.contMDiffOn fun y hy => hy
  · exact (congrArg (flip n) h.apply_eq_zero).trans (map_zero _)
  · refine (h.apply_eq x hx).trans (congrArg (f p + ·) (Finset.sum_congr rfl fun i _ => ?_))
    change _ = if (i : ℕ) < k then -flip n (φ x) i ^ 2 else flip n (φ x) i ^ 2
    rw [flip_apply_sq]

private theorem isMorseChart_restrOpen (h : IsMorseChart I f p k φ) {s : Set M} (hs : IsOpen s)
    (hp : p ∈ s) : IsMorseChart I f p k (φ.restrOpen s hs) :=
  ⟨⟨h.contMDiffOn.mono fun _ hx => hx.1, h.contMDiffOn_symm.mono fun _ hx => hx.1,
    ⟨h.mem_source, hp⟩, h.apply_eq_zero⟩, h.index_le, fun x hx => h.apply_eq x hx.1⟩

end Flip

/-- In positive dimension every point with a Morse chart has an oriented one of the same index. -/
theorem exists_isOrientedMorseChart_iff [FiniteDimensional ℝ E] (hn : 0 < n) (o : Orientation I M) :
    (∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsOrientedMorseChart o f p k φ) ↔
      ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsMorseChart I f p k φ := by
  refine ⟨fun ⟨φ, h⟩ => ⟨φ, h.toIsMorseChart⟩, fun ⟨φ, h⟩ => ?_⟩
  obtain ⟨ψ, hψ, ho⟩ : ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      IsMorseChart I f p k ψ ∧ o.PreservesAt (Orientation.euclidean n) ψ p := by
    have hl := GradientLikeSanity.isLocalDiffeomorphAt h.toIsCentredChart h.mem_source
    rcases o.preservesAt_or_neg (Orientation.euclidean n)
      (hl.mfderivToContinuousLinearEquiv (by simp)).bijective with ho | ho
    · exact ⟨φ, h, ho⟩
    · exact ⟨_, isMorseChart_flip h, ((reverses_flip hn (φ p)).of_neg_right).comp ho
        ((flip n).differentiable.mdifferentiable _) (hl.mdifferentiableAt (by simp))⟩
  have hl := GradientLikeSanity.isLocalDiffeomorphAt hψ.toIsCentredChart hψ.mem_source
  obtain ⟨s, hs, hso, hp⟩ := mem_nhds_iff.1 (ho.eventually (hl.contMDiffAt.of_le (by simp)))
  exact ⟨ψ.restrOpen s hso, isMorseChart_restrOpen hψ hso hp, fun x hx => hs hx.2⟩

/-- **The Morse lemma on the oriented plane.** Each non-degenerate critical point has an oriented
Morse chart. -/
theorem exists_isOrientedMorseChart_plane {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : IsNondegenerateCriticalPointB (𝓡 2) f p)
    (o : Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      IsOrientedMorseChart o f p (morseIndexB (𝓡 2) f p) φ :=
  (exists_isOrientedMorseChart_iff two_pos o).2 (GradientLikeSanity.exists_isMorseChart_plane hf hp)

/-- A linear isometry of `ℝⁿ` is a Morse chart of `|v|²`, and it is an oriented one exactly when
its determinant is positive. -/
theorem isOrientedMorseChart_linearIsometryEquiv_iff
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsOrientedMorseChart (Orientation.euclidean n) (fun v => ‖v‖ ^ 2) 0 0
        A.toHomeomorph.toOpenPartialHomeomorph ↔
      0 < LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by
  refine Iff.trans ?_
    (Orientation.euclidean_preserves_continuousLinearEquiv_iff A.toContinuousLinearEquiv)
  refine ⟨fun h x => h.preservesAt x (mem_univ x), fun h => ⟨⟨⟨?_, ?_, mem_univ _, map_zero A⟩,
    n.zero_le, fun v _ => ?_⟩, fun x _ => h x⟩⟩
  · exact A.contDiff.contMDiff.contMDiffOn
  · exact A.symm.contDiff.contMDiff.contMDiffOn
  · simp only [← A.norm_map v, EuclideanSpace.norm_sq_eq]
    simp

end Published2.Morse.OrientedChartSanity
