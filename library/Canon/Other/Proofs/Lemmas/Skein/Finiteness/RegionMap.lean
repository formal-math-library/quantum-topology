import Canon.Other.Proofs.Lemmas.Skein.Finiteness.GraphModels
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.MiddleThickening
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# Skeins of the middle surface in the thickening of a graph model

The thickened middle surface of a graph model maps into the open thickening, so its skein algebra
maps linearly into the skein module of the open thickening.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.GraphModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o)

/-- The thickened middle surface lies in the open thickening. -/
theorem thickMap_mem_region (x : Γ.middleSurface × openUnitInterval) :
    Γ.thickMap x ∈ Γ.region := by
  obtain ⟨h0, h1⟩ : (0 : ℝ) < x.2 ∧ (x.2 : ℝ) < 1 := x.2.2
  have ht : |2 * (x.2 : ℝ) - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hp := (Γ.pieceMap_middleChart (Γ.mem_middleIndex_source x.1)).1
  unfold thickMap
  revert hp
  generalize Γ.middleIndex x.1 = i
  generalize Γ.middleChart i x.1 = p
  intro hp
  rcases i with v | e
  · refine .inl (mem_iUnion.2 ⟨v, _, mem_ball_zero_iff.2 ?_, rfl⟩)
    have hp' : ‖p‖ ^ 2 ≤ (5 / 2) ^ 2 := by
      have := (mem_ball_zero_iff.1 hp).le
      gcongr
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hp'
    refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs] at hp' ⊢
    have hw : (Γ.width * (2 * (x.2 : ℝ) - 1)) ^ 2 ≤ 1 := by
      rw [← sq_abs, abs_mul, abs_of_pos Γ.width_pos]
      exact pow_le_one₀ (mul_nonneg Γ.width_pos.le (abs_nonneg _))
        (mul_le_one₀ (Γ.width_le.trans (by norm_num)) (abs_nonneg _) ht.le)
    simp [liftPlane]
    linarith
  · obtain ⟨a, b⟩ : |p 0| < 2 ∧ |p 1| < 1 := hp
    exact .inr (mem_iUnion.2 ⟨e, _, by simp [openSlab, liftPlane, a, b, ht], rfl⟩)

/-- The thickening of the middle surface, as a map into the open thickening. -/
def thickRegion (x : Γ.middleSurface × openUnitInterval) : Γ.regionOpens :=
  ⟨Γ.thickMap x, Γ.thickMap_mem_region x⟩

/-- The map into the open thickening is smooth. -/
theorem contMDiff_thickRegion : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) I ∞ Γ.thickRegion := fun x =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ Γ.thickRegion univ x).1 (Γ.contMDiff_thickMap x)

/-- The map into the open thickening is injective. -/
theorem injective_thickRegion : Injective Γ.thickRegion := fun _ _ h =>
  Γ.injective_thickMap (congrArg Subtype.val h)

/-- The map into the open thickening preserves orientations. -/
theorem isOrientationPreserving_thickRegion :
    IsOrientationPreserving (thickeningOrientation Γ.middleOrientation)
      (o.restrict Γ.regionOpens) Γ.thickRegion := fun x =>
  (show PreservesOrientationAt (o.restrict Γ.regionOpens) o Subtype.val (Γ.thickRegion x) from
      o.isOrientationPreserving_restrict Γ.regionOpens _).of_comp_left
    (Γ.isOrientationPreserving_thickMap x)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
    (Γ.contMDiff_thickRegion.mdifferentiable (by simp) x)

/-- A link of the thickened middle surface, moved into the open thickening. -/
def regionLink (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Γ.middleSurface × openUnitInterval)) :
    FramedLink I Γ.regionOpens :=
  L.map Γ.contMDiff_thickRegion Γ.injective_thickRegion
    Γ.isOrientationPreserving_thickRegion.injective_mfderiv

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein algebra of the middle surface to the skein module of the open thickening. -/
def regionSkein : SkeinAlgebra Γ.middleOrientation R A →ₗ[R]
    SkeinModule (o.restrict Γ.regionOpens) R A :=
  SkeinModule.map R A Γ.contMDiff_thickRegion Γ.injective_thickRegion
    Γ.isOrientationPreserving_thickRegion

/-- The class of a link goes to the class of the moved link. -/
theorem regionSkein_mk (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Γ.middleSurface × openUnitInterval)) :
    Γ.regionSkein R A (SkeinAlgebra.mk Γ.middleOrientation R A L) =
      SkeinModule.mk (o.restrict Γ.regionOpens) R A (Γ.regionLink L) :=
  SkeinModule.map_mk Γ.contMDiff_thickRegion Γ.injective_thickRegion
    Γ.isOrientationPreserving_thickRegion L

end Canon.Skein.GraphModel
