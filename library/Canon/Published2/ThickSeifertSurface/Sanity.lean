import Canon.Knot.Seifert.Sanity
import Canon.Lemmas.Kirby.DiscPoint
import Canon.Lemmas.Knot.PlaneDisc
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Published2.ThickSeifertSurface

/-!
# Tests for thickened Seifert surfaces
-/

namespace Published2.ThickSeifertSurfaceSanity

open Set Topology
open Kirby.UnknotZeroTrace (Disc)
open scoped Manifold ContDiff

section

variable {F M : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oF : Manifold.Orientation (𝓡∂ 2) F} {oM : Manifold.Orientation (𝓡 3) M}
  {K : Knot.Link (𝓡 3) M 1} {c : F × ℝ → M}

/-- Property. The surface has one boundary circle, and the genus of the Seifert surface. -/
theorem isOfType_iff (h : IsThickSeifertSurface oF oM K c) (g : ℕ) :
    Surface.IsOfType F g 1 0 ↔ Surface.IsOfType (range fun x => c (x, 0)) g 1 0 := by
  have hf : IsEmbedding fun x : F => c (x, 0) := h.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  exact ⟨fun h => h.of_homeomorph hf.toHomeomorph, fun h => h.of_homeomorph hf.toHomeomorph.symm⟩

theorem exists_isOfType (h : IsThickSeifertSurface oF oM K c) : ∃ g, Surface.IsOfType F g 1 0 :=
  h.isSeifertSurface.1.imp fun g => (isOfType_iff h g).2

/-- Property. With the opposite orientation of the 3-manifold the surface gets the opposite
orientation as well. -/
theorem neg_neg_iff : IsThickSeifertSurface (-oF) (-oM) K c ↔ IsThickSeifertSurface oF oM K c := by
  have key : ((-oF).prod Manifold3.realLine).Preserves (-oM) c ↔
      (oF.prod Manifold3.realLine).Preserves oM c := by
    rw [Manifold.Orientation.neg_prod, Manifold.Orientation.preserves_neg_neg_iff]
  exact ⟨fun h => ⟨h.1, h.2, key.1 h.3, h.4⟩, fun h => ⟨h.1, h.2, key.2 h.3, h.4⟩⟩

/-- Non-example. The opposite orientation of the 3-manifold alone spoils a thickened surface. -/
theorem not_neg (h : IsThickSeifertSurface oF oM K c) : ¬ IsThickSeifertSurface oF (-oM) K c := by
  intro h'
  obtain ⟨x, -⟩ := h.isSeifertSurface.carrier_subset (mem_iUnion.2 ⟨0, mem_range_self (0 : ℝ)⟩)
  exact (h.preserves (x, 0)).not_neg (h'.preserves (x, 0))

end

/-- The disc is oriented as a part of the plane. -/
theorem preserves_val : Disc.orientation.Preserves (Manifold.Orientation.euclidean 2) Disc.val :=
  Manifold.Orientation.preserves_comap _ _ (Disc.contMDiff_val.of_le (by simp)) fun x => by
    have h := SeifertSurface.GreatCircleDisc.dProj_injective x
    have h' : mfderiv (𝓡∂ 2) (𝓡 2) Disc.val x = SeifertSurface.GreatCircleDisc.dProj x :=
      HasMFDerivAt.mfderiv (SeifertSurface.GreatCircleDisc.hasMFDerivAt_planeProj x :)
    rw [h']
    exact ⟨h, (LinearMap.injective_iff_surjective
      (f := (SeifertSurface.GreatCircleDisc.dProj x).toLinearMap)).1 h⟩

/-- Example. The flat disc bounded by the unit circle, thickened by translations. -/
theorem isThickSeifertSurface_disc : IsThickSeifertSurface Disc.orientation
    (Manifold.Orientation.euclidean 3) Knot.unknot
    fun p : Disc × ℝ => !₂[p.1.val 0, p.1.val 1, p.2] := by
  have hval : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map Disc.val id : Disc × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) :=
    ContMDiff.prodMap (Disc.contMDiff_val.of_le (by simp)) contMDiff_id
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun p := (!₂[p 0, p 1], p 2)
        invFun q := !₂[q.1 0, q.1 1, q.2]
        map_add' p q := Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
        map_smul' t p := Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
        left_inv p := by ext i; fin_cases i <;> simp
        right_inv q := Prod.ext (by ext i; fin_cases i <;> simp) (by simp) }
  have hA : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ A.symm := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact A.symm.contDiff.contMDiff
  refine ⟨hA.comp hval,
    A.symm.toHomeomorph.isEmbedding.comp (Disc.isEmbedding_val.prodMap .id), fun p => ?_, ?_⟩
  · have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (A.symm ∘ A) (A.symm (p.1.val, p.2)) := by
      rw [A.symm_comp_self]
      exact Manifold.Orientation.preservesAt_id _ _
    have h2 := (Skein.preserves_splitEuclidean (A.symm (p.1.val, p.2))).of_comp_right h1
      (hA.mdifferentiable (by simp) _) (Skein.hasMFDerivAt_splitEuclidean _).mdifferentiableAt
    change Manifold.Orientation.PreservesAt _ _ _ (A (A.symm (p.1.val, p.2))) at h2
    rw [A.apply_symm_apply] at h2
    exact Manifold.Orientation.PreservesAt.comp (f := Prod.map Disc.val id) (x := p)
      h2 (.prodMap (preserves_val p.1) (Manifold.Orientation.preservesAt_id _ _)
        (Disc.contMDiff_val.mdifferentiable (by simp) _) mdifferentiableAt_id)
      (hA.mdifferentiable (by simp) _) (hval.mdifferentiable (by simp) _)
  · have : (range fun x : Disc => (!₂[x.val 0, x.val 1, 0] : EuclideanSpace ℝ (Fin 3))) =
        {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        have hx := x.norm_val_le
        rw [← sq_le_one_iff₀ (norm_nonneg _), Surface.norm_sq_fin_two] at hx
        simpa using hx
      · rintro ⟨h2, h1⟩
        refine ⟨Disc.mk !₂[y 0, y 1] ?_, ?_⟩
        · rw [← sq_le_one_iff₀ (norm_nonneg _), Surface.norm_sq_fin_two]
          simpa using h1
        · ext i
          fin_cases i <;> simp [Disc.val_mk, h2]
    rw [this]
    exact Knot.SeifertSanity.isSeifertSurface_unknot_disc

/-- Non-example. Of the disc above the unit circle the knot is not the boundary. -/
theorem not_isThickSeifertSurface_disc_add_one : ¬ IsThickSeifertSurface Disc.orientation
    (Manifold.Orientation.euclidean 3) Knot.unknot
    fun p : Disc × ℝ => !₂[p.1.val 0, p.1.val 1, p.2 + 1] := by
  intro h
  obtain ⟨x, hx⟩ := h.isSeifertSurface.carrier_subset
    (Knot.mem_carrier_unknot_iff.2 (by simp) : !₂[1, 0, 0] ∈ Knot.unknot.carrier)
  simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) hx

/-- Non-example. The disc turned about a line outside it: after a full turn it comes back, and the
map is not an embedding. -/
theorem not_isThickSeifertSurface_turn : ¬ IsThickSeifertSurface Disc.orientation
    (Manifold.Orientation.euclidean 3) Knot.unknot fun p : Disc × ℝ =>
      !₂[2 + (p.1.val 0 - 2) * Real.cos p.2, p.1.val 1, (2 - p.1.val 0) * Real.sin p.2] := by
  intro h
  have h1 := @h.isEmbedding.injective (Disc.mk 0 (by simp), 0) (Disc.mk 0 (by simp), 2 * Real.pi)
    (by simp)
  exact Real.two_pi_pos.ne (congrArg Prod.snd h1)

end Published2.ThickSeifertSurfaceSanity
