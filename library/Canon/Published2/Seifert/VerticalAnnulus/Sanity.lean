import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Published2.Seifert.VerticalAnnulus
import Canon.Published3.Seifert.VerticalTorus

/-!
# Tests for vertical annuli

The parts of a band over sets of parameters are vertical. In the thickened torus the product of a radial
segment of the annulus with the circle connects the two boundary tori. A space with connected boundary has
no band of this kind.
-/

namespace Published2.Seifert.VerticalAnnulusTests

open Manifold3 Set
open Published3.Seifert (IsVertical)

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- Property. The part of a band over any set of parameters, such as its central annulus, is
vertical. -/
theorem isVertical_image {e : Circle × unitInterval × unitInterval → M} (h : IsVerticalBand S e)
    (B : Set (unitInterval × unitInterval)) : IsVertical S (e '' (univ ×ˢ B)) := by
  rintro _ ⟨⟨z, p⟩, ⟨-, hp⟩, rfl⟩ y hy
  obtain ⟨c, hc⟩ := h.range_mem_classes p
  have h1 : S.fibres (e (z, p)) c := hc.subset ⟨z, rfl⟩
  obtain ⟨w, rfl⟩ := hc.superset (S.fibres.trans (S.fibres.symm hy) h1)
  exact ⟨(w, p), ⟨trivial, hp⟩, rfl⟩

/-- Non-example. If the boundary is connected, as for a solid torus, there is no band. -/
theorem not_isVerticalBand (hM : IsPreconnected (TopManifold.boundary 3 M))
    (e : Circle × unitInterval × unitInterval → M) : ¬ IsVerticalBand S e := fun h =>
  h.notMem_component (1, 0, 0) (1, 1, 0) rfl rfl <| by
    rw [hM.connectedComponentIn ((h.mem_boundary_iff _).2 (.inl rfl))]
    exact (h.mem_boundary_iff _).2 (.inr rfl)

/-- Example. In the thickened torus the segments `u = exp (i t)` of the annulus give a band that connects
the two boundary tori. -/
theorem isVerticalBand_thickenedTorus :
    IsVerticalBand
      (SeifertFibration.prodCircle ThickenedTorus.hasDiscNhds_annulus ThickenedTorus.isOrientableManifold)
      fun x => ((Circle.exp x.2.2, x.2.1), x.1) where
  isEmbedding := by
    refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
    rintro ⟨z, s, t⟩ ⟨z', s', t'⟩ h
    have hπ (t : unitInterval) : (Circle.exp t : ℂ).arg = t :=
      Circle.arg_exp (by linarith [t.2.1, Real.pi_pos]) (by linarith [t.2.2, Real.pi_gt_three])
    have ht : (t : ℝ) = t' := by
      rw [← hπ t, ← hπ t', show Circle.exp t = Circle.exp t' from congrArg (·.1.1) h]
    exact Prod.ext (congrArg (·.2) h) (Prod.ext (congrArg (·.1.2) h) (Subtype.ext ht))
  range_mem_classes p := ⟨((Circle.exp p.2, p.1), 1), by
    refine Set.ext fun x => ⟨?_, fun h => ⟨x.2, Prod.ext (Eq.symm h) rfl⟩⟩
    rintro ⟨z, rfl⟩
    rfl⟩
  mem_boundary_iff x := by
    rw [ThickenedTorus.boundary_eq_boundary]
    exact or_congr (Subtype.ext_iff (a2 := (0 : unitInterval))).symm
      (Subtype.ext_iff (a2 := (1 : unitInterval))).symm
  notMem_component x y hx hy h := by
    rw [ThickenedTorus.boundary_eq_boundary] at h
    have h1 := (isPreconnected_connectedComponentIn.image
      (fun p : (Circle × Icc (0 : ℝ) 1) × Circle => (p.1.2 : ℝ)) (by fun_prop)).Icc_subset
      ⟨_, mem_connectedComponentIn (.inl (congrArg Subtype.val hx)), congrArg Subtype.val hx⟩
      ⟨_, h, congrArg Subtype.val hy⟩
    obtain ⟨p, hp, hp2⟩ := h1 (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    obtain h3 | h3 := connectedComponentIn_subset _ _ hp
    · exact absurd (hp2.symm.trans h3) (by norm_num)
    · exact absurd (hp2.symm.trans h3) (by norm_num)

/-- Non-example. One such annulus, without its thickness, is not a band. -/
theorem not_isVerticalBand_flat :
    ¬ IsVerticalBand
      (SeifertFibration.prodCircle ThickenedTorus.hasDiscNhds_annulus ThickenedTorus.isOrientableManifold)
      fun x => ((1, x.2.1), x.1) := fun h =>
  zero_ne_one (congrArg (·.2.2) (h.isEmbedding.injective (a₁ := (1, 0, 0)) (a₂ := (1, 0, 1)) rfl))

end Published2.Seifert.VerticalAnnulusTests
