import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FillingVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SlopeLengthUnique
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusp
import Canon.Other.Proofs.Manifold.Hyperbolic.CuspTruncation

/-!
# Volumes of Dehn fillings along long slopes: proof
-/

noncomputable section

open Set Topology MeasureTheory Filter
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 DeformedEnd

/-- Volumes of Dehn fillings along long slopes converge to the volume of the cusped manifold.

Route: deformed structures near the complete one. For long enough slopes the coefficients avoid the
finitely many exceptions of `IsHoroballTruncationBy.exists_finset_volume_sub_lt`, as a slope
has only one length (`IsSlopeLength.eq`), so the holonomy group of a small parameter uniformizes
the filling; its covolume is near that of the complete structure
(`IsDeformationFamily.eventually_measure_near`). Every hyperbolic structure of finite volume on
either manifold has that covolume, by smearing along their cusp covers
(`IsDevelopedEnds.nonempty_cuspCover`, `IsUniformizingGroup.measure_eq_of_cuspCover`,
`IsHoroballTruncationBy.hasHyperbolicVolume_unique`). -/
theorem exists_length_volume_sub_lt_proved {ι : Type} [Finite ι] [Nonempty ι] {M : Type}
    [TopologicalSpace M] (e : ι → Torus → M) (hM : IsCuspTruncation e)
    (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (B : ι → Set UpperHalfSpace3) (_hB : IsEmbeddedCuspNeighborhoods e φ B)
    (v : ℝ) (hv : HasHyperbolicVolume (manifoldInterior 3 M) v) :
    ∀ ε > (0 : ℝ), ∃ L > (0 : ℝ), ∀ d : ι → PrimitiveSurgeryCoefficient,
      (∃ i, (d i).isSome) →
      (∀ i pq, d i = some pq →
        ∃ l, IsSlopeLength e φ B i (Slope.ofCoprime pq.1.1 pq.1.2 pq.2) l ∧ L < l) →
      ∀ (N : Type) [TopologicalSpace N], IsDehnFillingWithPrimitiveCoefficients e d N →
        IsHyperbolicThreeManifold (manifoldInterior 3 N) ∧
          (∃ w, HasHyperbolicVolume (manifoldInterior 3 N) w) ∧
          ∀ w, HasHyperbolicVolume (manifoldInterior 3 N) w → |w - v| < ε := by
  obtain ⟨Γ₀, g, h, a, b, j, hT, hA⟩ := hM
  have hlift : ∀ γ : Γ₀, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1 := fun γ =>
    (hA γ).imp fun A hA => IsometryEquiv.ext fun p =>
      (toIsometryEquiv_apply p A).trans (hA p).symm
  intro ε hε
  obtain ⟨E, hE⟩ := hT.exists_finset_volume_sub_lt hlift hv hε
  -- slopes with an excluded coefficient have bounded length
  obtain ⟨L, hL⟩ : BddAbove (⋃ i, ⋃ x ∈ E i, {l | ∃ hx : IsCoprime x.1 x.2,
      IsSlopeLength e φ B i (Slope.ofCoprime x.1 x.2 hx) l}) :=
    (finite_iUnion fun i => (E i).finite_toSet.biUnion fun x _ => Set.Subsingleton.finite
      fun _ hl _ hl' => hl.2.eq hl'.2).bddAbove
  refine ⟨max L 1, lt_max_of_lt_right one_pos, fun d _ hd N _ hN => ?_⟩
  refine hE d (fun i pq hi hpq => ?_) N hN
  obtain ⟨l, hl, hlt⟩ := hd i pq hi
  exact not_lt.2 ((hL (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨_, hpq, pq.2, hl⟩⟩)).trans
    (le_max_left _ _)) hlt

end Canon

end
